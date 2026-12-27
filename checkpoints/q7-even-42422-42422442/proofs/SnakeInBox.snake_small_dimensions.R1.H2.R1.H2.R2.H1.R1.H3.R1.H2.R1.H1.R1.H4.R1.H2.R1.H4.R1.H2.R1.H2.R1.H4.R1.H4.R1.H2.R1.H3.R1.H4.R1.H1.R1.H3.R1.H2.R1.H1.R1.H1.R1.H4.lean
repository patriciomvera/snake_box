import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249059056) (lf 9002839863767970807850) (lf 57349)) (node (lf 88859811084653856798556166) (lf 6420151563962208682000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 92365419659304) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9445480638052814864392) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3506491) (lf 1153035862406725680) (lf 110512261111941)) (node (lf 12684992683) (lf 79173159174160) (lf 12684992683) (lf 12684992683)) (node (lf 5302231115) (lf 100062001053750) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1153002877057400844) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973577) (lf 3252619) (lf 9003056044246666379320) (lf 1140973577)) (node (lf 16241811602) (lf 7527055291976643887128) (lf 16241811602) (lf 16241811602)) (node (lf 62128917192777) (lf 8855392031758801862734) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202601) (lf 7010528438015769264142) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101715094446217) (lf 900827138461597726) (lf 9445804952201567518828) (lf 101715094446217)) (node (lf 94902964506261946789871642) (lf 7600833264370896437278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 950363987328352312) (lf 6510288981) (lf 6510288981)) (node (lf 16577896633) (lf 8707908119275567382548) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1089541) (lf 3178765) (lf 9003074050948594499626) (lf 1089541)) (node (lf 26940786663433) (lf 7526983229984559317008) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 819749698503360556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 6789203534629336137736) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3457353) (lf 8707691962986127622194) (lf 11476787339)) (node (lf 34637770743847) (lf 927820694518611984) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947140) (lf 1144014369366736950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 103358119936012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059465) (lf 3506559) (lf 8707746011679214305340) (lf 114908697059465)) (node (lf 1499191) (lf 954846689523875864) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 139646433460320) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279994892218925104) (lf 8560145012202737745934) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10671579283) (lf 107213927448620) (lf 10671579283) (lf 10671579283)) (node (lf 4228341815) (lf 7822239229252087496734) (lf 4228341815) (lf 4228341815)) (node (lf 1007643) (lf 1062972120357503038) (lf 1007643) (lf 1007643)) (node (lf 1108019664322756792) (lf 882796790993518630) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2617368583) (lf 3244321) (lf 882806686598234160) (lf 2617368583)) (node (lf 12416524425) (lf 8855193839290336739344) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 927836087681400876) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 7674692286165279014920) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3424599) (lf 8707908135768241799218) (lf 43433863667727)) (node (lf 131404458746023) (lf 711652307900809240) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 8322285626) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 1062950674377408524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704458261) (lf 927848735286345744) (lf 7674728344649111994430) (lf 5704458261)) (node (lf 135802505322675) (lf 918817895189413912) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 1004407180038225934) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 846758097833033748) (lf 1990771) (lf 1990771))) (node (node (lf 999886538786652302) (lf 13087244346) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 900806793335734302) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 666607512983797768) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 7010609516003201613862) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 936853181466918960) (lf 79790579942186610048679940)) (node (lf 95669055742090) (lf 783705508321542160) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311039013061) (lf 900815589428756526) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 8707908112678497615880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113811198697611) (lf 3342691) (lf 7231979461982978293816) (lf 113811198697611)) (node (lf 7583703085) (lf 756688306724732952) (lf 7583703085) (lf 7583703085)) (node (lf 44535523156041) (lf 1144024264971386952) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 936856480001851404) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 8781695121958818873412) (lf 12282175639)) (node (lf 466985) (lf 1143997876692549656) (lf 466985) (lf 466985)) (node (lf 1777875) (lf 1044951123436044330) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 9002839851673342902292) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 417827) (lf 116554675683363) (lf 417827) (lf 417827)) (node (lf 516153) (lf 8855392005370522796062) (lf 516153) (lf 516153)) (node (lf 1826975) (lf 6567707497755597504520) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 9445831935316424818726) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7674692304856976687146) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 7526956208386795044880) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 7822338313941447966760) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 7010528434717234380808) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 3408193) (lf 1153049056546455600) (lf 110512261243017)) (node (lf 129754989961386) (lf 7822320286348798918672) (lf 129754989961386) (lf 129754989961386)) (node (lf 15772278987) (lf 7822320307239519846454) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 936839987327189004) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957263) (lf 3375485) (lf 9445795916415010439224) (lf 5435957263)) (node (lf 4094058517) (lf 8855220865286147522584) (lf 4094058517) (lf 4094058517)) (node (lf 114912858317001) (lf 1144027563506270286) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 846754799298150414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828746454143238280) (lf 107212987695134) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 1071979319209607224) (lf 6510288921) (lf 6510288921)) (node (lf 17248985305) (lf 9003074038853966594068) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 9445831937515448074282) (lf 1409392645)) (node (lf 57727112241161) (lf 8855148803294062952464) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 94566321963052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 9445534681248343408648) (lf 7449944167) (lf 7449944167))) (node (node (lf 909820593553129611) (lf 3359055) (lf 8560136024794692288562) (lf 909820593553129611)) (node (lf 61026049810447) (lf 8855391997673941401616) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323589) (lf 954873077803057210) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 127550328537100) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13959831694) (lf 711647910458277904) (lf 8707800054874742849596) (lf 13959831694)) (node (lf 93696104730989123407855654) (lf 1143997876692008984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 950373879711924232) (lf 696403) (lf 696403)) (node (lf 141303419363561) (lf 747678905225494548) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12617728148) (lf 107214061436974) (lf 12617728148) (lf 12617728148)) (node (lf 4228309039) (lf 9371765731446508404766) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 1062965523690389572) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 1153012772662280230) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1071957873766367280) (lf 13355786375)) (node (lf 1044936279962468488) (lf 774698304637599760) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 94566322274348) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 7231979435594699227144) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81605370723245044590043142) (lf 3490139) (lf 9003074055346641010738) (lf 81605370723245044590043142)) (node (lf 1071961176664260774) (lf 7822131139562495524888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967755) (lf 7600977402648716738632) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 882808885621522444) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408787) (lf 79171280199696) (lf 8781695118660283990078) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 8855364980474223640600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 1062965520469164052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 1044916484390125588) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 109964249792584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833775) (lf 7600977379558972555294) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 846751500762972168) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 8707709970787567370278) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 79791760605869320014209028) (lf 3375413) (lf 1098982770468175920) (lf 79791760605869320014209028)) (node (lf 128654538793098) (lf 7527091316375616405520) (lf 128654538793098) (lf 128654538793098)) (node (lf 119310502109321) (lf 7822347324439237607470) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 9445804897225986129928) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 3309929) (lf 8781505964177399201848) (lf 113811198828687)) (node (lf 62125695639569) (lf 6715389545532692463640) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 8855365009061525962828) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773255855) (lf 1098992666072973324) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282224791) (lf 954870333587488792) (lf 9445795923012080205892) (lf 12282224791)) (node (lf 101717107875993) (lf 756691602709479454) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777815) (lf 116010825220144) (lf 1777815) (lf 1777815)) (node (lf 7986798647) (lf 8560136008302017871892) (lf 7986798647) (lf 7986798647))) (node (node (lf 15369347205) (lf 116561319788628) (lf 15369347205) (lf 15369347205)) (node (lf 499769) (lf 86869740879902) (lf 499769) (lf 499769)) (node (lf 876645) (lf 7231790284410349322248) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 936842186350526506) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8560145027595900534826) (lf 1597573)) (node (lf 127005875364007) (lf 8855121781696298680336) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 92367299018792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 846751500763267080) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 1099009158747635760) (lf 7379454317793297612932)) (node (lf 26941189349391) (lf 9371846788543219826704) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 7822338321638029361206) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 828755793682972684) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 3473789) (lf 7674701321951836094524) (lf 44531361882121)) (node (lf 7852236857) (lf 7600878297068635340824) (lf 7852236857) (lf 7852236857)) (node (lf 114912858284177) (lf 1080980466318442580) (lf 114912858284177) (lf 114912858284177)) (node (lf 70926084186161) (lf 6789203537927871021070) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 972878684850667656) (lf 878296496611885096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107771) (lf 783713203023888414) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1062965523153518652) (lf 14564368537) (lf 14564368537)) (node (lf 16443449529) (lf 6567806593440074252326) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1122437) (lf 3375385) (lf 936846584397054000) (lf 1122437)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528711) (lf 900814489917128748) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 7674674271766769500168) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 7674701316454277955634) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 79173159485456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027697860) (lf 954875276826345530) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307497500845) (lf 828760191729549324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422724115) (lf 878297594512916496) (lf 8707908141265799938108) (lf 3422724115)) (node (lf 101717107957927) (lf 900803494800850968) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 14160363532) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 765693303735009300) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120958896783508) (lf 1080971125167358006) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523341871) (lf 954849988058759198) (lf 8523341871) (lf 8523341871)) (node (lf 1826971) (lf 1062965524495695952) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 9445534697741017825318) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 882808885621522480) (lf 11208417415)) (node (lf 58827831894059) (lf 774698309066784784) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135164195684672269221896) (lf 819750793585803310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960214593576) (lf 7674728314962298044424) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 87420906365063) (lf 3440993) (lf 7010609525898806263864) (lf 87420906365063)) (node (lf 3288719405) (lf 9371657641756916432920) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 918844283468480584) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090831) (lf 1071960072789655564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 107212048400400) (lf 9445795919713545322558) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 8855392002071987912728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 116009617195046) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 1153002877057630228) (lf 2007157) (lf 2007157))) (node (node (lf 794655) (lf 927853686511222860) (lf 794655) (lf 794655)) (node (lf 139650796011694) (lf 918821193724297246) (lf 139650796011694) (lf 139650796011694)) (node (lf 1810645) (lf 1062924286097981448) (lf 1810645) (lf 1810645)) (node (lf 141304358985975) (lf 7231979452087373643814) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 92919001325703) (lf 3522869) (lf 1062957271447273520) (lf 92919001325703)) (node (lf 59926672416811) (lf 8855256889685120040976) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 8855392014166615818286) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 936826793187459084) (lf 15638012073) (lf 15638012073))) (node (node (lf 7600842271574581174410) (lf 3309933) (lf 9002893914660080746552) (lf 7600842271574581174410)) (node (lf 3959873587) (lf 7600833261072361553944) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412305) (lf 954875279510765644) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762365821102) (lf 1153051255569743884) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677893641) (lf 83571205759000) (lf 8781695128555888640080) (lf 1677893641)) (node (lf 101717040758936) (lf 8855193846986918133790) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827015) (lf 134154579509296) (lf 1827015) (lf 1827015)) (node (lf 2023607) (lf 7674701299961603538964) (lf 2023607) (lf 2023607))) (node (node (lf 15302197380) (lf 8322285635) (lf 15302197380) (lf 15302197380)) (node (lf 1056829) (lf 7527046293573482151976) (lf 1056829) (lf 1056829)) (node (lf 1925349) (lf 9445399573259522048008) (lf 1925349) (lf 1925349)) (node (lf 70927023743073) (lf 6789203553321033809962) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 9445615764733333897258) (lf 1204363)) (node (lf 1035927981128999046) (lf 6346391609265000529936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377215173) (lf 7527055302971760164908) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908965) (lf 1044909887320358920) (lf 1908965) (lf 1908965))) (node (node (lf 1006739467) (lf 3342661) (lf 7010591508201761865778) (lf 1006739467)) (node (lf 61026184060967) (lf 8855355968876922372112) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 954863183003811894) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 1062942977795899404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3288473609) (lf 3383707) (lf 9002866895261339729980) (lf 3288473609)) (node (lf 1387172460931514418) (lf 819738703387082776) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 132505178579089) (lf 9372026969911710318676) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 7231970431693979353102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959644171) (lf 900827139401121836) (lf 3959644171) (lf 3959644171)) (node (lf 8389107757) (lf 819741997492781086) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 1153037515701092412) (lf 1007709) (lf 1007709)) (node (lf 15638143161) (lf 801731996492890150) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1613957) (lf 3408159) (lf 1098976173398310960) (lf 1613957)) (node (lf 15637749927) (lf 7527028265980833103888) (lf 15637749927) (lf 15637749927)) (node (lf 15503843527) (lf 918828888426643500) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 9002839845076273135624) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3424597) (lf 9002893911361545863218) (lf 1171471)) (node (lf 105015105904783) (lf 6198817661073102192664) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 116554675683386) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 1153019369732063244) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013756563) (lf 107212047859728) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 101717107859607) (lf 7600977376260437671960) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 122608297689100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 9002776801278559600660) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 112163272884282) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 1144001175226892318) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1153052360651571310) (lf 2056395) (lf 2056395)) (node (lf 70926889492541) (lf 7674674288259443916838) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 22541666230281) (lf 3506479) (lf 1071960072789655600) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 7379481334988652527632) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514274869385) (lf 954858784151781422) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8707800026287440527368) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 3539297) (lf 8707709980683172020280) (lf 113810124972175)) (node (lf 7583703087) (lf 7379454317788934766616) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 954873078608461896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058031) (lf 1062953972912341004) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 878296495538143256) (lf 8560226106682844512324) (lf 3691241495)) (node (lf 3825655849) (lf 83571205996568) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 116009885630506) (lf 974919) (lf 974919)) (node (lf 8389566549) (lf 7010591491709087449108) (lf 8389566549) (lf 8389566549))) (node (node (lf 794641) (lf 954876383787122766) (lf 794641) (lf 794641)) (node (lf 1144019320927797406) (lf 8855364983772758523934) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1040479) (lf 6936615357632695353352) (lf 1040479) (lf 1040479)) (node (lf 141304358887615) (lf 9445669805729839185958) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 1044949469739221040) (lf 92918464454789)) (node (lf 33538393350157) (lf 927820693310488592) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262138234951729288) (lf 1144009971320225838) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255283307) (lf 828743699054886924) (lf 8255283307) (lf 8255283307))) (node (node (lf 9346855575561) (lf 3408241) (lf 8781587028970692018232) (lf 9346855575561)) (node (lf 133602945163411) (lf 774702707113295896) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535388905489) (lf 1144026463994642508) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 6936723447322287325198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252196339615170568) (lf 878296495940796446) (lf 8781713156148537688168) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 6715389548831227346974) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 1062965522482430002) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 9002893894868871446548) (lf 17114783927) (lf 17114783927))) (node (node (lf 30239724199943) (lf 139651063988348) (lf 30239724199943) (lf 30239724199943)) (node (lf 1056817) (lf 8855220874082240544808) (lf 1056817) (lf 1056817)) (node (lf 1990887) (lf 6936723444023752441864) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 7010591503803715354666) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 9445561721537805353002) (lf 90117)) (node (lf 88859811120682653817520134) (lf 6715299469142098378768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 765686706665242632) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 92919001391241) (lf 3522875) (lf 1062977062656868400) (lf 92919001391241)) (node (lf 15906218155) (lf 1143993478645497872) (lf 15906218155) (lf 15906218155)) (node (lf 13893214411) (lf 100063880101942) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 91262686642188) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 3449251) (lf 9445777902016500924472) (lf 26939175854089)) (node (lf 4094107699) (lf 7600842268271616311320) (lf 4094107699) (lf 4094107699)) (node (lf 53331750363153) (lf 9371900865823608832078) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913489) (lf 8560054940210190172174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280490633) (lf 918841536971112478) (lf 9445831973799331790956) (lf 119307280490633)) (node (lf 94905178124558541550665770) (lf 7822194193255813709854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 1004407182856798264) (lf 5973385289) (lf 5973385289)) (node (lf 17249001705) (lf 8781695095570539806740) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 872488965) (lf 3195149) (lf 9445795908718429044778) (lf 872488965)) (node (lf 57727649128487) (lf 7600770206279531741200) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 900814488306401324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007269) (lf 7010564463514253410312) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 3490121) (lf 8781478939281100046386) (lf 13624270987)) (node (lf 25841409253391) (lf 8855364976076177129488) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 1080963974449463350) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630434348) (lf 104457765781516) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9731948680) (lf 3539327) (lf 8781532987974186729532) (lf 9731948680)) (node (lf 34638441930791) (lf 83569326637080) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118928) (lf 1144046255204171888) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192107241) (lf 9445615749340171108366) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579275) (lf 1144021519279570988) (lf 10671579275) (lf 10671579275)) (node (lf 4228341807) (lf 819742000042917918) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608356753915930) (lf 1153037515835310142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760108089528) (lf 936839987327270950) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 936849882931986480) (lf 9597689991)) (node (lf 15637881001) (lf 756683910557270032) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453641) (lf 927836089560449068) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 8560136001704948105224) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 3490135) (lf 8781695112063214223410) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 7379409281792660979736) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 139646433230906) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 1098979471933243404) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704425477) (lf 954842291477176336) (lf 9002893917958615629886) (lf 5704425477)) (node (lf 100617327796375) (lf 9371864807339775852568) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 950352989795991572) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 855765297221992468) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552459926) (lf 139651063988282) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 8855337962174994251806) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 747672307484426248) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792886373586534460) (lf 7231970444888118886438) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 1044939574134423600) (lf 79791760605864921497911300)) (node (lf 128654538801323) (lf 9371729694952907980816) (lf 128654538801323) (lf 128654538801323)) (node (lf 128107132035269) (lf 7822338317239982850094) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 8781695088973470040072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96217938911367) (lf 3178857) (lf 7674701319752812838968) (lf 96217938911367)) (node (lf 62125695672337) (lf 756688308603781144) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 1144024264971616328) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 1062957271447273484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 918817891967852568) (lf 9003056050843736145988) (lf 10671546515)) (node (lf 466969) (lf 6346436652957855711262) (lf 466969) (lf 466969)) (node (lf 1827033) (lf 1062965521945559082) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 9445561709443177447444) (lf 2023543) (lf 2023543))) (node (node (lf 11611218053) (lf 116554675683395) (lf 11611218053) (lf 11611218053)) (node (lf 516145) (lf 954849990743326750) (lf 516145) (lf 516145)) (node (lf 8657838161) (lf 6789068426640514777096) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099197104318) (lf 828755793683021866) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 8707709972986590625834) (lf 1106053)) (node (lf 100616656707719) (lf 7600743184681767469072) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 9371864816135868874792) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7674611221371986198536) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 1071986461069115440) (lf 6198790635083801870468)) (node (lf 1433647) (lf 900799096754339856) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 900819987475267638) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 1044926379994693644) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 3391869) (lf 9445804923614265196600) (lf 44533509398543)) (node (lf 7852236851) (lf 783709906368053272) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595533) (lf 1080977168588996686) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084186217) (lf 855761998687109134) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 972861642219094152) (lf 1080971123556745246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499771) (lf 6715398556030482104350) (lf 499771) (lf 499771)) (node (lf 5973286937) (lf 1153022668267216952) (lf 5973286937) (lf 5973286937)) (node (lf 17248985273) (lf 9445795896623801139220) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 828760191729549360) (lf 4630618117)) (node (lf 31339370061833) (lf 711647914283483152) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 6936804508817045258248) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3408207) (lf 8707709977384637136946) (lf 42334217707533)) (node (lf 61027123585063) (lf 954842294161932304) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306960662733) (lf 109957605818426) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 129749620228108) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358941237384) (lf 878288798419763216) (lf 8781587031169715273788) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 7527172385566955733016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 6936723450620822208532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14765211796) (lf 107214597996598) (lf 14765211796) (lf 14765211796)) (node (lf 4228309023) (lf 900806791725006878) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 1098994320709419076) (lf 2056413) (lf 2056413)) (node (lf 8389615675) (lf 6789203551122010554406) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 1098979471933243440) (lf 10134610055)) (node (lf 1400875) (lf 7527046280379342618640) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1144008871808598060) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 7674701293364533772296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 3318163) (lf 9445795913116475555890) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 711652310450946072) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858300559) (lf 7822338331533634011208) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332567834670) (lf 936852081955274764) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268876933) (lf 107212048171024) (lf 9445777905315035807806) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 927825094444171288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 1153037513016737812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 1062930883168043028) (lf 16577880243) (lf 16577880243))) (node (node (lf 253977) (lf 1080973874818842696) (lf 253977) (lf 253977)) (node (lf 140200551833759) (lf 7822338308443889827870) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 855758700151930888) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 8781496947082539794470) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 84122371432583) (lf 3391797) (lf 1153025966801928240) (lf 84122371432583)) (node (lf 1417261) (lf 7600878292670588829712) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 927837187193028654) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 9445831918823750402056) (lf 16175145161) (lf 16175145161))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 9002866893062316474424) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 774702702684110872) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 927853681746493516) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 1153035862406725644) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159239) (lf 107212585041944) (lf 9445804930211334963268) (lf 12282159239)) (node (lf 12416639145) (lf 7600815249972386922526) (lf 12416639145) (lf 12416639145)) (node (lf 1728711) (lf 116011093688368) (lf 1728711) (lf 1728711)) (node (lf 2023667) (lf 8707709960891962720276) (lf 2023667) (lf 2023667))) (node (node (lf 11544100996) (lf 1144030866671910996) (lf 11544100996) (lf 11544100996)) (node (lf 8657543225) (lf 1144001175227203614) (lf 8657543225) (lf 8657543225)) (node (lf 876647) (lf 7674512142180183867400) (lf 876647) (lf 876647)) (node (lf 70927023841393) (lf 1062942977795948586) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8707718980185845383210) (lf 1138823)) (node (lf 819750800968704134) (lf 684626316519211024) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 97926681115943859833552900) (lf 1144006672785342504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 855758700152225800) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399558) (lf 3195205) (lf 1153052355081388080) (lf 7379454317793767399558)) (node (lf 61026184060971) (lf 7600977371862391160848) (lf 61026184060971) (lf 61026184060971)) (node (lf 42336231399437) (lf 918834385984782390) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 846770192460890124) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473613) (lf 3506557) (lf 8560145037491505184828) (lf 3288473613)) (node (lf 7852204053) (lf 7822239225953552613400) (lf 7852204053) (lf 7852204053)) (node (lf 132505178595473) (lf 116556554829908) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722499121) (lf 9445534684546878291982) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972878684850651272) (lf 107213658783784) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 68723570860077) (lf 8855220868584682405918) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777865) (lf 1062972120223285308) (lf 1777865) (lf 1777865)) (node (lf 17248887001) (lf 6936741474914936373286) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 1044932977064558640) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 6715371526736136437776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893181639) (lf 900814491796176940) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270329483274) (lf 3539279) (lf 8560145031993947045938) (lf 9887797121270329483274)) (node (lf 105015105904807) (lf 1143993478645809168) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062970472298815690) (lf 112156629106746) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218402152652) (lf 855781789896425484) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10134659219) (lf 819734301515366416) (lf 8781695117560772362300) (lf 10134659219)) (node (lf 105015777091751) (lf 8855337958876459368472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 116010422517772) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 6567806583544469602324) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14765490324) (lf 107214598537270) (lf 14765490324) (lf 14765490324)) (node (lf 8523341855) (lf 86867861520414) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 1153049062921994344) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 6936804525309719674918) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 936852081955274800) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 9371720687753653223440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877768) (lf 819750796135940142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145191) (lf 9002893888271801679880) (lf 16175145191) (lf 16175145191))) (node (node (lf 96216999387271) (lf 3473761) (lf 7231970454783723536440) (lf 96216999387271)) (node (lf 3288719401) (lf 6346436649659320827928) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 927851480844189768) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090799) (lf 1153024867290284044) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954846693886673028) (lf 1143993478645571600) (lf 9003083069142965534782) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 954846692208443416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 1153012772662566950) (lf 729111) (lf 729111)) (node (lf 68727329415253) (lf 7674647256766074994708) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 204817) (lf 954875284275494988) (lf 204817) (lf 204817)) (node (lf 139650796011678) (lf 9371864810638310735902) (lf 139650796011678) (lf 139650796011678)) (node (lf 1810637) (lf 1152996279987568648) (lf 1810637) (lf 1810637)) (node (lf 141304358985967) (lf 8560145025396877279270) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 1071964470836232240) (lf 110511187370119)) (node (lf 33538124898317) (lf 819734305340571664) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 9371900848231422787630) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 1152999578522468364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574581174406) (lf 3342701) (lf 9445615772429915291704) (lf 7600842271574581174406)) (node (lf 7717969971) (lf 7822194189957278826520) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434513) (lf 9371900864724097204300) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762097385646) (lf 1153052355081388044) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410069) (lf 107212585271320) (lf 9445777915210640457808) (lf 3825410069)) (node (lf 34638710399027) (lf 756691607138664478) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 140751649374256) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 8707718968091217477652) (lf 17114783987) (lf 17114783987))) (node (node (lf 15302230148) (lf 13087244384) (lf 15302230148) (lf 15302230148)) (node (lf 466993) (lf 774711501327269928) (lf 466993) (lf 466993)) (node (lf 1990885) (lf 6272640657369000624136) (lf 1990885) (lf 1990885)) (node (lf 8658083953) (lf 6936777505910978658346) (lf 8658083953) (lf 8658083953))))) (node (node (node (node (lf 1597579) (lf 3227913) (lf 9445669807928862441514) (lf 1597579)) (node (lf 1035927981531652230) (lf 6715326490739862650896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111478853765) (lf 783720899605282860) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1062924286098276360) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3375433) (lf 7231952437086679138354) (lf 2885787659)) (node (lf 34637904994319) (lf 918813497142902800) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162573) (lf 8855392018564662329398) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 1098971775351734284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957257) (lf 3408255) (lf 9445588753031174275132) (lf 5435957257)) (node (lf 11363716799950966112276) (lf 9371765728147973521432) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132505178546321) (lf 1144030862041382996) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926083956785) (lf 7674692289463813898254) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1302683) (lf 918828887084204067) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 7379517371482252951582) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 1153024867290570812) (lf 761883) (lf 761883)) (node (lf 1153056760913527000) (lf 828753594659766310) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1105927) (lf 3473695) (lf 1153019369732063280) (lf 1105927)) (node (lf 101716168335497) (lf 7600815242275805528080) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 8855355984270085161004) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 9445561702846107680776) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 3473749) (lf 9445615769131380408370) (lf 25840603766799)) (node (lf 131404458746027) (lf 6346391613663047041048) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028331806735) (lf 116556554731578) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 846777889042399244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 900799095143686160) (lf 9445795918614033694780) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7822338305145354944536) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 116012436029452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837136) (lf 9445498659048394145812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 87421577519247) (lf 116561319460922) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576082975) (lf 7527172388865490616350) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 1153052361456877678) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658419772) (lf 8560118003799113007142) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 40133852274697) (lf 3522863) (lf 1098981670956531760) (lf 40133852274697)) (node (lf 96218878664843) (lf 7822203192758487072784) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107132035271) (lf 95663954542638) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 8781587002582412951560) (lf 15638257833) (lf 15638257833))) (node (node (lf 113811198713999) (lf 3195235) (lf 8781496956978144444472) (lf 113811198713999)) (node (lf 62125695688721) (lf 7527028270378879615000) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092566125265038) (lf 954873080487510088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 1071961172301299724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 878297595049787416) (lf 8781587035567761784900) (lf 10268893331)) (node (lf 3825655833) (lf 1143997876692320280) (lf 3825655833) (lf 3825655833)) (node (lf 581655) (lf 950357389318963242) (lf 581655) (lf 581655)) (node (lf 7852564565) (lf 7231952420594004721684) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089471254298640) (lf 113262784675918) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 4228358193) (lf 927828392979054622) (lf 4228358193) (lf 4228358193)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271)) (node (lf 140204578824383) (lf 9445777892120896274470) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110510650499205) (lf 3391803) (lf 1062963868517138480) (lf 110510650499205)) (node (lf 59927477755949) (lf 954842291477364752) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769480) (lf 1080959576402952238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 855765297221763084) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973581) (lf 3457393) (lf 9002947957855609290808) (lf 1140973581)) (node (lf 12215279762) (lf 9371720692151699734552) (lf 12215279762) (lf 12215279762)) (node (lf 62128917192781) (lf 1080976069077368908) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202605) (lf 7010510423617259749390) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122774184073) (lf 878297595452440606) (lf 9445795942803289505896) (lf 84122774184073)) (node (lf 34638576050203) (lf 774706001218994206) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023575) (lf 1153037515030003762) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 9445615752638705991700) (lf 16577781943) (lf 16577781943))) (node (node (lf 56628540203047) (lf 5829855753602429288464) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806492702015303909424) (lf 783718702461075496) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 1892547) (lf 7010510420318724866056) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 7231952432688632627242) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 7010609518202224869418) (lf 90119)) (node (lf 100617059377319) (lf 684626312090026000) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 6789167505832317108232) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3350935) (lf 1071984262045827120) (lf 110511187435657)) (node (lf 130304812884139) (lf 7527172381168909221904) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 1144014369366425654) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 846767993437601804) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3187075) (lf 8781713129760258621496) (lf 44531361898505)) (node (lf 3825623061) (lf 7822203197156533583896) (lf 3825623061) (lf 3825623061)) (node (lf 62127843385361) (lf 1080977167783559246) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913457) (lf 801718802353356814) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007061) (lf 927848736225869854) (lf 9445831974898843418734) (lf 119309428007061)) (node (lf 94905178124558541550665754) (lf 774706003769131038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 950373882933149752) (lf 5973385241) (lf 5973385241)) (node (lf 17249001657) (lf 9445777882225291624468) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 9003083058147849257002) (lf 1409359877)) (node (lf 31338833174537) (lf 7822131135164449013776) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 918828887084318764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876165) (lf 7674647250169005228040) (lf 1876165) (lf 1876165))) (node (node (lf 11476885643) (lf 3375437) (lf 9445561725935851864114) (lf 11476885643)) (node (lf 61026049810471) (lf 927820696397660176) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 1144014369366966326) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824868412175078228012) (lf 107756703318028) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114358941237384) (lf 684626312694005776) (lf 9445615774628938547260) (lf 114358941237384)) (node (lf 34638307680295) (lf 1080947480969297944) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360086160) (lf 950352988990685192) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363565) (lf 9445795893325266255886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12684845205) (lf 878301994572759086) (lf 12684845205) (lf 12684845205)) (node (lf 4228341791) (lf 8855256897381701435422) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 1153044112905076798) (lf 1827037) (lf 1827037)) (node (lf 1153055660596461752) (lf 1044926379994775590) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 1044936275599491120) (lf 10134560903)) (node (lf 15637749897) (lf 9371702673355143708688) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 954857685445673004) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 8707709954294892953608) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81605370651179753903570950) (lf 3359067) (lf 9445777898717966041138) (lf 81605370651179753903570950)) (node (lf 131404458745999) (lf 7526983234382605828120) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 131949717749818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1153022668266995724) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268876947) (lf 954842291477438480) (lf 9445615775728450175038) (lf 10268876947)) (node (lf 105015642742935) (lf 7822347312344609701912) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 116008409235476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 882786895388868628) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552459918) (lf 918844288233209928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 900806795214782494) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 74770012012552) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 7674692302657953431590) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869319544422404) (lf 3326257) (lf 1062953972912341040) (lf 79791760605869319544422404)) (node (lf 1053937981860438154) (lf 819734300911386640) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455598217) (lf 918829987938271278) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 9445777875628221857800) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955783) (lf 3211625) (lf 8560145035292481929272) (lf 113810124955783)) (node (lf 3288670225) (lf 9371702677753190219800) (lf 3288670225) (lf 3288670225)) (node (lf 62127843434573) (lf 7822347340931912024140) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 1153029265336860684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159251) (lf 918841536568459288) (lf 9445777908613570691140) (lf 12282159251)) (node (lf 3825541145) (lf 6420223629252828135454) (lf 3825541145) (lf 3825541145)) (node (lf 1777863) (lf 1098994318964588586) (lf 1777863) (lf 1777863)) (node (lf 7986896951) (lf 7010609506107596963860) (lf 7986896951) (lf 7986896951))) (node (node (lf 15369347241) (lf 116561319559252) (lf 15369347241) (lf 15369347241)) (node (lf 8657559601) (lf 9371900839435329765406) (lf 8657559601) (lf 8657559601)) (node (lf 106390194929471084095537232) (lf 6936642379230459625480) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881518900173848766) (lf 846770192460939306) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 8781496949281563050026) (lf 1138821)) (node (lf 127005875314855) (lf 7822104113566684741648) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336097181701) (lf 954855486422417448) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 9445498652451324379144) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 1099008059235991600) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 8855337954478412857360) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 8855337975369133785142) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1153012772662198284) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957193) (lf 3416479) (lf 9445831945212029468728) (lf 1140957193)) (node (lf 7852154901) (lf 819738698957897752) (lf 7852154901) (lf 7852154901)) (node (lf 114912858316945) (lf 9372026966613175435342) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 936826793187737614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667668) (lf 107212987924510) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094124077) (lf 783713200473751582) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 1153022668267315256) (lf 14564368585) (lf 14564368585)) (node (lf 16443580633) (lf 9445804903823055896596) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 846774590507466800) (lf 4630683653)) (node (lf 57728186064937) (lf 9371657637358869921808) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 7600959372857044434988) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 7010591485112017682440) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652990688889487364) (lf 3440975) (lf 8781496953679609561138) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 9371900831738748370960) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 109959484866618) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 134148203610124) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13959831688) (lf 756683906732064784) (lf 9002947960054632546364) (lf 13959831688)) (node (lf 93696104730989123407757334) (lf 7600959361861928157208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 116008409006092) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 7010510426915794632724) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120958896783508) (lf 927848737836482614) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523341879) (lf 918821190502924318) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 1153037516237963332) (lf 1810587) (lf 1810587)) (node (lf 8523833403) (lf 7010564480006927826982) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 1153022668266995760) (lf 11208351879)) (node (lf 32438747504683) (lf 7600833256674315042832) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 1080958476891324460) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 9002866866674037407752) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387275) (lf 3375457) (lf 9445804920315730313266) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 8855148807692109463576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858267791) (lf 918844281589432392) (lf 114912858267791) (lf 114912858267791)) (node (lf 110620845065368920025317422) (lf 1044938474622779404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295441557) (lf 1080943082922860560) (lf 8781713133058793504830) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 9371873814539030609944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1153044110086504468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 1071938082557001748) (lf 16846315699) (lf 16846315699))) (node (node (lf 6509813785) (lf 109964250021960) (lf 6509813785) (lf 6509813785)) (node (lf 140200551768223) (lf 918821191845249054) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369933) (lf 936823494652559368) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711701987074490430) (lf 9002857875967457067046) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 92918464454791) (lf 3424565) (lf 936856480001851440) (lf 92918464454791)) (node (lf 33538393350187) (lf 7822239221555506102288) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668971721) (lf 927837189072076846) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145129) (lf 78068546912268) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600770206283894702214) (lf 3178861) (lf 9445588750832151019576) (lf 7600770206283894702214)) (node (lf 91882494582086001678942224) (lf 7379472332187444281368) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523123217) (lf 954875277631717452) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017710) (lf 1062977062656868364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6715326495144419672198) (lf 1080971123154092056) (lf 9445831951809099235396) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 7822176178857304195102) (lf 12416639129) (lf 12416639129)) (node (lf 2023635) (lf 122608163455024) (lf 2023635) (lf 2023635)) (node (lf 2089207) (lf 9445579723841686962196) (lf 2089207) (lf 2089207))) (node (node (lf 15302230184) (lf 131954482479200) (lf 15302230184) (lf 15302230184)) (node (lf 499761) (lf 1080950780309930014) (lf 499761) (lf 499761)) (node (lf 106994141370981130044981282) (lf 8707529810309797806088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023841377) (lf 1098971775351783466) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 9002866885365735079978) (lf 1204359)) (node (lf 1035927981531660455) (lf 9371630615761105649680) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747322053) (lf 9372026945722454507560) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 882780298319101960) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 1153055653616320560) (lf 7379454317793767399556)) (node (lf 34637904994343) (lf 7822338300747308433424) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551710733) (lf 8855355989767643299894) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 855777391849848844) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3539325) (lf 8707718990081450033212) (lf 5435957261)) (node (lf 7852236821) (lf 819738701508034584) (lf 7852236821) (lf 7852236821)) (node (lf 132505178579145) (lf 1144030862041153620) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084153425) (lf 7674674275065304383502) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1269787) (lf 878301994438541356) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 783713204902936606) (lf 499757) (lf 499757)) (node (lf 14564270233) (lf 1071972722408276028) (lf 14564270233) (lf 14564270233)) (node (lf 17248886969) (lf 7231889380094826070054) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1220741) (lf 3490073) (lf 1062947375842476080) (lf 1220741)) (node (lf 12416524455) (lf 756683906128085008) (lf 12416524455) (lf 12416524455)) (node (lf 15503794375) (lf 9371846803936382615596) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 3375445) (lf 8707718984583891894322) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 1080943083728535568) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 112158508154938) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994218402152620) (lf 936846584397053964) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 9445777904215524180028) (lf 12013707411)) (node (lf 105015777091735) (lf 900803496679899160) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 116010825220108) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 6789167512429386874900) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 1144021519950659638) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 1080950779504181278) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 1099008065611399276) (lf 2056403) (lf 2056403)) (node (lf 139654823035114) (lf 7010591501604692099110) (lf 139654823035114) (lf 139654823035114)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 1044938474622779440) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 6715398548333900709904) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455614661) (lf 9371765740242601426990) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 9445615746041636225032) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431687) (lf 3490145) (lf 7674692312553558081592) (lf 113809185431687)) (node (lf 62125695688745) (lf 6715371531134182948888) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297862) (lf 8855365006862502707272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 936853181466918924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 1144021517400522768) (lf 9445804926912800079934) (lf 1237015)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 974931) (lf 1153012772662665254) (lf 974931) (lf 974931)) (node (lf 8389566579) (lf 8707664924895688933396) (lf 8389566579) (lf 8389566579))) (node (node (lf 6509764625) (lf 112163273048140) (lf 6509764625) (lf 6509764625)) (node (lf 139650795946142) (lf 7822347315643144585246) (lf 139650795946142) (lf 139650795946142)) (node (lf 794719) (lf 639585917098639368) (lf 794719) (lf 794719)) (node (lf 141304358985919) (lf 9445588740936546369574) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 110512261111943) (lf 3408183) (lf 1098986069003108400) (lf 110512261111943)) (node (lf 59927477723179) (lf 9371765723749927010320) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 1080959575597514798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 81367081844748) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 8560226100085774745656) (lf 7600842271574514024582)) (node (lf 7718002739) (lf 774702705234247704) (lf 7718002739) (lf 7718002739)) (node (lf 53331750395977) (lf 1080976068271931468) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372022478413690945710) (lf 1153055653616320524) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 31337759285257) (lf 1144021517937393688) (lf 8781713142954398154832) (lf 31337759285257)) (node (lf 34638710399019) (lf 9371702681051725103134) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 140752454680624) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 8781505944386189901844) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 139651063988320) (lf 1368103) (lf 1368103)) (node (lf 8657510449) (lf 7600842277067709333544) (lf 8657510449) (lf 8657510449)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163)) (node (lf 8658083937) (lf 9002812842170206535722) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1597587) (lf 3293449) (lf 8781695107665167712298) (lf 1597587)) (node (lf 1384489) (lf 711647909854298128) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 783720901484331052) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1071931485487235080) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3408201) (lf 7674674294856513683506) (lf 2885804043)) (node (lf 61027123601455) (lf 9371864802941729341456) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551661581) (lf 1080963973644025910) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1153014971685486604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 3441023) (lf 7674728343549600366652) (lf 44533509398537)) (node (lf 1387172460931465236) (lf 900803493190123544) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1080978823360118984) (lf 131949717749856) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 111225898279995991998988336) (lf 8707709957593427836942) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269907) (lf 954870334929666092) (lf 1269907) (lf 1269907)) (node (lf 1548460) (lf 7527091324072197799966) (lf 1548460) (lf 1548460)) (node (lf 1007691) (lf 1153044112770859068) (lf 1007691) (lf 1007691)) (node (lf 1153056760913526968) (lf 846767993437683750) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 846777889042399280) (lf 1006706695)) (node (lf 128105521160359) (lf 7822176171160722800656) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 7010609499510527197192) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 3490133) (lf 9002947954557074407474) (lf 43432789811215)) (node (lf 131403384971407) (lf 6420178589958019465240) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1144030862041055290) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994217999302828) (lf 855785088431357964) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1220629) (lf 918813493921603600) (lf 9445804925813288452156) (lf 1220629)) (node (lf 105015642841255) (lf 918817893310365720) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726246480931749908) (lf 134154579509260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731804368) (lf 801722100888240148) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 105014032031887) (lf 13087014970) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 7600959365160463040542) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 1153055659186454644) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658288700) (lf 9002839861568947552294) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3178801) (lf 1153024867290284080) (lf 40134926016521)) (node (lf 129204361732267) (lf 783705506442493968) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614601) (lf 95665833590830) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 9002947931467330224136) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911371) (lf 3228003) (lf 9002857885863061717048) (lf 96217938911371)) (node (lf 3288703017) (lf 7600815246673852039192) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 1080973869248675912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735727) (lf 1098982770468175884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671562903) (lf 878301993096364056) (lf 9445669822222513602628) (lf 10671562903)) (node (lf 3825655849) (lf 1080947481775046680) (lf 3825655849) (lf 3825655849)) (node (lf 974871) (lf 950360687853895722) (lf 974871) (lf 974871)) (node (lf 16443662549) (lf 7674674278363839266836) (lf 16443662549) (lf 16443662549))) (node (node (lf 319523) (lf 113262784905294) (lf 319523) (lf 319523)) (node (lf 516157) (lf 9371873817837565493278) (lf 516157) (lf 516157)) (node (lf 1827023) (lf 9445372551661757775880) (lf 1827023) (lf 1827023)) (node (lf 140204310388927) (lf 9445795906519405789222) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 92919001325701) (lf 3440955) (lf 1071971067906097200) (lf 92919001325701)) (node (lf 59926672416781) (lf 79171280125968) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 1144009971320455214) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 936830091722391564) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 3482023) (lf 8707908139066776682552) (lf 26939175854093)) (node (lf 16241836211) (lf 6715398552731947221016) (lf 16241836211) (lf 16241836211)) (node (lf 53331750395921) (lf 1144026463994871884) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 9445480641351349747726) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462613) (lf 878301993499017246) (lf 9445804950002544263272) (lf 101715094462613)) (node (lf 32439015923739) (lf 7379472335485979164702) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002143725928598) (lf 1153044112099770418) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249001717) (lf 9002947938064399990804) (lf 17249001717) (lf 17249001717))) (node (node (lf 88858040197222780681601030) (lf 6198790635077291409424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 819747497601056808) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 7674674290458467172394) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 7231970447087142141994) (lf 548871)) (node (lf 96218610196615) (lf 7379382255796850196496) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 900812290893873192) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 6936741458422261956616) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3375425) (lf 1099005860212703280) (lf 110512261177481)) (node (lf 15906349229) (lf 7600959357463881646096) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 7527172402059630149686) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 855775192826560524) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473615) (lf 3219847) (lf 9003074058645175894072) (lf 3288473615)) (node (lf 7852204083) (lf 783709904489005080) (lf 7852204083) (lf 7852204083)) (node (lf 62128917192721) (lf 113258019946574) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084202545) (lf 828740400520232974) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119309428007049) (lf 954870333990141982) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550600218) (lf 774706005648179230) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 1062965522885083192) (lf 6510288969) (lf 6510288969)) (node (lf 17248985321) (lf 8781713109969049321492) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 9445804915917683802154) (lf 4630585349)) (node (lf 57728185999399) (lf 711647912404434960) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 94564442914860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 9002812823478508863496) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3457357) (lf 7010609522600271380530) (lf 13624500363)) (node (lf 61027123585067) (lf 954842292282884112) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871749) (lf 918844280247222330) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623227781164) (lf 114354578391052) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114358941237384) (lf 878285499884830736) (lf 8560226102284798001212) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 83571205685272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823225868432) (lf 116007603929096) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192107217) (lf 9445831922122285285390) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607381) (lf 107214061125678) (lf 14832607381) (lf 14832607381)) (node (lf 8523341883) (lf 819742001921966110) (lf 8523341883) (lf 8523341883)) (node (lf 1810643) (lf 950373883738456132) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 1098969576328527910) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 1062950674377408560) (lf 11208302727)) (node (lf 128105521160329) (lf 6715389541134645952528) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 1080958476085887020) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 9445579717244617195528) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 8781713126461723738162) (lf 81605370723237347941498886)) (node (lf 855780147877691534) (lf 7600770210677578252312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 139646433460282) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438291535) (lf 855787287454646284) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 954870333050617872) (lf 8707908142365311565886) (lf 117108257235091)) (node (lf 135802505322663) (lf 927825092565123096) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 950367283447365652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 936830091722620948) (lf 16846332147) (lf 16846332147))) (node (node (lf 999903581552427150) (lf 927851487487967304) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015642808479) (lf 9371846796239801221150) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389402717) (lf 828737101985054728) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634747998) (lf 8560136018197622521894) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 79791760605869320014209030) (lf 3227955) (lf 1071961172301299760) (lf 79791760605869320014209030)) (node (lf 128654404575370) (lf 7379517363785671557136) (lf 128654404575370) (lf 128654404575370)) (node (lf 128107668906181) (lf 918829989817319470) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241449) (lf 9445795890026731372552) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198697607) (lf 3228009) (lf 8707718987882426777656) (lf 113811198697607)) (node (lf 7583703081) (lf 6420241640352802766872) (lf 7583703081) (lf 7583703081)) (node (lf 44535523155985) (lf 927853679867445324) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452463) (lf 1062963868517138444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 927848735823216664) (lf 9003074065242245660740) (lf 10671546503)) (node (lf 3825541145) (lf 6715371534432717832222) (lf 3825541145) (lf 3825541145)) (node (lf 2023641) (lf 116010422517808) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 7231970434992514236436) (lf 8523800631) (lf 8523800631))) (node (node (lf 15369314437) (lf 1080980471888609364) (lf 15369314437) (lf 15369314437)) (node (lf 4094107697) (lf 1080950779504492574) (lf 4094107697) (lf 4094107697)) (node (lf 843877) (lf 7010429355525432049672) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 855777391849898026) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 9445579735936314867754) (lf 1204357)) (node (lf 100617059360903) (lf 684626314640162832) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1080956277062631464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 828737101985349640) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 1153051255569743920) (lf 7379454313395251101828)) (node (lf 34637904994347) (lf 900799098633388048) (lf 34637904994347) (lf 34637904994347)) (node (lf 8634004080183119200394) (lf 900819989354315830) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 93461709930508) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 3441021) (lf 7231979464182001549372) (lf 26939175837705)) (node (lf 4094107669) (lf 7527091320773662916632) (lf 4094107669) (lf 4094107669)) (node (lf 132505178595529) (lf 1144027563506499662) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 1152999578522746894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969822186296669536392) (lf 1144021518340046878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107771) (lf 7822203200455068467230) (lf 8389107771) (lf 8389107771)) (node (lf 1777877) (lf 950373883201585212) (lf 1777877) (lf 1777877)) (node (lf 16443580601) (lf 9445831925420820168724) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 855781789896425520) (lf 10000343173)) (node (lf 57727649128457) (lf 6346436645261274316816) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912811079) (lf 7822320301741961707564) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 9445579740334361378866) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 1080943082923098128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990906280989769924) (lf 1144024264971190330) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057627309) (lf 140746078683148) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 783705504496336912) (lf 9445669817824467091516) (lf 1204243)) (node (lf 105015777091763) (lf 7822320290746845429784) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 116009885581324) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 9445480644649884631060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14765490330) (lf 107214598307894) (lf 14765490330) (lf 14765490330)) (node (lf 4228243487) (lf 927828389891883038) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 1153044113307729988) (lf 1827019) (lf 1827019)) (node (lf 8255266875) (lf 9002812839971183280166) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 855787287454646320) (lf 13355835527)) (node (lf 32438747488267) (lf 774698307187736592) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135754527527676485877828) (lf 1144008871808827436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960348811304) (lf 9445588724443871952904) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113809185431691) (lf 3408225) (lf 9445831941913494585394) (lf 113809185431691)) (node (lf 1071961176664227982) (lf 711652312329994264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967695) (lf 8855355999663247949896) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 1062952873400696844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235077) (lf 79173159247888) (lf 9003074061943710777406) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 954846690329395224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 950352991003951142) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 1098959680723877908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253969) (lf 1144024269602144328) (lf 253969) (lf 253969)) (node (lf 105015575691422) (lf 8855355976573503766558) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832804045) (lf 1044909887320064008) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 9445579733737291612198) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110510650499207) (lf 3506485) (lf 1044942872669356080) (lf 110510650499207)) (node (lf 26941055131661) (lf 819734303461523472) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 954858784957300782) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 846754799297871884) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7674728341350577111096) (lf 7600842263877932630150)) (node (lf 1466419) (lf 7527046284777389129752) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 8855392030659290234956) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1153049056546455564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 83571205496856) (lf 8707908152260916215888) (lf 1253401)) (node (lf 12416524441) (lf 756691605259616286) (lf 12416524441) (lf 12416524441)) (node (lf 1728663) (lf 130856849883184) (lf 1728663) (lf 1728663)) (node (lf 2023655) (lf 7231979442191768993812) (lf 2023655) (lf 2023655))) (node (node (lf 125355869667460) (lf 8322285603) (lf 125355869667460) (lf 125355869667460)) (node (lf 8657543217) (lf 1144001175227432990) (lf 8657543217) (lf 8657543217)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (node (lf 8658083965) (lf 1153014971685535786) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 9445588743135569625130) (lf 1597575)) (node (lf 1035923583082487942) (lf 6198817656675055681552) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840344261) (lf 1144006672785571880) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 936823494652854280) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3293509) (lf 6936804531906789441586) (lf 1138699)) (node (lf 26941189316623) (lf 918813495263854608) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 927841585239539766) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 936842186350477324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398541) (lf 3359103) (lf 8781505966376422457404) (lf 44533509398541)) (node (lf 1387141674337452052) (lf 8855256894083166552088) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 114912724066449) (lf 1080980467123880020) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084153393) (lf 9445561706144642564110) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3959676955) (lf 107213926907948) (lf 3959676955) (lf 3959676955)) (node (lf 1024061) (lf 9371729702649489375262) (lf 1024061) (lf 1024061)) (node (lf 1777817) (lf 1153024867290472508) (lf 1777817) (lf 1777817)) (node (lf 17248755897) (lf 9445498668943998795814) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 1071954575231434800) (lf 13221666949)) (node (lf 11342766217) (lf 7379454313390888255504) (lf 11342766217) (lf 11342766217)) (node (lf 13490512007) (lf 7600977387255553949740) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 8781478916191355863048) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483268) (lf 3391829) (lf 9445588747533616136242) (lf 9887797121270329483268)) (node (lf 131403384971431) (lf 1143993478646038544) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298815684) (lf 113256140750906) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8855504637150434525356) (lf 1098976173398310924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 79169333968912) (lf 8781713131959281877052) (lf 12013723795)) (node (lf 135802505339063) (lf 9371846792941266337816) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 116011227922444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 7010528441314304147476) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4228112399) (lf 109964249595962) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148511) (lf 86869740568606) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1153051261139943532) (lf 1728667) (lf 1728667)) (node (lf 70926889558125) (lf 7231952430489609371686) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1122313) (lf 3326251) (lf 1062952873400696880) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 783705503892357136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 900815587818029102) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938927759) (lf 3514795) (lf 8560136028093227171896) (lf 96217938927759)) (node (lf 3288719377) (lf 756688304174596120) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 927851482723237960) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 1044939574134423564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 878288798956634136) (lf 9445831948510564352062) (lf 3691192343)) (node (lf 466999) (lf 1080947480969609240) (lf 466999) (lf 466999)) (node (lf 679959) (lf 1153044111294464038) (lf 679959) (lf 679959)) (node (lf 8389566565) (lf 9445534687845413175316) (lf 8389566565) (lf 8389566565))) (node (node (lf 794649) (lf 1080976073842098252) (lf 794649) (lf 794649)) (node (lf 1144019320927797406) (lf 927828391100006430) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 778319) (lf 6789041405042750504968) (lf 778319) (lf 778319)) (node (lf 141304358953199) (lf 9445615762534310641702) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 84122371432581) (lf 3424567) (lf 1153029265336860720) (lf 84122371432581)) (node (lf 59926403964941) (lf 900799095143612432) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 95665833902126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 801722100888010764) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3342703) (lf 8707800052675719594040) (lf 1187857)) (node (lf 92487031319406406267060242) (lf 8855211858086892765208) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843418185) (lf 112158508318796) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 9445399576558056931342) (lf 1974385) (lf 1974385))) (node (node (lf 3825410057) (lf 878294296917508126) (lf 9445795929609149972560) (lf 3825410057)) (node (lf 33539064487979) (lf 6420241643651337650206) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 950367285460631602) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 9445588731040941719572) (lf 17114783975) (lf 17114783975))) (node (node (lf 30239724216359) (lf 131954482577520) (lf 30239724216359) (lf 30239724216359)) (node (lf 1056825) (lf 783718700582027304) (lf 1056825) (lf 1056825)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 70926889525345) (lf 9445534699940041080874) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 873778601320824964) (lf 3326217) (lf 9445777894319919530026) (lf 873778601320824964)) (node (lf 31339370061863) (lf 7379409277394614468624) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 819749696624312364) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941733) (lf 1152996279987863560) (lf 1941733) (lf 1941733))) (node (node (lf 10403045515) (lf 3424585) (lf 8560118010396182773810) (lf 10403045515)) (node (lf 61026184060943) (lf 7822347307946563190800) (lf 61026184060943) (lf 61026184060943)) (node (lf 59929625468941) (lf 100063880413238) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630956) (lf 101158828245004) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5436219409) (lf 3473791) (lf 8560172059089269456956) (lf 5436219409)) (node (lf 1387172460931514388) (lf 927825091356999704) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 941365585509941392) (lf 1144046255204073568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111225898279995991730552880) (lf 9445579720543152078862) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269899) (lf 107213927219244) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 7600878300367170224158) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1004410481794383934) (lf 614427) (lf 614427)) (node (lf 1153056760913395896) (lf 855775192826642470) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 855785088431358000) (lf 2617319431)) (node (lf 128104447402121) (lf 756683908678221840) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 7822347323339725979692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7231970428395444469768) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 3539285) (lf 9445669812326908952626) (lf 43433863553039)) (node (lf 105015105872015) (lf 6715326495137909162008) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 131948912312378) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 936849882931986444) (lf 1957999) (lf 1957999))) (node (node (lf 1677893637) (lf 927820693310562320) (lf 9445831947411052724284) (lf 1677893637)) (node (lf 105015642841239) (lf 8855355973274968883224) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 140751649374220) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011597586640) (lf 828743699055116308) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 105014031999119) (lf 131954482479162) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 7822320294045380313118) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 639585914816921608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672121417788) (lf 9445561719338782097446) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 882809985133166640) (lf 40134926082057)) (node (lf 129204227498123) (lf 8855220860888101011472) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147913) (lf 1144009971319914542) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 9445669789237164769288) (lf 16175145189) (lf 16175145189))) (node (node (lf 113810124955787) (lf 3309923) (lf 9445579743632896262200) (lf 113810124955787)) (node (lf 3288702993) (lf 7822176175558769311768) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 109959485063240) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 1153025966801928204) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893319) (lf 107212584730648) (lf 8707908145663846449220) (lf 10268893319)) (node (lf 3825655833) (lf 9372026936926361485336) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038938879508502) (lf 950367284923760682) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 8707691946493453205524) (lf 16443547861) (lf 16443547861))) (node (node (lf 352291) (lf 1144027568137027662) (lf 352291) (lf 352291)) (node (lf 4228325425) (lf 954849988864278558) (lf 4228325425) (lf 4228325425)) (node (lf 2089183) (lf 6272559592575707807752) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 9445804913718660546598) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187370117) (lf 3473723) (lf 1098992666072973360) (lf 110511187370117)) (node (lf 59927477723149) (lf 1080943082922786832) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 900819985864540214) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 1098959680723648524) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361898509) (lf 3506545) (lf 8781695115361749106744) (lf 44531361898509)) (node (lf 133053122240658) (lf 783709901938868248) (lf 133053122240658) (lf 133053122240658)) (node (lf 62127843418129) (lf 954876377143345230) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 6936741461720796839950) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094462601) (lf 107212987383838) (lf 9445831971600308535400) (lf 101715094462601)) (node (lf 67623924949035) (lf 7527046288075924013086) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 950362887816708152) (lf 1777753) (lf 1777753)) (node (lf 16577896681) (lf 9445669795834234535956) (lf 16577896681) (lf 16577896681))) (node (node (lf 88859811120685952419553314) (lf 6346364587667236257808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 900812289283145768) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (node (lf 17249067249) (lf 8707691958588081111082) (lf 17249067249) (lf 17249067249)))))))
set_option maxRecDepth 524288 in
private def p36825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475c705920f240e47441798853092212744068e5911ba17b433a86baa3af47e48eb521ba436210a8ebce511b9a3964258849d23ad1d0e90582431cae08d46fe862b2396382471281f30c0a187c31286231cb2394472e83fd0e8648dc5f88e0a908f20344234bf183e61894728861f1cb2385c6e684b1093a2fc435e5237a46e19ec470c8570bda204c470520b9c2e494c9058e0aa4a709ac928925303e617c41335253a4a609ac1218e091c4a385c0f380351b9a37ac13e830d1cb2397434386b50f161cf2929d25104d608d46fe91cb1c12389410e868d04ca0af415d8ddb1c96010419281fd10862114402880911c6201c92981f3004200e401a8dcd1ca237ac04c83fd02620022929c2431cae08d46fe862b043a385c302861f1cb21c3c324525184d6385c00681f32497373430f827d1cb1472e7048e251c2e0a2c925826b249e38c411a91cb1bf9493e18283071bd648fc72e524b9c12389470b924b1c16470c11a82391c62395c1818305060e39046f58e5d006a188c0f982871b9a396404d86070e1e19ec12c884f100a23b4350924d892212748da8e50a4970a2c70b92431c6208d46fe8299052e396c6ed868d2493028413452479c8249161f68e16a4870c0c18283071c8237ac72e9241850248fe01a923d8c4607ca2a0c5410a8615f423b9229880a013c2698639087d38267048deb006a04d4914923b83e648e62f98300a46f19ec12a52358d661a0c34285bea4671c3c3888e570f0e397a904d2091c2d48c670592311c2d48a69148e0b04d638246f581351c2e474c17d8e5d0642483471883111c820a1c6e68e59013619ec12c8851101221149169231a3860a3c19e8e4aa45b38c409a83010e9a180417d8035043a385c916922f867a0f7c725522d864234a46958dfd03fa00ec020801f1bb6027e051809f2457069c2df520da41a382a914ce091bd604d470b82811c82474c17d8e5d062238c419783db1c95489e421890510b9488e0b583509c133824705921f0502390418783151c62488c72e5225901a239c32452238e920dac17e521fa43e48862f885f306020064133521f83e600340079219860217f413352179b9a003470b827d23f23962704ce171c12482e1378dcc9c13482c1909217243239741898e310486395c1258235238637f410e8e17243e187c3128e091cb2394424e8dcca43f18ac0f9800f004200e417f8dcd1ca217f48e88491093a1aec72c52198c461d240f9800f05fd485e125821d1c2e09ac90b8e31046a090c6fe91c31cae18ac90c8e590cf6181c3878255243b213c90dc80511c6192290cce17050e390418a8e5d0f1648461f78e5ea417092c10e8e172422485c9058e30a42f09ac10e8e17061e0c4c7208e5d050e373472c809b0cf60964427880511c623b490a82391cae181c38786a10922127472891fd0882193a90ac3551c2e09243c3921387ea397a908d20f1c620c4c60c8e5ca41f092c906c21d1c2e482e11a82431bfa470c72b862b03fe2114404885124133734903c09b04de094a902c1ff0c4e18b48e786031cb612743408e58a4072114900c90710a147fe8fa8820a3fb100c01c8625084947ee20180390c4a109a8fcc68704cd47de30c81eca3eb241442744b78b220642258c4b70b5212c28f9c487096547c68d781b0a3df1a948f6c0b523d723c48f4c8cb104d479e2c691e58ba215228f1c25923bb477442751e1904a477e4808894a3bb20148e751db813609dc05a51d9807218940f751d7860a38c40f981ed1c2e090c11a899b1cad475609a91d38e920c0260cc6230e920c0400781f297e3028432181f30be2187c1328e59057a1c3c39c8c3a933730646fe864304462fc4315828b1336003c01081e71b9a1af48e88e0b057a396c3828c3b0e721a1c35d51d18136473c4028843109e07fc129832105e20bec71251cf904202d28e6c80d11ba17b260ccdfd1832472e8e182970532376c72d80a10d1a0992704c6050c3e396433d870f04aa292e350884f120a23b235ecdcd1bb6049c07e8a4a8d731ae42f886bc906f077c02082a3040103ce48c883681e303c400980f29c07472c7048e0309ee138455151cba396380c54684e5150d472e8e58ccf09ce33528e5c4ff09e633228e4c19d0601382628284f909da33a2701ca93153213ac5424dfb807e18ac1004df5a35e007c09a81aa9be737d46f98e03052a38226fad1c91bf60a3c6fa51c985420a3470951c7814247163438268914323f445051c39bfa385c1468e0aa38303448dc51bf85d60b5c58451bd802a002c8ddc153035546e60cd81c0a34717748d14467856e34e222bc46708ae15f269cc68d0ddd34de69b8d390af946de8db87190e2643f28dbd0450e1a411a23ec1a3003d11de23e856508ed46d620185430c4210a28d9c62503e546c634586890b7d46be0ce819f003d46b62ca8190a357233c328c90d116d193e32885e70c9d46a60d180a8a34f243446748b18916137240ac815116146962ee84330906142426b51a38866136a8d0c74d0601467e6fa8e0f044e3862379c68d04d11bc637985f70de146763bc83d483270db42cb81908313064c2b48188a33719ec34f519982c606840e451978586086a8cac35707420bc4195519382ae05040bc5191811211e28c7c2f107160c6a8c6c19b0385462e2f89189806a07ca8c3c13505fd) (ReplayFast.packedGroup 6 0x63290fc52b0ebe46c4301483d91ae20f290ec919110d485e0b08779069948563f792138f521ef2908c48d0b7d483e2c7879ea41b16342e88546a417173c20a8546a413018c421c843120a205a5f8c7790fc118fe31f8bf08677482419d8e5b8afa18fc72d5209842a266e3b7899aa40b17f48e45203808e085a41ac8d7106947b62c9857ca3c7174c257419382c2064a8eec5970eda1e828ebc67d0552027412b51cb81d6470e025857ca36b04d417d518b813a0a8c12b4e5d8b2619c43d04e5b80a6085a72cc1531caf17440d74e5187fa12742094e4b8e920bfa44bc8cb112d389630986b29c1716a40d74e09886e007a6fec3fd0a6a10426edc09901fa02b26e6c68d057a4922695c6f70d6534a62c6857c987718543394c198e4619ca5f8c0530431266e31f857c8f4b00dc8da479d8f3a159c3d248e79202239a479c441092247f2411c907104523764298847106d22562fe86ec9007200c00448678fb20f52269c62f0e52134a403c8070011214630f86b4909f1c14324481187fa184429a8412901316e4259480590ce240442947258c3207c233ac0290ce91af630f81f08ceb044c0564429880610a22a0c0530af9134e3ec86ec862b18bc33942f38cf6077c04d849d05e50c460268216861f208c483885e85eb188c0f642f39496095a0f3c8210159001e188800705e60bd4135830f03e2003c18a8e5d03ce474c14182871c4a382c1bb8e40862b0bcc18781f1006a37ac6e68021001e0bd413587431ca20c4418683151c4a390417d8281050e48c47058e590cea026c24e91dd04ad0c3e6e682f504d60bcc30f87251c16385c30c8e571cb21c3c33a86050e863944184c02b013612748f686a085eb0bcc70b81ed0c3e396440886bc85e70bcc17a8e31249e389460c8e5d0626225217ac2f305ea188c0f9800f006a474c6f58e2506120e7472042f58486395c1798311000e397417a8e25061e39042a083151c16134c6f542f58486395c30482351bfa18ac179821d0622001c17a82f1061a37ac01a81f30c3e189472c8e5107fa134c70591c30cf607fc2f68845120e236a269d18b006a099c9288bf0861f0e74179c21d0622001c70b826b05e6382c2698e25061e38c411a82431bfa470c72b862b0a8239041438dcd1cb2026c33d86070e1e487412b454186ea392c19782fd05f61d2409a8e5d062a37aa187c4d31c4a150472c8287061d15061aa84d31c4a0bcc705826b062219ec9228e411b9a026c2a08e5d062637ac09a82fb2462095c4288809108a48b22a0c4d31c4a385c3a482fd245e4852269c2f31c1609ac188800705e20ddc72082871b9a396404d867b11ba38c41838e5d060a37ac188826b05e6001c1788e0b06ee39046e6809b050e396433d88dd1c620de472581e303ca385c6948d2b249a485411c8e570c0e1c3c35088ed100a213c12b828b05220a4c6ed8e5b009a18ec8cb8345068e15043b08e171a5234ac2fe88f30e7e1f6437a878909a615f2479c5fd0dda1f6490948dd9c16087411a82431bfa470c72b862b03fe480c12b4813902623ca406c90510850c460ee81df03c237f47058e25101a08d471888dd05020c3e720830f062237ac8ea8e5c91bb078471281df243e382a44acdeb006a04d491d480d83be382c4068725104f187c14181ec901b077c705826b242e07aa392c1e70d7a1c9472e40079c2e001c406826b249607b2408c27d1b99203600387431ca2385c406861f03da07c41438283001e004401080351c8237347058deb01360c5418783091cba38c4712874905fe0c849188331241237f44278851100a2024422920504461e3c72b480d800e1d0c7288e5903ce397433a86bd0e4a382c40681f10042373404d849d23c5203600381e71cba1af43928e0b0cea396430687431ca2385c30c8e570e1e373404d849d149609623a1c0390c4a07c2352c60d07fa00ac24e84130eb21a9235ec1e71cba396470b91d903da07ac72885ef0c32002c01a8e571b9a12c46f5870f093a30ec35e830d0626266c39c8e251c620cc48cb467583ce397472c8e170cea19dc33d8e5b1c161c948ec81eb1ca200341328dcd09620af424e86bc8e4b0a04720830b062a38946f58303806a04d491c81f083cf396431181ed03e2003c0108039006a373472884b11bd6079c181867b1c160a04720830923a638920f3c1e71cb10c0e72c860f093a0ff435088ef11e220344088895104e104c0a080b50136382c1408e41061e0c247188e250e920bfc3c7878b06da1cfc59f4007843a382471291cb000e38c41818305060e490c9278e411bd63974705826b03c60a1c9048dcd1cb2213c428867b100a20244768845249a079c35083570bce181c0ff8e57047237f20f3d2331c2d001e0f3800705e70a049234007a416090c72b82351bfa18ac8e58e091c4a0874705920d24120bcc4288809108a080400387251cb2181c91b4725846a37f41218e570c5608748e581e71c1648244288809108a080400380050002214c40688dd109e20144108e091c4a483417981e303ca482c70b82871c823734184830b1bd639743928e51236a124405a47259042182c2f686750cfa396c392874323a3044c058474389221aca392c7252421079e90582431cae08d46fe862b23963824712821d1c2e1d0c006800f004200e40f380351b9a39446f583fd0c16)) (q (ReplayFast.packedGroup 6 0x102c227853891ff066c0d54815902a23fa97fc163003d4bf63d487c8a5f7243c3de52f98c42109297bc48309a94bd621684c4a5e71b1426252f189021302977c19b257717440d5528582c604ea917c7590a75203e32885388bdb203c2f652238c2e109290fc20506a1481e1059222a36700e48d95193890212fa8c7d273231700dc21243c18d860f043e6400980122092728c7710f4137ee2198472923300bc0198546921b05ac483c0490af9107620e9272920b15dc239490382ca007a480c4a1097e22a445248fd8eba487a47bc595257523d63ff922e85e709dc17948eb86ae463a46fc5852325236e2ee928491af07748c548cb8c1e3942447c2291bf517960ef920683fb07740fe42f783c20bda100c1dd040107fe0ee81fe84af077c12b425383be094a12cc1df04b109560ef8254881f0ff4207441187fa1042209c3fd082513062eb84c08a7714a429d45378a5214da29ec5290a7917562ea85e48f9317643e441b98bb606e23e5c5d90f951f1e2ec87c68f9f17643e744c78bae131a262c5d7098912fe2eb84be8987175c2614883911e220a438c88f10e1168e46b85a29017235c40548a391ae228a004c9010011206e480881a918b241c4624807920e201a449c9071125229e47e88a6909b23f4426455f9206157a436c90310d9230648688c090d7243443548c39232230a43cc91910f1221644288f6919322144754899910a2262417c8cb105d2076465881c9007241440148c7920a23d2415c905105517b646f85ec918b236c2f645a39192168a461c8c50b45230646385a28abf23042af480b9186157a004c80b0011080e0ee8202a48f175492345458b1a173c2a252ed83364bae0ae81c28f9b17643e652af8b2e4aba95ac595256948b61b6922ca41b14ac9064811805a20428ebc1df23ad47062f091c0a37317848dc44678c76119a458c5dd116110862018420884f100c213413b8a6204ea2a6c52b0a99151e29585468a9714ac2a5448f880e123a211c40308451096201842489af177426b443f880a10fa26cc5dd09b113562ee84d489b7177426d44dd8bba13723f3c5df0fcd1f7e2ef87de8fc7177c3f141c78bc2071a0e0c5e10381070e2f081c28fc3177c3f047e58bbe1f923a7c7730e9d46662f09198a5d3007c921815b03154b9e042812ca5cb00cc25752e38b2619ac3d052e1827a06aa96fc51702594b760cd8169078e07262f081c8a31b17848c652db886a15f296bc5d325ad4b662e892d783360e740d752d58ba606aa969c4330a2211ea968c02f01224b3e00a8152a59b19ac3cd41c58bc20712965c5df02d20f2c8c652c98ba205440d552c78af60632962c5dd086615f2961c7e90f8a1ea440087bd0cd61d443d0525b8bc2496a960c45f0af94afe45e8912913b1864339444f913a113a95ec0cb01a2007a95dc51b010a062c2bc847aa57348741fd489f9206227a95bc76b0f354ad60ae808503154ace2708c38922f24642ec89170f914ac63d685d907721d9c3e452af8ee20db43d1527b8bc210cc288927a97e317841e58bf0913722a444d45398a5214e2956c42d08a54aae3d186330af94aa63b6879e901f0024465880ea54f15e40c548bd91ae22f2454c91911514a9631786eaa5471e6c3a7922e8a8b14ac2a2520b8a56482a47dc8fd11f54a862b4857b0f3d467e3b786530f353e967d28231233d216e447885aa53f242c444434b872e40f21a4c3490af60d2a94ec14d02c216440c6529b899e03c294cc08523594a5e8d781aaa52b01dc035801ea52717840cd81c12382032c090924303154a460cb928ea3cf14ac8f3528f86560e1443a887b921a21ea946c529081614da439c91910e549362e8924ca5171b8c944c7730eee180a8f2c52b23c92236447888ca50f247c457c8fd115d2fce2bb8478932326445f952478b0e14042f24b638c6a19ca569c02f00d646bc0d74a2f81ba007a4c8d247132207440eb81d916c62b4c51785e10b2e05748e0818d2372032c92152858a26136a41fc88f107d21de4818876a4e31dbc3b58602a48f49c49235283922e0bac48c9282a43b487448b5283910e0fea940c5e102ba46e48c6927f81ae0f42938cbf324e2075c5695271a4e2066c2f0815d06da46340e083d101ae0764517527d8f661ec4301474f8a5e1ec43a7527b81b2135a2a4c52b0b9e152293cc52b0a91151620a8544a4ef174c2868483095d49d630986b4a4e714ac2a248d591ae2352938d2710bbe26445f981d103ae2d8c56991c1033605740e080cb24860e740d45271945e07645f9526f8bbe0f3436e87e4812b10dc2be40938126002c04a522f8cbe48ba60cc62f0c263062936c2f1215d49ae37186e70c0549863d59260a4d30bc485352678d9e1b5430152658b2e0632931c35b065549861c887bca4bf01dc8d7522d8b2e48b292ec19b035d47060b391c0a4b7068c06581c0a4b3235446b888aa42b0e5c90a52578b2619ac3d152558d0e0992929c8cd24a3246448b524f8bb21d9c1d687c8a49b05340d6524b8b361ef2923cb6303a22fca922c767075a48da921c14b028a007a91dc43308f5242e486890a917322e43de8903121d22de178831a913b22dc486889ca473240c45c52378bb21ea43f792150f9248ce485890d123548c60ae818ca34f469c485522f8eda177c32986030f661b3c3ef522d82c2) (q (ReplayFast.packedGroup 6 0x2dd61d38b74a93300fca4154978c76085a191c32303fd52563fe87f30ff23482a49c5df0bc20ec41d783a31771524601f8202a91f1134325548d808603d2a45c67d04ad522638286290c95521e02082ad290551a60029468a90b05dc03054838c5a0802a40c6f728b12d963558602817b17742f08b65017a2fd2a3fc63b062151f602680f4a2a7165c3d150258b2e2b9a194c32920d23fb4153909086530ca48a9829320290ca6147829d20490c9e194855d064d51ee2c98597012105ee0bd816c9cc7386473186ff1cc151e605082b504c951de015840f23c202baa3ac09b28e14e7e340863b0e4e133c9cf547388ca47f2a38c67d05260bb49008256a8db0104a36546f857a0992187c2ed061e02c2a36c62b28d70a5c1769469a44e08022f3c5e70bd61a82a33c899103d519604d828d04ad518e36487caa8c310b427484c0a8bf1b1427784c2a8bb15ec3ef87e10c760b041a2821a99ab335466784e919d1332627d8cc8a8b713942758ccc999313bc2808cc899ab138c27a8cd4a8b31a043595457808a05eca1f545581be46a2a29c46b0c2e00cc21354518c26186c3cd544f8b0e13a42ea544d8b0e512e2e385d4a7531eb49d444bf89de1b042a787c70aa215642ea934d097d153e48f8921115e235425f854f0ba951262c88077029e062aa23c14d2575199e33387a0a88b00cc30b846b084943de87b90430e1e43d235bc6870c3e0a0c35b5443829a151aa20c6db0a3e1cfaa1fc02f0121404e13e9012a87b09bc758543b917e21c418f54398d1a098aa1bc61f03d9465e31d9196a86b50d427e8507167d50d650884fb141150ce3f187e50eee49f2a18c5c50ba950be2e284fb0ba950b62e284f50ba950ae07280df003d50a639f84cf0e6d509e01a80390a8d50962f886eea84701e409654218ba249caa0fc6db0a261cf2a0ec6c320cd506e2ce84bea8330bf43a6874b0fc128be9fb92ef231a066c0e2815102ce28ba104c2090c81505e28d91fca82b10cc267847aa82714949058522a823122c00f520b8b1a482a0d9c5d102a206ca95ed3f72579503e8d78e56a57b4af423ed3f7038e07140b3847ca81b4a243f2540b819a034c00f5409833e0674a03c07900da007a0d4c1a90b5a06caa02c7ab0f79500e93e928b8fc24a2c3f154018be60bf2095c08702554ffe0cd93fd8ba606b29fdc7ad122d12b62dc84aca7f315a42bc8478a7ef06840b181c2a7eb1d9c19553f38a3604b2942c1a125094fc60cd81aca7df2c641788b26a7db192c03193eb903a23a29f4c1a10b7d4f9e2678522a7cb120426153e38b721f8a97fc16725fd340e06b81c498e7340c3628c72a7c31b7439b53df8f561a5c3df53dd833a123c2df483b907606e29e5c19d0359168e2d18912863714ec9e5831aa7b71a743df53d9a79622da0b6c13302d94b3e00592cea7af003400c8152a7ab00dc21452538f9a494c2ea46338b9214ea22dc46d08b615f2318c6330c6215f29e9c5c30a754f462c085850b062cc29e7c2f114dd245e48b85d487b317842ef83d88a73102c29c52bfa57e484a129c09d0522094a9e6c5d3035d4f2e45e886e916f0e4445b5201a402217a906c08906d205848d6441b8836054490653c990261a829e3c6dd0fc9245e48b88cca78b164c3358472a787146409353c1801a0232982c58326094efe050801ea77b133c29253bb8d0e214241dc83b09894ee620385bea76f102425753b58db613529d9c75924c14ec6205911ca75f18bc93e53ad8af607229d5c62f0c2a180a9d4c3bd26494e9e93e87de8cd319743348602a74b1a0430153a3840a09229d0c00d0ba647c29cfc2c30ddd4e768f0840ea73719c43d15399a0ee14d47a853978cda1e729cac6e50dc2180a9c9c61d08494e460d180df03814e3e3c58188a71b10fc2be538b8f56230a9c4c7670abe2472441c385110624529c3c48709694e1621984d4a70705840c8538182be062a9bfc2bd1a714d5e038815f26ad4df60428188a6f7120446153798a3212ca9bbc5670af6062a9bac5bb09654dce3108426a6e310b48c9536f8b2e19b41b787a2a603170c2c084f508164c029b6c0d5003d4dae213861d09654da606e80e3003d465e0269196a6bb13d420585d5119e19449ae53678ffe1db43d1536586de4d8e0418188a6c3057492d91c124854d7e3b687dea6bb1d6429b535b8ece4bf29acc6670c054d5e2cb836f031d4d563128428a6a705748dc53518b4e06b29a7c57b03214d3645788d2a69705740c853498ed60bf29a3c15f25d14d162198522a5270574949534389be04b2973c51725cd4d062bb84dca67f0f2c0e1533d81ca46e299dc57b03854ce60b491b8a66f00dc0d5522f8b960504917533582d21de41e5834ca66716e425a5331841a1dec320532f8ee21e8a996c58d0ebe1064939532b81720722994c6710cce1092993c043011920ee457883a812b012c04a53258d861f2a991c479264315dc3d1531f890a180a98ec3c7243d4c6e2ce87c6a633180c24486d109a94c5e017808ca62b10cc26b53138b2615e42bd84730f4218842145311890e12ba987c42d0981231632488c511c94c360198422a617186c35a490382d6240a984c087025946ae8d58536a52f174c94b5307810e164c33892d2a60b102c29c84a1114e22ea981c4c5250e1f2a980c5390ca2233c2ea444f8b92) (ReplayFast.packedGroup 6 0x148c23955df840a2b82aeec6f32b66067c2df55db810e11eaaecc3a50766330aaebc1cb162957560e58b22aba704b42678122aba316f40d855cf875e0e9462d55cd83962d5aae5c1cb16b5220e4419260ab934fe40c555ab8bde56aaae3c6010bfe101ca8255c5833e16dc0b09553121a490aa80c5fb080a17fc2039500ab870d441a4877506014fce04293f2a6ab00e49aa55c1884600dc0d455bf806a07c2adec0352b1956ee2f885f30f6956e609a8300ab6f10ec2be55b584260854028899aa203119448c842485c7441c825870f220102ae34d82e301563aaaad9c0a704d1566621b8d28a20b4414acc55b18ace15a41a75519aa322442911c463244556be30e86850d6556b6a1f8122ab5717dc35955a9806a054aad3c7ab117156962b385690699568e3a387b4ab4310dc03a8478ab3f010c045510582e605dc6f650fda08e43f4382910486830d0419f857c85b7283c16d8b06ab3b1eac3d48cc2ab3717cc2fe86b2ab333d7c0b88e34a717176c9c555978902138c364854f0f99565602180cd2aad564e3438262ab23138ca18558f81e606e2ac6c61f03e54db6067936cab17036c094558990da0c7aac3c5ef03e1561631181f0ab07560c1df83c518b5560e66183bb18f156062e8854da3ce1532abfc43b09b955f62e885beaaf71b7c06d84d8aaf317742198d28aaef039c00f557589ea13f4503556f8f5655baab9c6a90c055106a208736aae313d427e8a66aadf0e4c9ed52b5a6c24ad2ab6c0d923714d1623c934508ed4f5630e93d4a9cf10cca73556b808e023a8d5c4f5081646ac2ea556989b2137421985268a9b47f42a6556789ea2a32ab2c7512a431644a90424d849a0e1aab1c9190315558616c82e115cd557e1d583a51909527ea4f8ba9177155761fd929f0b31556e3629559102a1c72aacc6c527c9555e0a48151003d198e24e906c8caf195c331927caaab067c0d75553880a14b42be53dd803214c49ee5551a886164497c9520a68f15a49a3554f88761472aa6d0f322121274762554b8ac215bc0c55549a87618caaa3cead0a6a39d209dc15b02754b1e2b392c6aa8b16ac2de81aaaa87067c24580a8aa830c041a7501384de404aa9fcf73093a39eaa9ec1290e5a0b32953c565254d0f861f0953b87d20fcc82e43e1a09a0fb486f43dd87ba0fa41f083f3209d0f761ee903f07da43421eec3e307ba40f25d4c3a5175154e623d84750c2e10a2a9bc1d12a6b07645155533839e2ac2a98d531039e07645ef5531944a54be0e88aa6aa5b13fc27d84e5154154ae48d887b070901a629485c91181019e033800100d154a63e6928727c94e2e0cb938aa893510ca90944925f1549e0b080832a4b0da40c8521f87921de40b08369243d548e0af8073031554860a691e4aa3f036c98ac511262954760b483c7231904ae28d812a8a73172429c4ba987420e9c5d4551baa36073c0e88a0eaa372b2c0ec89faa8db034c0368122a36f088ca3644bf8fe212fa87bd1b721ed4f7e2e693de889f160c227546584de519266accc919a9516e277945a87831d9c1e055178ba64de246fc35b11bd53862ef9516a8bb170ca7047c38c421f0a1c1c7a907055156028945c82f701140bd541b89165152988c5d326214cfe0b4933ea45f161491748cb8056232aa08c6c128361f2a26dc4db09b210eca08551991f61c823bbc7770ee649f493387e29a5314ac694490189022402a8bc52d080a165c3b6857caa2b0e3c9ef49a587460e844d25513a1b23aec24e90d29a07066c68155118252048c043851caa1f16242c289e4aa1b020c339550b8806101c2e98519095d22e63ac88b90a7550862c79420a8871744a2155099216484aa83c51729f954163da85bea2e3100c20384b4a2df45bc83c86ff22e1540e28b84aeaa031bb426e54ff8a3653f2a78d3f9235927463bc94f0938f274427184f5138d27464e884e91389510e2c89442a9fb100c20280850b2a11d2a7dc51327694ec627093b09d233a7c76082711d214ed6203840527694f162018405278953b63fe94eca9f3163ca7bc5d10a8d53d62c78546a9e7165c29684050ee253c60b0857ca9df05a41a854ed8c061fe44f954eb83962622a74c7710fc9539e067848b09ad53963ff935ea9c7516435986830fbd53862c085d4a6b3143c6fd47c38a86109a1c1c7ef249d0e061c185a107011eee32d93588b331eec2cc87c2a8df0284346946ea9bf1b643698602a9bb0f54102834ea9b7002c00680f4a9b31a4c301546b808251aa447c1dd111d535e023808aa9ab15d42b1818a9573075c55c54d383ae2aeaa68c1cb1709533e0e581d115e9533619994cb8c6a0852627cc490fea313aa64c9932529531e2ef94c58cda2002a61c619048a00c40f754c1918e238aa3ac26f28e952fe24e8c2aa97b348c3fa8d1ca97718ec10c54b9808e010c16554b7945a0e9454142f38c1e0bcaa5ac047043152ce33d8256a96307445ca4c6d8d8231b2685c6c91a1552be31d8214a95301341095493a92652a2a56c6770d4152a62ef85e1295252ae62f83b3171952a62ef85e1074a0e9c5cb54a78ff61fbc63c54a5805e023a05ec635042d02ee05d80bc97eb1b0c3608bf496d703e401e8060817717742f080bf01762daaa51c4410a3952862ef85e107a9527e1d983ad074e2e62a4ec5df0bc20f4aa4dd1e90159)))) (q (q (ReplayFast.packedGroup 6 0x5a5692888a90d82130c0db9694aab71a5c16c955aa5c31944970572783420702b92c0e925b951262c8952327025122b91c32f05f55c8651081d1152d5c7e0e981d7149d4d169a28526a79f4f3c53e571d9c8e112c892571b886a11e2b8cc5930a4d5c5e17282e714bd5c5600a801901dd5c4e382870f23015c3e006970eae230bec8da813703155c3e05096a4ae1b0e44b50570b8e8607c430c8478abc7578c16982dd1835519e305844b00ce519c20757098d7a0a240f5570792262354a2e5633ac6607c2b82d06b1faa088c110914b1c9e5c0e0188724ae03028413056ffadfe42243819080adff1c243829172aac716440a79562adfb1d2417e52e1a5c214e2b7dc19702b20edc0dc561b8ba6120c285961aadf300f401180f900c55bde305888f081e224c42256f5806a1af40f882890be25bce05082b904d10c8e10f8322ad0706240c8814b0ade15d40af9682a77317840cd93b8ade30bc41ac8faaad2f5a5c6bd56ef829606a2261c8a924a2130ab76c5970f3d5baea7a8760add3010414b8200adcf011c11b8090adcb066c0e256e393364e32196c76706595b863478262adbf537c39b56dd8e8e56ec3b04dfb8a1237eab6dc7670fea245ab6cc52b0a5e1d8298dc7790fcd130e26284c30ab24c6ab6bc57903814a1e3e69287098d5b3619996cca433003c006828124315b5624e91ceada7008c303849d2da3112c20756cf85065632b66c2bf046a084ab65c04b009e15f40c2858f259d5b2617d82fd002a17e410d56c78eda1ffc9b756c58b965b0e3ac96c19172154491b46918d220992b5fd20d13215ab6332865924f9346e3fa87fb1a3559de3fd96acaabf012c0b6441d8ebe163c20e555989ca5562a4fd55f293d54563fc9514a7a716049e955af8b0259da253c4a72b5d14e62c18538ab671a44ad951cf8056473aa64c0832991503e0d9940eaa2b1734a8a5341a6821f92b5ec73d09521cdab5dc4850d255ae63a4876097ff01645ff53218aca4c82b5bc4df09655ad632f87a0ad67514c01984270c421e82b58c7350e5e12c2b57c659086a11ca68bc7fd1a2d1fc63f88b60abb7164c335879b0f3a576c1b856ad8fea338ab55c6dd29c95aa63118760ad4f0dac3d056a58d7a0a22b51c76f0f450e6e3ac839aad43171c2c088b8aa135424467569f803a00440a9569d826a56a2b4dc61923115a6630d87609e1b1ea43df4e719ce2043c78656978a6214bc17f4b638c3208e45b156958f9a1564a0852a98ffe1db4954879b0cda0dc29d1c66d27455a4e3f88b5f0fee2d823f8c7f10fda2d72b48d1b10dd95a3e241957ea587495c2c992c28a93163c2a443c5878a518ab45d0f30896440aa73c51129cd1986330968aad1b15a41a9568b8caa180ab44c5192c395a1e24380a8a77314b49dc568584e63fbab41d1af0b7d5a0631c86eeacff12d425884830a4959f60b0836929b959ee2e39212acf3120c26c56778b8614dab3ac41f0a8d55de07095768e3b1afc38e5673a69a513ab38d40b024559be0669242acdb16ec0d5566b887215f2b34c03708e9565e2e29596accf05340c456658e9e499a9a7c567269d598e8cb8248a5bf021c96f47778eee1f82ab0c40b169d1f0e01b87c280ab082c02a4af7aac22c241688af6ac630eacb18522785da489c0fe4885910a212ab30c16107a5597e2a392f924f1597601a81eaacb7048c096851101e95966091812d0172137c260555f8766557ab2bc2212931595601a9584aca70ccc3f0565183962cc2b27c0db0dbe236ab26c42d09c21142b25c04d0431592630e861b24e52056275842d01821b1440a43bb89d610b406083baac8f1f843ef86dd079d576e2bb85670cde576ab22c4e919c9590e041812ca76f235445e85d50a6e137c9db56418b9622e2972c5d30b764b948d7563f8b7606ba41dc8d5289d0eee1dd86c5107558a63a184b49fc71a54748827704fa3f8a979c42d25e50e6e1cd9628abdf172caf745578aae06e28e1c04f238558f6094812d019a010c00f563b8b2a145c23d4cbb8a3204b265accad197632d29b5d36b095d58e6b1c82d705b22ad2b1cca6105d631eab1bc519096158d68f586a0a9bb53741a656338bea007ab18c3af18a158ae28c962aac5f1464094562d89061434259562ba5aa502409656298d3216629b8c4e126e146fe8df8a0105b22842b13c415288558960e58b3cac474b3c98b5621871633029c0d4470b220534a21819f033a107c00f92952701563eac78908ac3f0b641fd561d873a586e35784b2902b1c7c40a84c4ac3317343df859d0941585e28d873eac2b48a42be52f189c64bc2b09d4432aa205340198188ac23584436d86dd18d5584668286e918e9583e7578e1f01f23c3ab06c2e5181d582e48c818eac13187421055238b2a053420d95232c07510c2019602ac0f4a7c1fd553988661444a9c56059c1211e2b01d1af288d4f6e2e6839927b558062e692609083019c40d8840abff02b410095fd908e2092afdc691091d38262028e08abf31afc8c955f79046206265dc40b197557d63bc83c90fcd57ce3bc83c9278d57c63bc87deabdf050445c55ed85ce2b82034c48100d155be2e6956eabd70b9c5fe55e9911e00fc90455e7abce0b641708c1aabcf31d41688c46abcb579463a82e717ed579616982d9181d57462d595d0abc72fdc1688990abc3) (ReplayFast.packedGroup 6 0x49a2954c76702b20eac1c587ad25230bc49484ff39fe631369548c490ffa3132954c7f92e793fce3f48c4f2c120daca0c839d06de5d1c36e97af25525edc3fd839715ea307c7f98c4507521d6488c57b7984230a41d4838b24d14aa662796090fd25d1c36e97af0eda1f843d8836f06d6163c954875f2f6e1fec4d09266af6f0dbc57a8ff318915ed63649340ac130dbcbd896092f67075c624560986aa58241b5836f189e5ec43f487f90ff6311c60f8ff32552163c62281410eb248bc45f8871116e309a7f9c751072e0dac60f899f06aa0e7461382f11fe631140a093d9245d3fce1b5828b0ebe1d7493382fd26be42b4b708ff3052640b2627cc4f0ff61fbc62557b195f21fec57a52b382824d02615cc2b09d24aca615cc3109c630aab04d7af06de582457c97b1189d58263fd87ef18962bd41e694d0a7631104b0493b0af630f340e58b86af5f30743fd8c1aaf5b184c39186b4af5700f4225806327d6193abd4c82f10912fee5fd87fb17ed01960ba802500c95e9e2c89272af4b0054180464d919219326fec02d1bf9080e01f862b0452080abd1c62b24355e86adc91c903554e4e0199392af3f15dc3cd579d89320444542579b89322a12046c44101195e664738852af2f020cbc65795a6c206a2991c59326455e4e2c9877106d64e6a98bd31703554d069a08538a5bb035c96e5791a5fe15f261dc7710b2e4abc61d879eaf1b165cbc644ed885a13b426253038d924c0abc7c15d29c15d56baa945c947b167451e578d86de0642951c76d25455e2e2cb97898eda1ffc363879a846707dc119485b90b622cabc2c19b25a9565e32895aea7c7015c2cb818aa6bb1dc41a75341916a22a49b84ca38f361e7c3dd8370993b4f8c9a04a7194e2221a64dc6310ce53256205964c991b1d743af926a974b1fd41d89596962f102c83649b19362328a538d25128c522e62e585831171123e345848e93633274bc289b10b8e07440eb81d9174a2c5c538819b256a5deca238c8d192a326c2c3935caf0f1eac29485a327655e163fd8c9caf07164c3d157818bde18bc3b0879aaeff164c96249478b8a138c4a3577da68e0642bbdc5d303364d840d55779a702548caa857778b2611eabbac5d32c7e12d2bb9c57d08be0642b68c60b2da15cb608680ac91af18b433e82a52e5920de40691f5106e17ac46b521ba4360802734ce6922fa112c8b55771879a03a43f385b90b7a13742bc81c8a98b483ca6287a0aedf1dc41b68597255e1e7c30a96b8a67b057c99e576d8cf6026c05a91ff04ad58661db9758914f17342c1840b0a6e22ec91c81a9114e243c1c49618aed705740e05769827a5902bb3cbb505e22e92bb2c7592eb15d8e0a581aaaec30f34976575f8d2e5572a95c0a301dd2e2ea95906717320e8c5c5506787420ea45c65065a0c6419c37c9064aebb478405a575b820203ec6e25681889651da4e8c5df13a158c60af8906aa570e94b184f299e623d0c79e83251e514e1624e947698a337540868e6c864b0de4150832518a14c962be91b12d014a1e0b0815d079d47b6b7094390fbd469e339877123d92ab6317868129d91b46368938495570e5c1b18141287648ba554c06b010a05fc9c64aa78b2e0dbc9cd4a9f8e561b1a19dd5b506720cea366c2990d991f1e4549251232615643e34a9582c20d32544c5ef0c6a29ee3b087a094db469ca184a5b869a28968ea922c87270bc4a9592b0849b1eac1c9824c941b1ea4992494592362474491887b10ee22341c08945064d251e36484810a9e518a0cccaab14f606645539287155a171c3fd81d1144a05a48dc81d7141a0e3c5368a5b07622a5455487a9128e1dc41b6922d0326052c0a28043003e037c54f94631236248448588d52586513c5444a6daa622aaca8e8a6caa5f2fc42de933ea50f54bc5128aab03364cfc536c19914f528f62ac84c6928b0a341fd4943847e023a363c8f50f6253920cccaa703ae28345368aa706ae0bc42e387fb07420e3c3d58943128a5d6c51e828b155a1d9c9ad92452a62246c48e89230eaa1d5c0ae887b121621dc44691b9070a0e043df919507f602e4074859f033209c433d855b153e095c94386c711c15d6e51e83d125da54c2441c7ab11055d663d582f10722220a51ecaa72a62066c976933f073e0f3453d8a6d14b62aac1ab82f107161db43fd975915525b1c51e974f85a607dcba783faaeb3171c3fd835705e20e2c16c83fb110e22244458873121623541939261248e07dc3a88a89147a5d5e1b78e5cae9f221c4398326952b2aacba78a6d075a2a52baac4c311992a565538a6d0fea4d6c48d890b0f8a54c40eb8a9514195d4e1cb975186ae0fea54ac15d23724bb40cd894714f60f44a8a80dd01c62a5492192d4ae9f1f1437b880115562a9c3fa87712a62075ca8e8a0d14b629ec1b696ed27520e3c3a8891b121659eaba6c169231946b60af807323594eb69d687e6ae972464b2f574982d2070a46ec8dd11ad5d1e3b687e4ae8b1f6416286f0ae870ad431a8310a9b314b429785b30b6a5362ba0c617084d5cfe2b4833904315cf63fd8c46ae77026c12cc67b04b118fe35784b0843318fc10c80510af95ce6009800d011d5cde14194c2ae6b06040d457338dfe52b2b98c6fd29595cbe42588572e5b08040028256ae5716f40e457298fde3c32ad3c5cb2b4d)) (q (ReplayFast.packedGroup 6 0x26ce4d288b7128217fc30089b30f56171c3da89b512ea0e9c0cd93b90ba2174c4b489650b02138c24089472b225b6c48b895b119a25742ac83c711524caa4dac5c70f5617842cb815d2aa6271c46688cf24a2242c4da92b12fb24ecc4f549c78b8e513c4e785970bc20574aa987630b8e0e3ca2e81d909be271c1d38759246d273e0ae85e129e6100c97691b928860f4406b89cd83b206624e3c95529fa273a4d9c9a50bc222dc2ff860113f225cc3da94f313664ac449088d5138e17049dc49c79282513c4e689c709be13c4277901129fa2ad24e3c40328ba510c4f449a58ff622dc4d2978f12e526963fa85e1116e25d4a79815d25da46e41e880d703b2255245bc1d70c0217d445b85ff0bf625044e394ed0fd2100c4f68f9513e627943f787ab071e163ca1085d113ea5f5c3a885470eda49bc4d289af027a0d8c17888eb1352055c434887310f222a41958327070a0e042ac82a30b3e0a942634f959f2a27ca84cc0ef23713e5630085f5116e17fc2fd8941138e53b44f6819b0fd2100c00d80170fde27d43b6926f04d24b2c4d4821b03a6252ca8589d51f2a4e244e44f95890210b4270840b25661afca7285ab25c222ac26082a9055a3e52808c94109d2137c9e289cc938f22dc4e387fb29d5271e0e5898c916f277445b9011128222dc30085ff138e1ed49dc85d12a1e174c2e0838f0f560e9c0eb89e513aa14a43e389ed213226bc0b497d70b26272421684e123c646e405c9302a133175c84c842d03a627244a593898a364f12995c4c102d24caa925c36b2745478e0eb89a92a3a26ba84cc15727124ac2808c1d713e9277e1b59010936b1d8c3b889b5074e1f2245bc1cb116e075c4c449dd83ae53aa4ecc76d13b122de45b89c713b71eac4b349d98ffe49ba45bc8b703ae27924c2c2f10742426245bc5df0eda163cbea8985027a100c203852d033650842e885bf0ea21e9c45b89c783ae27ca45bc8b703ae26ba45bc38f06be0e8445b82f110d221b443c890f24960e124c2c40329ed259e2c283972bdd25064a0898512cd26b62c787712aa526160eb89da9283276c4a089df29c205744c2494193ba165c4a089ad0ee25f544c249418f52100ca2189d90b86160420383ad2db6076426f894123c6271a4c2c1d113095c0e1229702afb3100ca2157d78ee25f562f081692aa55f4e09e922c938f137ca7e89c6afa301ec09657cf8d0e51e2be6cc790746330abe5d4270e495f262fa85ff0d6555ce35695729bfb18242258dfcaf8f188cb5c57c584825612be1c67b28c91f8e3f182a1051e3e6ab83c5c72e0e4ecabe0d5850f355936b0481aa913710b420584812c9a226c26057b38eb24f4abd8c75906355ebe0ae956ca80350040f8579583364f32b94c15d2f2d498e1dc9262adc719b439f52638ece498a624c91f115e4dc257cc7710cda0dac3d149a19892268457c5263a562247443b8a5182ae0bc493149a1989226840ec8a50970f053497749a198920e744d081d12f2a2e1ab68c58f23c95346044978c8f8f139434b87a92e521b043e38908a95f2424a8a531d82ba070c93f81c08987130c4434d03879a340a808c1690ee24c72790c3cb29d13c0e781829105364042781cf21051e3c0a9f4c5412dc50fde1fb903ca7b314c49f44a5b8ee25bb40b08a5aa51f056494748a38b96228a9d7d1d5069d3fce0af8190989f163c9974c4d827a06a2119c233189d310e2059040986721cc8ca4c1d81325cb21acc5f90ef60c041a6423386b21fa47f9876d0466313492b8c3313424ebc54f86c70cda1b6c36e899118863074169836109d2410a9d7c3591fe61fa43b6823322a62be2812c61510b13fce1ac8c489f6b1dcc17e4c95804e5b423f1d03f051a3ed21acc7fb04661fa43f1879d06b219b46264c298eb20504917835b27b130862c787a295571db42c996ad0f451f8e555835993220d6457a83650fc6306c11982d3072e0e7481e4aab86b22bd41198c4d0cda4d9c2c78c450ea22aaa451c5830a750d66626876d04661fa4b7691530c2a165c3f187fb1836267c2ef96c70fca495c47a89912db21b6c3a48c2706b2307c0b0834f13a2014cb714359864207dc1ac82f1295e3eaa42cc76d2e8e4ebc3f047e38ff61f8c11987e9133e313436e87e58eda1b1c8a947e38ff631343f194cf17091f8e3f486dd079a49bc3f287e284671fa47f98c4f0eda08cc62686dd24de21643fd8b85299e267c17a978a90b31db49378c29189121367ce8f0905463f92119c23306da5ec4bd9823306da5ec43f48c4f0ff654bca6842b18b7a070a119cc210b2e5ec47f98991184240943f48c4f05a6163c2c9857f0ad20d54bd987fb183e30c462283a902ae017c0e5971f170a066c8dc80d9017231041198859106a228c0bc813d25aa325461c423380be055c0fb82b10d7e4d7c1198179106704f4aa242339066213411950259836075c8124c21989e3fcc3f494af18425ebaa57c5df295e56d4bdfc5b526bd30a60e88b8698433fcc4c882d32f7e1fec6108c2903ee0e741c58f9c95f3075c57c57bf93220b4c60f81f71892309c1c7839d1f393eb60fb8facaf7b16f4bddc5ab035d5ee619994aeaf6f0f241b8573d805e054ab04c0370845488e911879aa6771f0c258528f85e2065c1c8928e8fcb16f499d463d842a52bc31e87e49f5b0ed47d652698742) (q (ReplayFast.packedGroup 6 0x30162d9852b0a62169c9aa91fb007212cc0a985150a2e350c5088141033122466b08d250ad615848d98d5f08f2112c60295752b7a35944488d42980b357c6978d590b66169c6b184b504fa52fa448cd252ee235748d98d5f08963564117852b0a6a37f46028c2f112208d44068d4f05a2223abb8c3552ee2350ca4383051ab55eb64069656af3b15bc2b08190af0f090c39257718a5614c42b78561006a06440a957658c461e82b9fc62b2dd14d462db9350ae5711040495713800a02b2b7bc6130e6219cab2bc2992cad5b9e38c844d0c9d4e9631793a4ad2b14ac298967b83025cf2a33c44b28cd59d63fd8b30a74b14bc2968613274957ee2db85a7035557c601e810300c557762f38648abb715b42b087a0ab8f16dc2d381aea90f14bc29883009fff208c0574feb89763f8ea438eab909220bc0634a39888e126451c866f15093a3e1368ece84eb3aac7f18e8f04ea3a827f1c27f04ee3f92755ceab1fd609cc82b4e919fc63a441378ffeab8b3f8c823557da3fa59549394da7893a369aabac61b2db136a624d8da8999f140c2838cceaa8f14acabe528d8b064a32a87c5d326d5541ea8384ff09f62a2aa83ca850a0e3332a80d5011dca457424d9168aa07111cbce44d18bba15ac26885beaa0354048bb84991de1540624b849d1dd553fe1e795f107a953ee00a801901d553aeb3f8526a33b46741e749a980460444031497b867a0afcb64495b92b60b5c1758c7492b7297416c8aae8e03551c75246fb8df64214385908a8df71bec3809082926326a449884a103ae07444ad97af12f524c64d481d9126153362258410a8ff15ecb9f5467804e5bda5b5c02728cd26e60118b6a8237046c4dc52a986ae4aa28f6c77923d9419e1d59066a8231c5cb8949cf8b8a273a9d0c01b27413e361388f8ca7770a0c9dd49b38b8a26ca9e2c2c12f714ee634097aca76f0cbc17e46d189121b429dac0312dcd08f611e94cca767540425053ad80625f12053c0a72bf51a460538690883b173c20e53a3a76a12829ccd4fb09414d3628d95daa65716049db53058b625712970c68d2bb94ab62e49304a3271fb4b3d50fb8b964eca2a0c3d9043601442a050bd8ede18d48a94fbb8bde17e43b7865b184330843b0421184220d427d2c5d30ba210a27cdc2c328fd3e36148809d296504e609c91d29efb173cb3a4dffa73242526fbcf7d1bee3e94116822b1bfd37de7be8df71f3608bc7dd4f7d9efa3e3411082231c653e367be8e0f045241127bec21f044e089470c4e7f8bc216fc2b781c29547138c5514e778bfa17c43b04e39801a006c050847c9bdf4fdc1804c9da17a3df418290fa941b38e46f783051c4d270eaba8a0f09f22cc24e0ce791cfe0c1c73b49bf8b2a01fc0c549b98232043475349ad905620824d5c441087d269e3fc83b1141925fe37497708fa30f3437480e9193a5dc43e893ac92ef15dcbbb4939a30a24e48b549418d920ec43e649398a6a3e32468c1990a9f172c1cb89ac8943153c25089bc8a9f25fc2a784a113865e3c4bb454f9282234449c897f137212842a786c9134e035c0eb935312bd153e4df84e30b8a12042a789bb0f9a2e941d689a725ba26aa4dfc7ed138126ee27185c50aa215642ea934d232526e625089b892ff12844bf49b78b2611e2468c8d1127312840ec893891a31284468897783ae257a468c4a1128218042fa85ff0bf6542c4df94ed2a0e26dc2748403288626eca2e88cd24a222a421688d1135625dc4e1978f12ff07444bf4977875a5042468c6010bea17fc2fd950b137e53b4a8389b709d2100ca2189bb28ba23342e185970a5a1014beb89d111a25a544e148d18806101c2cb950729e6064ca9389810b4a015c4bb858709d2513c25788d10a32227c4c58645255927e63fa87fb13f14ace12195bea4ff075c4b2496d83ae25b2915c0d72ed5478e0e881d9125546ae807905d04e244ea808c0d726a53e560e889828c7f146431f43bb832e0eea6c4c169038d27ae1e58bf102d25caa4f4c7ff2be5273e2c091aa938f174ca8149b5a31a49fc8dc49b38b9a27ca4c6c4070a5a25a60d2922a916f08ac1128fa8914b138cb8345478eda591a250c9b3131a151c45b89410bae100c4b58969090227cc0e7894b136a27b4a7f89c909c2271c250944313c912862e685290816160c9c588a5116a12843db8536938f17340cb840328865e1c4f249b58b9a100ca8a890928864e2c29489e492d3151c4d9898d13aa25a44f6950b1327073c4a549698a8e100c45b896b288627944d9898d032e0e942ff86010bf617d4a768993135e25a44f949938dee165c4a085ff0c0214b400e84050bf62744a79836d0ee227d437586c106023624b3e8361132526ce2a388b712d61784bc7852d033626cc4ea85d32b8d26ce2f094f32f1e26bc1c58403288627944fa85c913e626b63ac9244934b0d7417383fa931b151c4c449698b965d922a3c9410a8e25a44d281d1131926962e387fb080607440ec892b2886261c4d2891311aa513ca2e898109be53f24d2c40328864ecc4c349698a8e22dc0e889568a8f22dc4a089a513665e3c4b9978f0bc2151c4ae81692fae26b42c9896912c213a4b8345478b8e5e3c2a38969136a233c48593b2936b513ca2e896109be13bc9e2896c8a8f100c2c794210ba21d442a3813d24c223ac438c8711229) (ReplayFast.packedGroup 6 0x1fec68b483b981233cc41d88db179630246798ced0fea32443b38cf10b8e075c59d81d903324bb41cf815d181233cc65887ad19da274cb2292b52ada55f448b4c63877e065c3d6981c981333bc67692cb1922274c0eb81d9167606640ae93530b2e5ca4bb092b5252655b460494a918c6332c67281f705a613a47d1581d87220e4ab22c9d30b0e162466592b5167555f6b228ccaa5a70214969483b99e255f441d8c62aafb55f40cc81cf2a3a2f2aabed2dd19dd54ae0e98198907720ec677cbcb11b70744676483b907606640ec8cec907720ec35f86c30d9233bc46d8ce4907733b43f787a913a6171c0eb8b3b02ba54ac95a956d0f96332c672883b124154ae1d38cb095b3607456c4d0f857e0c42636cc6d1a1e1b1463e4c6d8d8631b22a6d4272afa56142a644d1809e15ac2df84d12a5560de01886bcaf572d6c3f78b58af3f0d8c1ab8ad4ae973cfc825830d20555b5e06c85130251236e06c851309b2236c2dd96d6955316440c0974a830f061c55453ed807e18ac9f65583804e5eaa749c4071d25537e2d485ad01514a3611c928c84db09b480782791d3909b6137826d1da54a3631a964a852b0a547ea828f1f2d0a561468295202d402e41788629e0f101420384d509413b06783900b1d3e09ec760500b84fe09e48234f07a07a3aec13e90d89d331594bcf4c378b924a32616ce8b0de530ae6158c41186e13d46164e93880a60ec2504e8b8dbe1284a6f4dcfb06e560c5c883bd17d501a62eb80689b87370c11182211b9d370e6e1822f1d153a0e6e28e8304523aa2747cf0701323a7a13ac2751d263a641378e8e9d333a4c80582791d313a4e13d827d04e23a4ac1ec2971f2560ee28984d6b07300c4ac65837ab062ecaae2d36908f94086ae18351026a4b1a6efcddf02e205cc7024ddf9bbe05dc79a426184c25c047fac0a503813ce61378f3d1e9e0c1c79f4f339e663cd4800830d1fe13cce7998f39060a3fd2799c313060e3cca74dcfed1d3609f48105221862641a290cd221243207ca748ce912b8960d613e8d68b06740fc8348307205d60c611c91f6b05f00c40f5582d89024ab2c15c11d020639c2bc1c76d2f051d163d887450fcd60a64cd92028fe31fdc3f858278fee5c1ac12c0df11613056b2a97030f3922562fc88949817302c60a8697182d608e2dd85ad2c5160863b687e0b03f15a48c6581d95b6102c56f581b80ee0622c0cc5b90fb61372c0bc0bf2605605601f862b0bd9604e2e79386a5a71654969581185fa5bf43a596ecb01f4af4964c19b25915b6e1d696dab01b0574a24580b82ba062a4c2c35713091f8e870903f1ff2439c8728ebd0fc61c3c17957ffaa36074cbff5809a1ae41141ed90e4b00f40c4821830720fd4b362c9876d0ffe4b32c02c36105a60feac01c749276d60062b691b124e1166634b87f90b315ffea8d81d70396289abfec2bd0086133c0909498a95b1be4a5657fb8c1e00ac2075499814203ba7ffc37124ad210e0308843293120667ff8818abef02c4afb89a8aff308a415295e8afef33e43f78cf6afeb177c2ee86f0abd3008caf457f3adb21e6abf5d7eb18ea1fe463b57f1a48606a2bf7c58f0af95fb619a857c9dd73bac0868e5eafd71fec3fe8c7aa807128437794030dd55fa611c8f9aafcf187c1439188afcb09c408182911f1a480690082ec94db1fdc536540d8f621ecc935940cafc7446cbf190aea4cf1ec43d9926728195f8e1bc900e94db13ec53693deadd75954b7557e1ac921acabefc58f2fbe1d7c3cd50e9a1ce1be487457d98ad25f6495057df8c2e185493957dd82664e32bedc00f011d530630386770c92530436545419336150290dc0410c560a5c90d57d98c2a1e8abebc62324f92aae2ef94f315555f5694a818aaf8b18e421f57b9a32e3f3abb8c3a50756320ab75c7430c465baab9fc0350e495a561b082e52079576e43c8886a42f0db490b4aab8f621ecc2da85df02c20db42cb92af15561f943dd863118753d960a08f64aa3338441149054839305a406b81c886970d841a54db1a5724d6a6d3c6972a3254526b1cd631b4e36c2abac2b92e0152fe15a970083ff0a640ff530d88ca4c32a4dc0fd053e0bb2a45c6ff0cee127435053c58b6614ac2d3935523f6118c25953ab8c760adc90151d184465cfa6fec235278936a611195fd2e7d0c8e14a83228a5b14bc29693aa9acb181c3504d63893236a26b0c4cf0e5a5d12427c6290c1208b44274d5f8c760b0410d4d5d846e480a6adc5eb28c907fe31681fe9ab321548f4972c9a9f47fc0584d439a4a34bea4d88549a4b0a4ca454b6b852619f412b885523d24742448c8912e0622440188d590b6614bc29585310b4e35845b58d5f1a5e30146b28d252d2a09046a186bd0a6a358c25a849d1812088c1868d4f1ab60cc417f4d25abb63016297852b2d512dae29591fb112211949aa95c70b66169c259828723652246ae38d591a4a5dc46ae8c0502de37f46b08891045e0a1c6978d63021e2dac6af836f0e852dae24e8b6a9bfb571cbb88d5d1a4a37f46ac4c05ab8e5dc46ae8d251ab230146fec6190f1e090cbc38d6523ee1d0cadf80211a5e09ac1438d5f1a86043c6b1849d1022226644c8829016d3016ae38d251ab235841178d2f021e224413582871ac6181c3878c051abe112cb69849d112e23c447485e70c95))))) (q (q (q (ReplayFast.packedGroup 6 0x629cc51946d01ee3b4c82e98a927aa44940158d42b1570ae488d58a9a0ba3b4c7b680291a871ae413586b70c3e403ca2c809b1a8644f2b24d1ff1a4951b6bff858f0ba206bc0d996490d7a1acca3685ff235d628ec51913b036641741f09787226a1c3c5ab81cb17cd628e89d8ed326aa449424e9625ac4a2f32623d8a3188e1a5c61c58a787aa373c88d58a596b2072c5f455058d1e1ed2616cc2d0d1a0294a8258a38d321a7467a58a18f52331a85ec6c118d507aec1781eb006a06223bdd0bd187508463bd8210ab87570c5ae869d167d570e34c869b1681115622a8d2886b3570c1ac8216aa53403c6e6913c877b0ef45d253198a1e4c64abc40bf8d92139c05f9528a8171544a058908b13f5c0c723589d920655e2c4dccf505b23192bdcd13d2f723c7aaa9ce1120a6111c82853b384721ce2749c4a101b23a4c9d94a55b13629523eec5e1080a101c250955301b213743ee81c6aa9f14acacc954f0af93c460068f10b0eb61d452e82d705a628fabfdc72d024d5f6624e913a897b12f45a34b8d87620e9c5c648e191c2095a851c2d717f13fc630f94589e23121c9b542a99e22428c1548ff0aab7016c02e8ad6a51f1394aad47c78b9a1f1a1dbc3b7251d1b3631686cc87271eb41c944db9e0e136aa56c6072959533630594cca8ff15bca3f57cd893a5fea0e4c3c703915dce2bd97d8ad9b0134b6653a180264e82368c50f0da15c1636a86cf0db612843014a5b86da296a948c3b725214ec624893b0ac571654bb94a898bf22a224a2c3b512894cae2e1932aaab71fe4aad47c78fde1f1a3f2c7ff0fc94a3e3d5928ea5471ffc9514aad8c262ab21c9c3b9072557be10e9704aa17542cb15530583064c1251eca3d2f99331e2c295ee98bb317463e83a3198d4c662bb87752631377607e8ddcb1370e841d48a56b1331bfc8a847738ee6591ac4bc3cd25156246c4885d689db1b2427657d5a50a50328f9c51923e559ae2ee877b2cd559ce266857ca61f59cc240930ea81b057492d97d49e0b21cc43c832707020a8c782528ba81a4a2ac4ac4150961624e1ac9202b12315543e4521d87521fbc90e41fb83f6315290ed21d0705623e22c808eb10705ac105834ea4f32b041d18abca31f12842898f068d271a4cb5d85a9231e49e2b5ac58f0ebe5ad2987c4e1261d61363fa87fb17dd0d9e1b3984c9a374a54b384d0b87a6527c88d4c59b106346c3f78d1283f707ec1d38c5898f7342c63d588dae2a4662c45c36f18215836175960cb1131ff43fd8ab4b10f1d3c93554c58db653920a3c147029e4da262ec3b118b931263b8858f06d653125d2c6c91892518a4ddc6c913762e92c42c52b2c9248d2c41cd1b1a29620601c847699f762043fe87fb19f5620667a87f919ed236e46d8d110ff2344ac3fc9b118ea07dc607587d89ae12821b3c35f06ce2ff2b57ccbf0ff23302ab9c5172d5d226e2c184e11135502e92892fca6f71284a0545d78bae4dea642c7ef17d1317e3b7876b2ae5315662f8c8507463152c3dc35706c22ff262fc3a90742317ac3cc3ad074e3202c3bc4f515212d960ae85e1272217b45b2801eb0eb0b9416b8bf6b0e7193c9f58066b0e3328460981f718f161be2b4986d8af61e6ac34c36b272d28f61d883a718b525061d886c9128228f4a314ca5b0d23292c35c7fb156561a63f787f5193d329665287fb1941619e5b087fb16b50f061d887f305b20f041ab92b8952b1dc454a58659cb60d3ac31c36b16dd61861d683a714c961160af806b03215c9e5d5840b17594c7e09191a900f2501c97f972696cb6114b18441796ca12c42598417263d31761d38c5cb0bf0f1cba4521da43a6012a5ec82f01852bf61d883ad15f914ee95f853aa92b5254a5e585d8ee205841b6976f069952f6a5e87fb0fde347ac2dc66f2c2d61662ce838496cb1ac45b25857885a13842275855a2360f7c86f4cb189d632c2a77c779079653baae2c3cd12fe4fdc25095c492ff0f344bf80e90af6071a158c5670ad20ac2c29c26d20b93fd63798dcd1fe961461b684a10b2e1ffc3b685df0cd61e3c47a92a30a5e0bec9c6c01502b64e32c27c35716296136c268b1485630ac43f0494b9296075c493584d86ba2b82bb2c5f92ec949ae37484a124d52aae555935eb09749f49af4a5594ca0e8c52a584985d60b9c51f5847864e0a341c058458b6e0702619c2f111d60c6c43485530aa230cac21d29f300961067a891b5207560fe5db83a1174d33ce1ab8cf2a04b177c95794f30792409467846178c2e115c64d583b89d22ccac0ec5930f355d962fe86eeac8b191438f55dbac8a576ab70c7fd0ff62d72b22c7fd0ff62fb2aedcbe90ff22f9a662c7fd0ff63312abdc9b10ffa1fe464f4cbd85b213ec38f45eda722039400f41fb87460ec465e41f983f207ec2f644ed817e13b2a9cc4890d2534662ca80852a713406289957a98e710d437a4c718d362682634cc7318e234043618c6898e731cc68c4c718d921b04638557d8eda55a6a2894e2aa1b55a429152f38f3a1dac3b052938c5e1e8a933c70320a91dde93387769a2f5b849af4cf387420e2c17883fb2bb60e12678c36d0ee25bb2677c00d04d133b628c86af0c7e514c39f4ce5810a5432665c3cb24ce2fc2658c0c125e5324630c97649813013c07a4bcb89ba128259dc8a928bd274e3b687e691b7) (ReplayFast.packedGroup 6 0x2a124dec49b093244ec9c99124935b126c24e912f1083119489247c985a65c5a3e3d1fd2249191e1b1984e8abf194461b4431899e4dfa15fd76f30c90326b069849155d01e63e382bf00f2035c1f080c9038b0904091412ba36e3f3a064c3e103360724915837080f31f1c03c905d07c20dac0b491b9038a463203cc7c700f20afc8e0967d273204ac064905d07c20f8c88d81bf06e20d9c2af900f18e210c22afcff50abd03263e38079057e59f409580f7033606d40b7924d20ba0f84323821d1082020cae08e47224a032422582432269191e97681c5abc65bd40d4412ba73247049a996e5038a04ac82e86470863503cae084308cfb17c4adf43678a364c2215fc7c7135a54744d6828b0f921f1c82e83672506446c4de80e9058a0ae415f913d201e3f3c33e89ea937b26f44f5ca7d14de2acc9318a0e937b3c7c083905c8cfb19f431682e505be047c08c972f225e391c464851f088211942389125226a182ca4443678f8e26b49a980e90942038c06e97f0838b0d9c0e249ad8f921f1cb3e905d135a28f4c3a911b07c20da4199946d1f9e0a641469528886310c489249ada67259f2323cf1f0c8e46e23e4c0790dee1f1c3e495f3079627ac7908bf122361b6c6e687b12ac25c144d6912f0e4e41748d5987505ae079460d49ad935a0e8c65984e7196d26b663284e72c211f263e3807913b21f1c03c905d07c20f8c88d87c9135a51b4638900f1b9a157a4d6c36f30e92106220821d02de0224723811901911f2678f9353237251b4323c167053e0a5c89e8d5f1f9d157e03d94e48993239c323443198ca31842058c6e885f0a647e7432dae3a44d20edd1252fb23b4a03dc68f249101e63e380791a1601ec0ed92ab01ae04a20edd12f1a16340c0ed8cf51a0a138466e905d261257920edcd0b1a0644bc82e82d93136139463541c586e2437a084d45b19a613dc673407b8f8e066c03c8d0b00f6072499f92aa80f701e428e87c71a164704250819b021226d4955816301ae06bc09198b300f6007c12d94de821301e43e38d0b01ee066c6818ed3035e41742e8962b3135032642081da80f31f1c0cd81b502124704ab680d9038a15e40ae81691c164c5426b84dd099201e4b3e89ed05764c7cad681a880f31f1c08480d9033607141cf8f1f2ada058c0b4815d02aa470407b84b9036a365c6cd8511099259f414587c9135a36642c5953b20ba0b9c19680c9137a01e4600432da38226bc5fe8079a81e06a4091807902a503263b392b1123a21dc2af832d085e10c4b7497a9019136666459263195526b64b5940f2b8230ec89247c993ea4f52264c5111e3e15ec2bc80f709723674c0c94550fbe3f3c26480412a8e5704c59912504d63b4c0158099015a26b40624109abb2042465f8d1f155e0e9c88d87c9078e573a3e4d67d01d24d4c0e98b5682130424b9295ce821357646cc912f033659f407493531e3e07040848569152e1f2427b9506a73713dc54b4d99abb2066c2938d9901d24d4cb9297190f914a0ec3c972719851f260e281c1073e15ec9cd928303a61f229cdc35527360d9ab93c3a119414a0e5918b15141e2d6c94192b09b3357640cd967d02d236640e0946d27ce44f43618b5b03a62aca6ccd5d92cfa05a42938d9925da1654962833707c159f61e88a3d223557660cd87d12b9f256c82e556194fa0e8c52e546d94ba074c58352aba5561bc489e90bda8da1b0c85e546d9a121b1463c53d599f2503cae093d52249342e291912f1a1633d455784e71a094aae6828d1f0de244f43648c749a17148c897952d31611f2653e8ab324c629ba3e3c7c90f8d28d653b805f146930ee59e956116611f263e48d0b20ba30eca3695d92236072c1f0836b25562b82a36d05d07c20f8c1b5911b25562dba61dc77119e248b49b796548f931f24bde96aa8f931f246cc8d9d187651b4ae7836b07c1573e82e81cb2b9e0f84570911b25570ccc9558fcea8db1db4b63859719e205841b6922d23aa61923e4d46d2be65aac3d887c8a8db30ec5c8905d07c20b4cc3153d59a2a102c67052ab84460884c4f9134a4db102c5c75223ae4e2ec2319c1410b0a18ca638c28d05220a4cbdc4c3b97160f3c88d47c997662e8c17e926c8f8f4f5463887c717d251b4b3e913a8f8f31c49ea8d991b3a2fac5f48bb317ce2f34c5198a70f521f1ca3683a712122f5c89d911b24a256ac1e987cb0f92058435f87630b2e4abc1b692c50afa389461d8bc10d0e081427b82cb099a44ba638d2ab27aa31c476981a9027a05340a592232eb162d63ac913ea4471db42cb967d2276126c24e912f224a1e94911575999ee32cc41d8197074a1eac2e596410eb2160cbac8ccd192602140c94c71acfa44ec0e78c70acfb165cabe52aba5564f52b15d355224a00ac24e8d4322754aaeaec911b07a605846cc8d9d0b2e1dc49168cf1255e0db495591d52c5659f461d58b38d72311c89d55698eda5c64ab458b1952e148c67384f3225d4f569ea98b11da606a409e8be928da44ec5e6876d29c6186c30e9451224a50842c9849909262f7c9568bc0b1634f546cb81cb167a2c8c5ac8b570eda545434b85cd121244ec9c594e30c3a3b4c2499124b15f0e9c50e58ad8b9a3c32c54c7512c01628e5f493df179951b65f38697179931c65588a970d2e2aba623cc471a3a31c467b53d5affe)) (q (ReplayFast.packedGroup 6 0x9f44f5913d086244d43878607045e5772218c82b021e008c395862f08623c7c01e809915463f3c110829700c2072c0614aa38c5e18642338239234a19ca4f5d7332cae52b4307860d1f9e44d4892913f047200e4ac249adb0aa41724a1d3b9227922163828d9c8d6f183c9c2446388c647f214dc72b053519fe013860b2be24faca44461d93d6132627e8cce8927011c4a1425395462a62062c28d0c56192c464972e80f3595c44286cc800b3b4c0628441000a4494129807908ca00cca22912f226a5b3c807809b20ba045c38c849330a651c489e841105da218442e88e723ea095c2f485eb0c951046148828d1e3e3f3c11b8f9a80f30014892825300724174b67826d1da603141298005224a187401c96cf201e026c723905d0926043c7d280230806110403c912f08c644d4056882510363aac0318609007644fc3d291f080f3094c7238005224a00e482e84931da6043c0628441082201e447491350e32193a249c21d0d7901e67238ed320ba043c00291250072008c12980c5088201e420888630926209440d89a9007e1af411c8fce892702dc05684fb012e026c176900f05164712208c02323d220745f880ac84a7001489280c51da644ec1298465288a26b489791350e1a417439f81171532021c3a14253a27600148928403018a11047698e47004600e431293551f4a4174087827d04a63c7c208912f08c644d4117870f0c0e4fb47e7804d23e2555c0508289236510467238ed3018a0014892913b20ba09f41298f1f021e189401c8fa526aa008c2018441093602dc412881b03e246cc10e82891352028401d955723e10dee13591b284a70014892862500723b4c01180c508823074412881b2df208740f84005818a3b4c002803120ba225c89d89bd018a00142208ed320ba225c89d86b708e244d430584df00f22264807809b04a63c7c0908e0b227a1c143148d250992214a129c60b0136227424985c50056365c6cd8ddb05222094410884723be47d48e8841104ae34941298fcf28ba19fc89e82370c76480c46682c111860dec88d48998c3e1a1c14186ba8d6f4174769912f022e2264135985329861adc89a873d1a1651bc04c8f1e9133126408b802b1a8602dc2f4860b104244d48fa97370f8e403a44bc441135a183cbe6827d0cf2225c6a1889d01fa23c4897809b1e3e22648074e0b8e4e4f9a6a1c02b022e12649ce80b6913b00acbae840e913311c4bfe9135295a44f2002c409018a11047698e4720ba043c33c913b000a614c35b86f71c16226423b40059da60314220905d1c8e043c33c913b005622746a19135045e182c75588251bb602b478f80050136018c807881f050651bc464948922793aae11788e71036522403195f1227a00fc78f939f1f9d350e76980c520ba1104723889d021e19e489d802b0e62350a44ec4411c8e043c33c913b005610248978477093202dc412882123be47d420785e90f8e403c35b88998cde209a3e3c09b28ca095c7e7828b052218d411c83111e3d19e6015827d093a2264be6442f806a06a2062c7c7018a41747698679113a00c421789bd84d6563236bc09923a20104755442f80621bdc36b912f0e621c9c89a913d137a20848f491f510c6044c7908f1f008610bc8ebc121011d10be10e8237085e0bb2790c61f23ae0a7c80782ed050608740f749bd8c5200c40158ddb1e3e010c090808f043a08dc7e78299022602b4a3482ec8daf00ac4de86d7104a20848ef91f51e4244d43058445081d3c863919737227a2a16807809b1a49227633c8ed30056031482e86b7201e09b444e912f0a4e03dc6a1489d813600ac08b86d71a16208489a91f50536349489e46d7822e26f405b46799da600ac062905d00f244ec13e860f093a22748978a850dee1b5c07b8121016e3c7c0d488251052026409e91df102651dc46586a70d42161c33c46d78dee44ec307905d04fa00ac28f8f211e3e03f46ed88291026522c89e872b0dae1b7c89a8d5d02553c8601880432852091404746798cf25902542c89d225e3b4c89d849d0c1e417413e802b018a149c07b8121016e3c7c410882923ea204c7c6948b201e44f414d91350e1e46dc7e7823727550a6e317829a913b3b4c89d849d20ba09f401580c5022e02dc41291df2f9a1114b8191348537091444e40c58f8e2a148978e4720ba3b4c062913b05361bdc705c7310e4e44d46ce913c85373b4c82e8e47150a031489d912f0046043c28e84b90d6e403c136809b015a20848fa882b1a4a44f42678f1f007a0a4406340c5a25e008c087807904fa183c24e80b7104a208441491df103620ac4098c95291644d489e872b0a3a12e42678f1f007a026406280c705160a5c14d8fcf223608f486f822b039a26e2542d34315092fc600289a8950b41747698e47150a2fc489785270e621c9c37b9135227a1f1c6cec22f021e51d480786870046112c305948927da23a47e7881d2df23c7c141947897e34174769810f17e21f1a4f5c9eb09f6559a5f8c4472f352a167698e4720ba44ec6ce912f0f8e01e47238bf104fa008c0878409093a183c54280b72e3a20a489a88130e56522c89e4d9d9da6417489d810f09362a1422387c69b3316a4b1f4d0b888a342a6afc0b723d65cc2685c4990c1651da635c607093a5a0235cc26b0d712fc6293912f0222126c4f5ca990a02) (q (ReplayFast.packedGroup 6 0x3c8615d92e09e3f19b432f89a89dff1a3415e94991dfe1bd40b395a10bc218dcacc93549dff0af494d4ef987f20012760cec901fa3c62755d3ad0f353a162f097909c174bfc8dc49f993f227d43f789f29bb718dc37a4d9d83ca36726d4c6db09421b5436e85df1b3b5c1493e852f25c1365e6cb8eff051a3be26cbc2913079359608e810f1d952a661b5932e80f3001403c8a9893ef00c4a6b40b793ee1fec4f640b3893a126c828846320a501e639b8d5f00f2001439d873708c6414482b8ea11286127452586c72e8e17fc20396f30d9501e603c80051aca365a001c0b3000602da6cdc77106e1365ea4a935f0b7a4f326b2c0790e6e357e3368cfd8e865dd2667c15925213256967947a98434b3c0454c198046018a03cc079000a1cdc54c4bf18f461e742c796a897970f24a744b6b8aca159c551c641274d2a66a4a8a85af7a4d7a526d5bf2ba101e6b81807894975fdc3fd87f519f927ae2c789ad8ba2153203cc0792e7e06a203cc671000a01e407b8239048647f41fa8e2b1d763b0486d95131f66008cb2b95fd016d01e630c8079135356fc0d445219f9a3f0c29a8f2a80f3001411c82430cda19c48fe8078881f372408b800680f3103c4d489ad00f2047408784b90a423b2a4d6ca9907ea544a4d4c3f51c5501e60878ed11d9e01e47424943851209d411948f1821e3b3a46ec19d02a5235e3ce935f0eda1ec461048c7811e024c2cb9630912f08bc1108fc690c7181c01f97a2908347d446b423d856608f2415c11f22511f1e14c94828d9710145e5467f888210922f3c44b0cfd104624b905081d703dc07540798cee01e2207c7110e0e44da187c10305d907fe33d827711b904ae3e386a0818f00f408280c6800b417420781ff0bce00c430f800504d607bc120826d30aa0aecac94005a0ba0c3c897882b226a1c642f381ff081e00142488ed3022e04ac8078411013602cc41091e923ea218c2f282ed043a088c1168fcf21be011ca5d8dfd06625f8a095c61f00620a0ca3781ef1e3e08dc09545e783fe103c2f3826b3071179e187912f20ba44f400284910d96403c76981170136179c69246cb83fe103c01896ce8bcf1b2c42a430f881e07fc01889bd03fe187c20780051da612a4892802b20ba1244187913d0e4e1a0414d91350c16179c807809b016a22744128441108e21047e791d11e3e04849de48418062011c11b863b2406023c160850d2805179e207830f227a0a6c89a81ff0c3e00c40028ed309524494015905d05065ff40f78f1f046e376c6d48fce861f07fc30f840f0062001476984a9224a00ac82e84910bce403c3439737050644d40f78705043a08dc1208fcf135a0a641339575012e3c7c07e830e8bcf026c5b541ff881e41740028491227620ac89a870f0c0e07fc8978ed304fa045c420913d0bce3f3c111862b236e206478f8dcd201d210630394ad1abe23c400186cba3d202ca2f3d13b20ba08dc7cd863b1e3e480c15b900f2356179a0ffd13b105644d4303905d0e1e103c00284911da609f442081ff227a1b2c7e782230c56206480797fd1e3e1b3607e91b68d97011c11b94bb255e4ed20ffd13b000a103c4158ed31082417413e91350e1e124433b8629295a23b44788813101a47d446391e910ca225c7e782230532474446b86cd03fe1b2c17682011e3e403c25c83ad01ee00ec05098ab01dd225e01880050922011c11b8827011e3c7c07b809901652106207905d112e2102477c223243522163118e8a90575c0c20748278086475a14dc4710535206633d828d27925cba3e3d22511dd179e33d8a4b1f1910c60c0943e881f417400284911c8e179c207826b086244bc08e8ed304da1a1c3e39135045e113440c8f1f28de51e489e8fcf053257a240cc02301322064b7c47c79c8e41742f3840f04d610c4897826d30623f3c4a18221007e00147698023023a1244b2b88451092208c40e80af1352025c04c844724aa3c7c89282b923b2090cc2a443184d6187c002849109524494769826d004e043c3438431227a1c9ca378f1f007a026405788251042477c4158c95226a27ac3178fcf052e031c25c940305761bba218c687000a3b4c2549125110a44d43989274881f179c723905d000a1244207912f023a3b4c01180b7104a239c2189135045e5b9a2f5c2351f3510c600285e720ba391c2078ed300461244897811d016e2094423882123ea10c4413900f0f8e17ac4f58fcf007e0884146820093d71c8c31786810c3e5fa411c8c19234a1bbc1609402904f179c002905d1c8e103c7698023092244bc08e80b7104a211c41091f508621c8c9dd44319da6391c82e913d2cae3f3c542913d20ba391c897811d05065f3c78f81272cf212ec526440f800a124425491251da6009c08780b7104a208442391df103647d464a9135081e3f3c01f82212cae44f4218900f0f8e0a342f58200881f3b4c2549125092218d411c96f70882103c2f487c7104e403a2f3ce4720ba0014248913b1da6008c13e810f016e2094410882911ce211c40d91f510262a8c80789eb225e12c438985e717e244d4303822f291d2fc6769827d00460014248810f016e20a44098821104a239c423881b23ea2a8c80789eb225e1c4c2f3803917e23f3c01f8221292201841af978721bd2fc611c8742954709f433d87c7226a1c3c6b249eb8922) (ReplayFast.packedGroup 6 0x91412096c70d225e0c99386ca84c708940328e3f04c60484b81873c84c7010c4fc803104c61184120852118be495c9b793268a4300c4021826304821b82230c0310c3e07bca3d8c5f2f81098e336866b011d089603282250c3e52549af85bd0eda4f34a714225950a098c71f8065044a225c290824906d6118460c841101ae0f4a131c2c904c61042230c46118321042230ce3f00ca293411288970a421abc124836b0e7a0a2c16484610a3e03a41e9446180ca29344fc8c5f044a225c29086f707f2118271fc84d05961042526d0a300c9148630f850b149a4d7a112c0650c3e19b4398866b0ca63c1cc25850b0c4e0894adf878f0f3250dc3578a4b23fa554c2a58c59015e14841108e3e98330fe47e748979832225c7ce4df9a0a2126482948979832225c6fc49a98c3e26a2112c2251bf23ecc1158f9c881f103c7088ea10222414a851c61f231206a2551d289154540f652e87fb14c140363f78ab0984300bc6105005808652e442697ea9f9f3e747f282a520b13bfe3fc8ab08d4f186435394ca9c8708e423880312ad51a9e31a80bd00a63bfa351d47b2f8117a635185e90d4d365e22085269a7318bc2678d3881230244483c045120d21366cb884c8f1b00c4ac2477f8efe1e3496088c69833546411182211c8504ee09d9294844b0894110821f1c55089670882252079040601f8c1881f703ec73781011b913f2e2c7859323f520262d588089f8316ac9994f938c5e34e27a0c5ad26e93c7e2ef80311f9e231a639c5932eee48ec6394eff80a2469a77cc5d32c5937662c980929b53186418a4d9d8ba635b6aaa86f28fe31fc45ac87eb16b5357e300840724d61b2a67ed4f90ec133ee74291ca99a31414a834c7d8bc25ffa616d5c52ffd27664ec97fe9287250c88f844d1c7d305e04d889c93d733343fd8cd0928711142238e42912713e427e8c069007178c51f450b8a161fec3f78c128dc704cc0be815281f703ec0868dd88dc31e7491f81a88d231db49af879d26421904beb46498b2e0dc2313d6771e821fbc670450b98221fd460b4411a94e31dc3fa8c7c855714acbf742638556098c7e582a120190aae8029117054a3f02131c2ab054e3e4a059d597119d02be2058c5880f30aec9454065815e019400280791df2415c20894950eda1b9c37486e301663a844a182630576174c3f090a3280502ce82a90570c0e1c2c0594461843a415422085930c9e1e8c4718235048220347ce888f1c2110460578065000a01e430c94952522250a057c06500f2001436e8ef920ae02bc2088ea119fa224a208d05720aa181c37b80b3851608749558942815f415c395866d1abe414c3a1841080cb019400280791df2415ca4a876d015e02cc75089430d1a098c2e984610b261a44b1691ab1a7111863cd96552349098e2308cfa8167001403c8ef900ca52543b680b2816f1b849ca94ed016d02be00280791df20194a4a876d20ae087475089430d1a02cc82a870b0c0e02bc24885d30a1603dcb1682631a7209ac31380030c92239c412450ba0aa1a34750821d0eda142c348c5d32cfe47ec2c7879b0a864692057d0550c0e1c2c10e80af01ee33ec24e849b20a2414c8fe947308824c1c708846700464fb47ce40afa0aa1c2c3b680af0a1711042c9864f0f461e6c47493ad103a3844b7c8dcd1e1102ce4a18ea120ae35b431786191a72142c0598cfa8a17174c8b88d9c815f47f42939051263e414a032c50b19fa142c00280791df23c7c4a18ea100ca1db436a86db0e7e41546b590571ada1a4407b851b1b9a1d0c4f58f0920a202641fe849d005631ac0578e111042480c0188f9d03520774020965510061e74097818702a51a4603c8ef920ae415430394411b9a11049668fcf1e120bd401c809904d6414424e889c8a17001403c8ef91e3e250c0328691043a001403c8ef91e3e250c75080650daa415c82a86070dee142c07b985b1b9a47f47849051013212740159583015e38444128d5d11ce3e745f8c62b0c91142e00280791df23c7c4a18ea100ca1db46e694411e124b3492b8099275a4c246d4406592863a8439f905700ca224c28591c49127292c230c49d0e864142032c9430d1a3a8482b90550c0e1cfc37b8d6b1ada087403285d30a161bd42f785f90c4e18dc32488e5112611842518c2c88c33a8482a905720a25b4c5f88e1080cb087482b90550c0e1cfc37b8a4b093a41448fe947308c21104b0b850f00ca384477f8f9d00463c2407c93ec9e8359dc66f40658dee087482a84410c9e23a440e97930c7608dc11a821b1c2240f49cb932300761e940328f409abf357c525531f892e33ea984c0f91c2136a677c905720aa181c03c944108824e14828862526aa17446d452ab856e0af47ce8f0900825e8a677d58519de0a22948c6e909420aec42c527580260034048520f8eba483a6b2c44b0cf1103e6b2840ea4ab5b2c8d7524d8bf218dcbc050a38c4a4cca6cec5d30dca4e5493e852f1b391f263e490a3148148ae6e68128a44b56143ce521b8bf25e028f8d009051a3f125f8c24117e1475ec448aae9b3b3c843f046918dba174c6ce8691236612d26cec6db09421b5436e85df0ba636728e2c68d0dea46ae2f795bf234b4e8413450dfa3665dd286dcfbb0f393f3eac292cc9f9b2cf43fd8b409f8f284c3fd8a0e8fdb285450987ed141d)))) (q (q (ReplayFast.packedGroup 6 0x2bc278dc1411e893c267578f09211d240620585c912012c5e27b8b16907f074c5a047eb8fd620fa77fc5cd1dfd37766ee8dd29e3339546e9849d1ccd3c2624e9076920310b44804eff8816160c3ac92bf0a6d3b063a892369d571dc40b0836d069d14ee2e5853a9cdb066c73691b899074b5464185bb0016543a3f6c7590fda372a5e7c6990d3a2f3a641d2e525a91f363e587cd0f521eb43b38c829d4709049da834e9cdf096caa14b8d87662e32736c1ab02c65cf2351c19b0d46005c98b46a383364c5c351800b0086382a720c2e51c7f0d741fd4de586de49926e5c5cd0a724ab491c859d121e1efa6dfc7a529e10ef63d683bc98a34bfc8c64ae795ce5d6c6284ae78232041c0898dbe955b028415a947c946f28dc08981191b9528de751810d1c25250e4a181130232371a4fcc1131b8d250e707810d1d3d229ea73989c912f0eccc57485195d2547457345ed82d217b40e0484d82d20f4241fc6973159200e45e8c368fdb04f4453473daa4205349c745578902596409188ab116602e4460883f0aad1c5606b8122866f0cdcbf6441988324c62373c1171c1d1b9608d8e17022a3712365c7ab198d1ad60b095248bc71734922453b8b9a20ea255c5cb0a75129608581171b7d11860888e6c800b019400243e589fa28da032c0650e79098e3bc965280cb019411a8262815f02bc525426592861c52057c0af0c4d08961298aae837b009ca6640b7846e048a032c1bd08c202dc1328065044a1c9c9d186810c3e5c14944852f1e3e019411280b704ca118439393a30c3e0f940de82410d024a2439187ec87cb019411280b70e4e0f942528264837b019411280b70e46225c393840f08c2099436e84ab1b9a40f471f880300ca089405b872704ca1b7423084ab1b9a103c81e8e3f037a089405b80650e4e118439191b308ee250c2f18a8a837b1c9c9d1861f0eee1b7436d80f1037a5c540f196c71cb206a2255c265044a02dc0328727081e129623086dd094a40f4365884c894b0a0c426903c88c31184252983700c91296230824104c5118605b8065044a1c9c09640b7816e1cf21fbd1d731123bfa05bc2650eda1294255885108c202dc8eb840f04821fb205bc4ab10a201941128265094a1b9c340861f0d6a1acc0f180b70dde0fdc86d40b78eda1b9405b8483260e2a14a87485190a2089403293b904d61a0471284910ce2099425286e72fd612ac10e93bb048a090c2078de523ad21461328065044a18bc34084a50dce1bbc12295d28dcf1ba437344ab894a099403282250d02133c25086e70dde17bc31795ab0d6a12ac86d876d0bbe078cae381a924aa06ba373c6e7058a27e2252c065044a1a0442880651cde01941128681094a0f9472091d708c238941328a4d0c2619c4556876d048a625c12181e3241e5d04bff978d0312057c98892429c8304a4252c065044a1a0442884a500ca0994ab486b11c8239bebf582831099390625282650eda08943748079058e14941e68aa72ffd129603282250d02214403282250246390435884ab0a1a12942508e6f2fd636744264e6f84ca177c11286e724d649f429794090b7d39060328ff1044901e637484a100f1335666a8cdd19ea13846824e3fa3e2414a6fcc03102593796132876d044a01945568de5241e3e747f28e111d42414c8fd809b004600fcaa995f69bcb1c6c8f84cc98bbe1f6c9704c738c3e1aca60cc76d303927e6340861f280526a61e8847c91af04dc17d47ed8f46454c0188593264d1c568938e4108964472230c4610e361c5482a473d93520192230d0530e2e449a084ccc9021110a6049959f0b2600cc239426584ca52521fbc24102590f9639e83f711ad0d3601881f084cb019411287270e4609941a683e50d5e27e42088a4b0852010c141846118be090492b87a323fa189c2c78c19015e3f0c146900688531abc52587270e461a0463991fd07f230621f2c065307208941a680650e4e1c8c3408c730c4e46cc1fc9552869b099403282250e4e1c8c16286df0942379435686af14960f94021803108c23a2c62f8241150a4dbc3d192570f3a10a42b493272f8e1fb41a680d7293d0f960328de50d5e292c35682250dbe128413282c50e4e1c8c44b850b03c63a2c62f8a8508521fb41f28c189bcb0194c1c82250dbe128413282c500ca1c9c3918681112e187c7459271150a142c62c936f2366462420784770c4e554c0968fc707ca3d9260ccdf91d411fb68888ec70932443a132c065044a1c9c3918681149a187c13282830d5e2134525927108223a2c54293550fda164c92b8eab08ed1fb63138c19015e3c62132c065044a1a043f68411109a0994006958c8fdb0194c1c822500ca1c8c3408727149a187c9388e8b150a316414586bb0922225c285936f2366462407d93c30fda05047958f691bca519c7b34c1998b2189c05793b120a23b247e1911f1d821b5a542c58f0eba1e6a526c405080e61f239ec73d1cdd235e78480ff20a51cf6750810b1d95089611280650dc30a0c365d6cf001a47e2351c01327811a4600782fa886300bc2189457259e005402482ab0b6239621fbc11701fa3c6a131c3f907ed0896032861f044a098ca4a90052e061db4290824111ad148601886a284c7089401880650c3e098c3b68521231e1b1c5b5869104825f02290d35f0b721db4bdf80311e3e) (q (ReplayFast.packedGroup 6 0x24240b492512ada518c57849918f5a11440ec8a4f0466264450c8ad316f248b409e970d13412b4e1c583a70f5a293c3e282330642493c3b3835705e20e4c1e9891b123a247c4a2859f10f621dc4578b7707024654193824b0ab607d416382c90172036c35f84c7170126464c8838b03361eb422881d90b021f1411989a12c8204f4916931d148d293e0e88450933f4fdc69196e489db5da49f8445189da2e1422894ce89db114457a84ed149e267c1198c271342276c1ce8af313392946178835b10e621e44548a51064e0e042ac82a5098e167cc2c445189da293c4cf845103365dec95a936126a60574a238c39186202e406c899d18824f8c44d48a1a6f6048a228c39d035205344ce8145029604f42768a4f133e165c5f8816103261dc402b808515a630c42d285a70ba6160c2be8c390856102c29c88bb1142114426f8c2b26da04a25f8cb85035205344ce84ed149e267c1198c1f17e22b4c2e089a10eb230fc6134bf1983e165c0d48145029613b4527899f184e5c4471f9671079d26462a789a089db2fc427680f7188a5c7c57a976118360b5c0cd92eb2596307c613823307160d5c17883fb110e21cc43c8327070207dc152899106de312c3ec9048989708cc1ce905c988b309c1d08c1f17e24b2c276cbf10336312c613823309da307c9588923111a0e9c07b899f2e3e2bd49a9815d25d60f4406e80e324860e2c7208de5132113b662581cf170a309c622838b0ee248b40c99305028a052c2cb83a70f5a267c119985f16ca306c6209463123e248c457888d09da6014b5f8c30988b03dc7e34c3f832e5862617c3971b612fc60e78b849707106c7048d2895e74704a07499d988a26740eb8af2933b27340e88b8326a602e44ce8233256a5dec06c8c2f10764e5c9878c3e88d345d48b7445988b211a42be4227844e2fc2845c14d27e11c0e8bd86ff22f91bf6381907921061bf48424703a2f21c34381908aa2f3495483d516fa2de1c243899178a2eb1c1438c9174a8d31c1c38891788b9f0584c4985cea10f41bc7a48535210d516e13f908e829f16440a751b3a36658da956c2771fdd053e0a7960aa41731ec90592aca75f472c9e650218a26033c09445cf82c240841a444178b9e105a3bdc77102c21dec9d78cf0a8af18ec7cd9203024551565ac8d21193e498c66042d585aa5912a22cbb313b62f7aa1ccb252e1a2d429bdc0db26f503065a380c1160d3c1e25085111e0d5066201927709414e6e043965a8c3b132430e8a8b27362aba949c76f252533462c88743284e5614bd344f9986e322a264c4c919a2337427c8cf4a81b34444ed8cbea8171eacb8654018146551a9f6cc4d0a711fae3f5940b14d9318e6318a7ca7d71eac1c893d583324f2e09e96a0a79351749e0c8cf0ca25eca9ded60f1bbb3774081810f1ce529ee2fc865b0ede29ea9dcc2fd2dfa1d2c3cf53b18cb65a8a979d2f30f454eae202840308e53fce0388ff291471d6445153a78a2a62529d1c79d0f1a37da1b2c59306c91fc63f88b56a743165c98f879d0f3e4e7eb81934e99374b0464d539d8aca15e40c853978b8a170c41d53938ba24972857c2f1072242ba9c7d7bd30414e368da93cb05f51a463489400999f1eb46674fada8323eb2667c767199d3db642d90af236a3db280bd0b706ee405a9bfc85b215d4dd61c898b484533f641149172842b0854a6595b50bde1dbcbf95369a0d6393c0878edea6874ff401a96a49abf128406d8d5ea673033412d953ca66747548e9932f031d483e28c863f2c861d0a2a2c27d20a5105e20a8545241e145c3ae8416a65f0054bed5327830204b26afc5f51abd4c8627d8ac4a63f59543c68188a6332a2410b530d89ea5132984c51d025906860d0940ca5831e0c96052e5806258ca92ac6f920f906860ae85e103424a140e082fd01b217e43a59254a5b74fdc69152bfab6616fa1b2c76f25b501661b280591bc54ab695684ef30754ab65a48501165931ee95684fb18f54ab659f84ef16714aae3359616a5231604bd852698a8a281a3f8c6f70fe11a9e11c86a699930aec66450db8cb6436a36bc0fd0dad48762b6921ca3af18a48eb5101a2024c32480c4e1120133560848cd499a303dc6684d39857a34e260ec0231839179e11785e680ab05ac02a520f8b2655ca542c76b150927de11b89f6952b0db454a4f058ed6483a619c57528fd0ed61da8f049473194cc2846938be21a4a2a0c38b18650f661ec85408223044451c4cbd8ffa32f292ac531271948ee11493eca43b1584bf951f18ae660028ebc6f92981369e3fc8da695131dbc5444e83872e4872268c57109a1370e6e18e829c7f0e2c9344d2381d212849b44c7b89c62d22032c06520b931b66368c7b1a45216e3f48064898b15ec94387e085bb0b7471f42af855e216c26251cb8d5e14647a051c5839e29f2680c51b223e58f225ecd01097946ae289958aa07b074481e51a783a2534a548c1d915214696a909530a2e30b1439c511f8a365f4216fc2df155d21368dc884d2dc93da60eb8f68a22f29840748aa4a147073c557503d83ae2b02803c1d117d940162cb92309a2f1ffca1c8d169fe3163c3cd4fcf87964bb27e3d71f15e93f0e0eb8ace9f67074c5ac4f6983b2284a7b3cb5903a62ac27b2d4df03553cae34a9516918314a42e588c09b130f2c6c44f1fa4f6) (ReplayFast.packedGroup 6 0x178a256c0110436004c0268e0a8943057c3be878b2c620642221c5ef2849101e008836f0106165c9b28ff32cde048a202c01101a24af400f832f2509100e2d584ac87d700449df43c18f1a1e82144c01100d60a22153c0110b2e61140c48289a4be06aa136c85b223500767f79093054e41aa00bc26d30a50046008892b002210144988017003a0fac0eb89b30bf618042fa85ff29da0a2492388d9111a0b641c48927094207444ab956d01b25b940b4839f2ea22572144c5fb0c0217d42ff94ed124e128420383c1285e16240e8828912c10f0646988fb0782075c4b043c1924e12842c985111e0e4eac35f864319790076202893105b217ec30085f50bfe53b40088927283212844ea896b06c60f04b4f89e5003a05044e48f511e7e164c288879527550f06493941913aa17ec30085f50bfe53b42218403284227cc35986971e121e2c823401d92d6100cb4f89e508163c6a008c4051262249ca0c84430942100c00894431a320f044f689c913aa279416c801d162d0f061e0978f088624d41e0978f124e506425080110806510c68c85dd29e6101449882d9003a0f3c37684fb0a022712376c1d120c20ea44be401d880a24c416c83c12f1e12842ee94f3003a133c1e78850803b0f04bc784a10bba53cc20283cf0bea1804201944307821d84a70978f0eda007425085dd29e60bfc20287e7171655140be98328783249c25085dd29e610144988017088617fc2fd86ed1d260f5c1e0880b076224d416c941c926b07444c543c18712110c4f689f5078226ba202c927283212842ee8011080e0074202951f1abe4dec26e8a4d0d7e137c49a816f29e655444cc8951132627d24a8c9511366202c3fa81d112aa25f42c38767075a494a4a8c92728323e544ea4935924e357c00b9419088612842ee84030bfe18042fa86b3100252543da898d29f21d8400d8403094217744938d5f0c0217fc3da898d29f2110ca4a84072a3e0e2449583e307d624d44e489f513ca3bfc4f9493583ae257c4ba87eb12e50fae49394191269006e7848dff1075005e00b892708865064be44017924e1284203801b03a2075c00b851129fa0a2693d89568037249c4a89419088627b44ea869713e5005e4938951283207440eb8955002e24ac4b2869712e5005e1448927035204f4a0c8011003a006c00b955107d658ccb9489832602261a4aac92709422604bd7896092a3252c144c92712a206a414480110bfe007400d85f52b7e0904091937b04d1252e4a583ed07e643624a8c0110bea07ca4a5d05707d2411a49ad27f13a924ae221896d13d90fae49394190886100c2ff86010bf617d4a76885b13ae272c4f383ef07d6310a221c927080a1284b2793991d264e2422189c903a22602221c4050942249cb2793991d26110c4fa880b83a2263a221c935080a1284493964f12620ec4221880b080a1284b2793991d2650647ca480b926a101425089272c9e24c41d884430fea161c8c786bf27323a4c2ee89b309ea074492989570ece53cc4be47cf8b0e50b2221c5d9080a1284493964f1262463c35f93991d26144c2ee8403003a006c2fd801712d62624a799443283224ac4d7897904360f5c4f289d502b21f3c294840b0b0624847e89141101607dc22194c91c9124d620284a1124e593c9cc8e9313b924ae3d489f2924f24d4495892703b225aa49ac92b03a6252a136c26d2d0a3aba495c93512a22554495495192a224d6201944309421774a79978f126a26740ec8993935e264c4f2499d83b227d24c9c54f13e509d613a8289036525560ec898892a3478c4c943f187e2216a49ac19912aa25442a789349333004400e8d2326a5265e18583ed209526464c8902b07da425a4c8c3f307d240b24bcc9af0ece27d2428c5fb002e086c49885ff003609a45c587dd9fce3e7c1518f0a88a352ac1d783b1177108ce1d283a3172d06ce22887dd133a16042e181b310a20764529899104664bb41e58a4706ae2924178838b13420e743ac8c4d06351f760d9823315a62642119c1b308a2293c0ec8a18836708cc3ee845103a20e740d947dd88a2469c96c823388a226842e38233133a1d640eb81d112f2265c3ee8abb03364b2c5748999027a4b54577839d15d64fc4b8385a909c63c7a4ccc35708a2075c2a08aea8fbb11440e889a1133a1d644cb87dd04660e745bd87ab189a5c323eec59508a2075c0e8897902ba1f7495a4997933a268422881d703a208cc4d18b7d15da26649a9977b01b2265c61149a3933a26843ac845103ae074411989cf13462aec96b8aee934708cc4d0899d0eb211444e781d113464b5c2e9845103a226843ac8233073a2dec6cc90fb2656244a4d1c45104662dfc9a980d9132e30924bcc85108a208cc4d18afb17125dec95a8c3d139e30d20d9d393036625e4bbc499583665de24acc5d111fa4792428c851133a11440eb81d903a225644ff899492b321444ce895910a22674a21816108062bc4a248a1895e321444ce8ad38ba20e74845499596f22ba44ca980d148d27fe428899d13420e0c48d890b15a625664ac8abb13fe0e745794ad388a2171c428899d2a421d4490a499798565c1a4c8c45103ae07644ff4851949e1f1422881d703b221445bd899715d629249409361245921461d387ad08a207640eb8a4f0466264455d89ff1342153c87d8ae910a2))) (q (ReplayFast.packedGroup 6 0xed48da81bf042a05e4091858b010e337210acd1d08be2abc65f88c716ae26c40e58be7185234440cd92bb236a051c68f8d030b1e1fa42ef8c0f06e20854c3f96f0918f117c5578d1d072e32fc3d587e90b2e1dec4d884b706ae0e341788be7032e0e1443e888110da20f4b7d80b9024601ac03b96031a221d6418c44b7933a30aa22fccbf028e347c3b687e90bbe03dc0e78be703a62d5c2cb976125da05744ad83cb13620d5c1788493042a61fc6a88f990afa5bf417d97110f36003c22f88c689270dbcc08902a871b0e8465f42dd83964b2c5f341478f8a32fca4a8801074e0b745ab81471b4a368c9768be7255226c40b0985d0ee20db495785d113ba510c1a884b7029e115c249414785ba2d5c3e28801071a2dc43e493531a220f440a392ee871b0e346118aae871b0b745ab87c510020e341e9877b82c25e5c1b6922d25321dea1c6c2dd16ae1f14400819b0f924c7216eccbf0f8a525468e81cb24c650345f389b1033605a45c9824d876a4aea0f5c24d05ba0e34ae682dd04d607ac16e81612f2e428a1c6d51d17cd07ae1b681ea85bb0b7465f42df875a4fd216ec5e305ba2f9c0cd89b1049a09ac1c6885b05be340c68f93cd15e64ac467a8d11123617244858d1d188e3c3216fc38d17c2178c42d82dd17ce09341ae901105be41721cec2fd2dfa4ada16ed5cd214609ac16e8cf5073a260216ec9b1197e0eac1ca824d080e303c61282dd1112242cab78d1c984b0e542f1885a9847073c5f34be197262d5a126ccbf071a31d41d1826b2bce0e74126885b07f60d5c4d88cbf04d6579c63a83951a3a0e743d5885b049a0fecc02835506c6303c5ab920d245a4a745daccdd027a22e4688424d872a09ac1ce885b197e34743d58c75110e222443c890b049a4f6c0ca93cd19e92e4e0e98aae96e3347c3e489b10a9e34723e4c1932e064aba1d9c5cb0eb20ecc3d496c086bb20043e48be71726309440087c916e21fa45f68b930b2e309c5f3835d17c2174439e8919145e308a1aecbed072e26c41ae8759176a5d9c87d890f10da0c62613cbe70b8e0f2490f922d242e2dc409e814d05de0d841cb929117c12e4e40087c917da2f9c3f48b93245a04f40a68be128162ed25c9c8010f922e4c5f38bed0fd226c41d48c2703b228a49b28b7103ee0d741cb9805110e21ccbb38326984f2f9c09e814d17c20e5c1ab875928765eca3e4c76d0b2e177c0cd92cb25da05749a9976113621f54613814b028a26748da8c2f2f1a4d2c3e48c311a62349c6b3810d05e229fa618c57d2d9613441f581a72e1130be2cb8c2702964d4c0a28b7f236a26740a689b106ae05740c08043131a028c61794d10a4a5acc9888225213a361487782f112d232d41cb90d4985f1f240478d6925820f02613d35302ba066c91881ab03161e2c1b785a70ba615f46138c2b93ce0682613c7c9184e00c44634c2788661174b8a822520fe3d1c17d830d206130962038c2383b228a260fc7a9072e5b1205fc4e7017e1564c0b4c1b84f63bb202eca0515ae017458e4841901a21025f8c85b22752f3e346860297731dc4481835097131ea43d68cc080230044c074995802226524acc01112b12bce0088af2882f004420b4b85802255da5c0c0112fa92dfe008942a834300440d04b7d802234025bdc011190517b600885ec914f0044453441980221062551c01115452de60088cfa935300444d44b6b80222daa5bbc01128652d960088e84962f00447054afb8022612a57ac011312d2bc60088d1a95df00445b241478022051a576c01118bd2bae008966495d300446654ad3802249c255dc01123e11dde0088776953f00449454a938022501a42cc01110b11f9600887e494a70044bbe4a4f80224db2526c01119192926008977a948f004497f4a2f80225de250cc0112f1527fe008978893eb004495146c780221b1a4f9c011153d27b600896de93cf004495a49e580225a0a330c0110cc12776008944893af0044b5649d580224a5a4e5c011270127260089408938b0044aca49b380224d1a32bc0110cad26be00895569207004448147bb80221eea4d3c011281d268e00892bc88fb004423e49a1802228ba334c0110cd126760089360933300449ca499380224ba24c7c01125292636008924291fb004447e48f5802223d24c5c01125112626008927c930f00446fa4983802246ba301c0110c05007e008801e930306a4ade90de92fb19449f64979a106415413f8ea8827700440c0813a92eb0d84bcf4973888219ca4b6c99b069d25ae672818f02b6058472549658b2e1e82129cf3304a625724b0c01118a1257e96396ec84a70c4c186825292bb3ce44e044f1979e13c24abc1711cf105ce0b981771b8125562fe8cfc92a325444aa90a1061a441a4aac95106260c148644935926a3e2a4a8cf891eaa0c1c7af4935860a432a3f8d6930fe124c62d285b1035513c65f6869b17a1094ea1e902a844b24c4129822509ce13c467a4225844a24c6a96893109de13cc54b4931aa5a2a4c495c50719cd094e682825309fa33a2493d2851a45234e017966890a34cdc25848318022328a405c76d0ee20f421dac0112382496caab41798246015c0bc883110e621e4c2383b48ddb5514b2346b38eb2273a300d521033117fe16c83b12572269a2fdc357185d17d63a896d08bc709ac1ce4589872e) (q (ReplayFast.packedGroup 6 0x12445ae90932302409c7799411000645f441086a723ea5f0c7ef4b5d8ba6066c0d58035035e2d441408b2501ae5f9c77c8b4901a252545ae8b5e964b2c9458b4b5d8ba6066c0d5813d2382213485e80cb16ba26bc6344b5f825a5c0cb7f4b5d8b02137c9e0944a96a3174c0cd85e3035d2d260688800967f59b425a46fd9d36423413b8eac88d31bf4234870f22dd2cce56982aa964b068cb4340d18a3203440944acd8cda1ce23b7c6190e7103462e9876f01a21d0c31f40d18ede03440078acd0a320e342584acd8c3e07bc13340d18ede032c0688519003e00e431f849309611dbe59280d901ae032c28c866d2dc61ce43ff8acd0dea18e43b793790b662ccc1bd84b0966718fc0f18fcb16c92b3606580d10d161a245664b2584ce14646fc89bc959b17849ec801f007212ba4d4c60b089648ea32bceb91d020c3477a46379ea240ec1869094814f178c00885d1033606ac1da81bf238226bcb6b84852592511c2b4857b02d218dc05380a90bc2551c28d825b13520a1409187d50fb650fc32b8736814f146c0538123287e071412293b526ce1e8c1e8872d059518de00885d1033606ac1da81bf025112160cd91c10a32174c96a8485135e121cb0e448583364b5452485192dae17849eb962f025a035c01789a302a6291c2988acd0962545ca2984850e721cfc3ec86f50bde18dc22c8426959b178c1334a1199662f3467c81cb2552324c9168b3c939f2bdc1bd92768d5b051c62f8b25042a051cb7085d3167e17445a885a916ba320c56687592e0e273c63a8c7b262a2cca10ac14718be2d7459287ab0d5a28440a382152dc2320c566819b23824f3496a8285027a50e400883b5135e06fcb434a1196922d7c0a382152dc22d746418acd0336177c0d58b25027a1eaca1c858f31090856508821518bd2c2615592ce842b5b845ae8c83159a066c5a48b5f0bbe470468192cb25aa2c244d8813d164a1eac1ab82f128721db42c783b5135e085424398132a8e150c3d887b310612846b708b5d19062b340cd8b4916be2cfc0ec8a111a064b2c58489b103562c9409e87ab236a50e41ab82f10022163c1da876d037e08548658eb92fbe126c24e90bf2176440409146ad8bc62d245af8c83159a32d41e686ad033632349e686b92b86415a65acc8d19062b345a48b5f25965e544d88b250d72570c1d09114994707640a34c8d872e2d725a4cb49159a320e0e8814696932c943bdc1470fea066c3bd81c102aa05a44d887672562247443b91948ef71dec59f81470fea0e9c3d68c831692251c58480d718bd320e0a380d918bd31d6a1a80d918f51fc62989715099a2d923bdc14703361fc44d8877b0fea1eb41c592d5027a5a845ae47f18fea1f1419087672562247443b87f098bf076450847f1a32a07640aa89b514211dee0a387f116a207441ae81d90ef606623f8c7f1029a48b23f8c7c516ba1fc43d481d914221dc40e88acd0bc2066c0b4956d039246348dc82ab16922c241da839f017210ac905930298a3165c4b28e512691312e8da91d519e1311e0cd92eb26a60f4406e80e3131a23fa135c26b243126061358980836739bc0d94c45a75e06ca621ccef0365310613591b2987b4ce40d94417882e06ca61cd343036530d690781b2986309ac68b4c2fa39606ca615c26b188d2bb657681b2984f09acc174c2399da06ca607c26b2d350986135826097cf09acaba4be184d652fa5dac26b23f12e4e135965c96e309ac8fb463f8c7e06ca17ac26b05e92d5e13591ec95ef586c0d94aafae1e06ca463c26b2e011aeeb7a81b28d6309ac91e46af84d64c2a356c26b15ed1aae13595bc8d5309aca61458b84d651ba249c26b286d117e135923e87b309ac8c4438d84d6476216ec6ab03650a1e14381b283c7078c0d941f384d607ca142c28503650a0e14181b285030a040d9425d84ba06ca12dc25b0365097e12f81b283db09ac0f641ef84d607ba154c6a90365099e35781b2849b09ac35d424784d6099a0f5c6b1036507960f281b283d31ab40d9417983d206ca0abd2513121051e0a38d1f03d6055c5f38d032ec22f820abc179136232fc1788d1d0f560e341ab8157072e065c0e5838516ae21f443c886d121243ec6889565063107ae0f581471a3e1db463a81791362055c68e85df197e091c5f3819b23720aa45ab940d0b1e0aac02782dd049a256a16ed1b9017234743d5817913620e341ab8157072e0fec67988871112166c528890b1a0a49849c88751135e4792154cd1d02ae05e44d881eb197e091c5f3819b03860bc40a38d1f0eda0d5c2cb835d096e5a5c4ad83d9092661fc7d442478f56073c0cb81cb155e33cc5ab97972bc907ae0bc89b102ae347465f88d70f5607ac5f383cf032e072c4c28cf316ae0dbcaf241eb83d605e44d88cbf05e231d41ab81571a3a051c68f815d16ae50345c9821582ba066c46b85df00221f643ea81bf2a8e56cc15481c5838a0dc20f5c179136232fc17888d7071a0d5c0ab81eb216e429494383cf16ae0dc40df8f1303a62abc091823b048e40ec7d891b7218905e665f8d1d0f56055c1cb817917ce073c0e58aaf16ae05841b6922d13ba4a645da4179828e4b2c68f4157828e347c4638b5705ba231c5ab836308be2abc68e8397197e051c68f89b102ae0e3461482f11a22072c5f3819b1a06004495d8c75027a) (ReplayFast.packedGroup 6 0x2a54a43816106da1dc41a88597074a0844102820f0c7a409467892af18965dbca4a875f031e25ac2e8814f1b4a1dfa31ec20f02c20db43b88351040a2a5440085df0c79083e0b0836d0ee20d44102820f0bc62a5452d922d032626348ea8c3d25c65ce2385cf4125a91bb619982ca8dbb0e24ad346658ea21d64a908c988ab3073c53743ab83a2056464083ab071233042ac8cc30fde0db4916929d027a0ecc65c455987560564640836d253a0eac2ac866502b232041b685970ef2177c0b08193245a1b748ea834f1512480ca9391c48dbb056464083ab06da165c0b08cf112ca073c53e9797308a02f431e834e8ccb0eac0ac8c810ef2177c90f83c9204a485c31ed48706da165c0b08193245a4754adc85a192ca17cc64d455982b2320415f83aa878b06d46e7838903962d3c5838b59039e1d642e587a9141e484c91b8909122624542a89251117a22341e28537300a2d1c57089cf260e30ea1dbc1592bad0eae0e895d482b307440ac41f58eda591c3d888f50b565f7c3bb83cf050e27b20c3c601140905660da81592ffe061c0cb82f102b20d5c1d5838903ea051c0e58b590f561fe41c28cf310fa220443c82e710da20f44848ae12df64f7c05c8b3d0246174c4e481ab059f04f418b41f58bc6061c0cb82f102b20b3c1ab83ab064206d41c4876d0ffe591c3d387b1070a23d443e8881283e21dc41e832703965bec0fa80c101721b749f082850595061eaea8159859e06d40ac818719821fe40a396c70fd20c843b696470b561ec42cb82fd2dd627d20c3c1590fd20b3c1ab83ab064206d41c482f1032e061c3d583b70ff20fe41c28763028e21f4440964710da20f4b7d80b90ab22aac41988ea8ab3591c3d882fd0dda048c0c0902a830f061c60881b50ab254ca0c3c1590fd20b3c0da863d030e54845268b2526bd061e0da82cf02b21fa431e82f107560c842cb86652dfa1c2c1fc8597059e1db417881590fd2177c1ab81cf1562359c81585a10fbe1ba4162921b030e048a385c76d0fd24f1c54f814728a2185485a870b216518f610e82f1064231dc1e7863d1f5919962cb821d02b21fa41678321113e19940e783f68ccb165c44f876d0f365bb42d087df0cca36a22d0c5ab0b7a5514229d763028a06044504159859e178c0ac83ab036a0e242d082f1032e073c22989f113de2ac42cb8a111a26156460887e518ee21d48ca87690eca200c3a8875b0f5e221c4d28147113f1b744ff47af832e03cc43c96fb07020e1404e87af11c1200e2f18453036a16841ab83ab039e2ac42ac8c1105e20b3c5088d130712200c444886b0631200e1ab8389134a051c18c8c3527e621bc67b880319bd21d6178838910ea21cc43d8887070a26943d396ab028d1f961ab83892e9d156619084072f2e0dbc1e787e488a70d5c1d585a1032e0bc40da83890f560edc67983850aa2156443e888110f221b444f8877107a242419396fb21f602e414b83190ea22aaca90812918de048c26f840700ae02146068cd90446114a2d0c5e3059e0d5c1d58321036a073c53e8c6d1966168461a81468b4306d419083ab06ae0b3c66081cf14fa31b46598a111972172c3ac8159071231d460089a5110e2224079890b0f7a32342d0813d03724b5405c819d033e263c0914c8d911221ac3ac8389063d31d6203836f18b60f3c16c903e98db33045088cb90eb20e24636813d18ea051c34b8c692aba300416c840718b531d63b683890ffe4fccb238cab0f4e22e2636c76d19820e249b28c0118d2051c3ff86ec98d30b9cbaf4a118eda54842e8814d13ba0a9caa2878b0fbe293426242cf86ae06d41c482cf199e0744660854f039e072c65c8a7d164654840a689cb0ea2162450842cf8bc60d5c1d58321036a0e240e88cc31a420bc40cb87ab076e072c1c287630ab2073c5ad887d10fe220443c8ab310ee22bc41e8909064e5bec0fa80b918d21fa4a4a936f025230d4289987109be33e468495f9059d31a687d8d15024601dc51746658b2e02143329711310d2aaebff87510eb2469253dc88d2ea51f9646b8984859f0f4c16744598c425accb6c84588a5b17bc53d42bf8ffe5b1c3b685df0b2e4094555816106da4abc67887e50d9e277429682be8f6f172c909455fa6e2240445587b70abd173e2cb836d245a064ca9381450b9d317e4c681aa8d8f1b6c363941e964b0534aa2483182a214ac4d78b17009e2d920e2d2ef02a24b2c2c7876d238200441da89af0af206fc62f8831038a2c9409181291922147404381f090634bbc00891c1135e0ed42bc81bf18be178c965858f0eda1744295819b0bc20a14ad98cc91692097c09181292a8e5f7c3d888310a86604c28e89d7010e084c5514c5f8ba214ac2f098252a8660647904b5f9a46202a5aed5650331202e2bd880b23192d460a88f7c8fcb1de42ef81612d8e165c1b687e50ffe27a49b386cf19e2495c296933330c92d263ea92be81f360ac73880f91d4d091e34682469493075c356421596920344a4a80f70bc212442e9819b238206bc0d580352fce3be45a88281164a032c06b801f0de214c410a8c6d212646048138ef30006208441491f510265f0c2f48fdf28221a9c8be42158ba629240688b5d028e075c10a4b5da382174c0cd81ab006a06bc5a88281164a032c00f853101a25f9c77c80d70de22d24a4a80f70bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4a20fcab114fa283c5378ab30fde498a203c19b080d105e6408b1513b63262203d35301c6037462f43c5878a141c2818bc2878b287c2808a28870b01a41c2850709de288a1ddc06916dd0ede5078ab10757276c53e43879a0e32dc67f89db168d0e161a084f3047d0d660348359028e2f0c2748bd886b30d641a084eb17810d6628084ef17790d4603495da868301a45eb428580d22f3211fc069144d05ae50381d9166105960a381cd0d59056656481d717bd03060ec8a1c817740f45d9406983a2072c05d81b52ffe01a40a380bb16b21fe41d587ab02b21dc40cb83a5071205ac5a785290eb2172c87d88831212245417780f310f24e2c446838708fe092c11f80c1069e05540b281b901720a141fd82e702462b8454989c901510a161c48361060a2b84b208123010e4f42060c7f9075643ec48a888d121203cc1c483a5032e1d642e588830f56056405d828507f60d841828ae12c8208142a993d103724c1c060428585b20b9caef8b06847f0e241aa836b2bda0fea0b5c3ab01762d64034814702b21dc40cb83a5047e05ac2ee812d0246143405c84cd167a0aaca8a81552b1d05ae05d8b4702d608fc2c78069025a048c26f80b9050a2c1c06689af257653dc4c1841b083e1472142c0bb168e163c2958069028e2d643fc83ab0f56178c0ac8771074a0b649478b3d082e2cc421683bb102a4c0c0aa86430c8a2d6c57085df06d64fa4124416b847e01a40a381590ee202ec0b5812301a6013c58382ab05b21b14bfa8d6e847f163c2958069028e02ec5ac87f902b21dc411f806d121a2b842ef82e7100235d211fc5d10b1e24641d585e301762d643d58069028e065c1d28389130606ac4d7823f0682550c1258285070e58b443c94af16790d062e883ab0bc6163c48c8983035626bc11f80bb16b21eac0348147032e0e941c48b4702520d0420b96871662092c12d8387160e21fc4578cb08683051c3fc8389167a1474043846515c250841b0875118d108fe2c78069028e02ec5ac87f90bc6056405c8121019e27145a38b07251e0b6459e841726222cc493a8543102a0dac3218e5080d3178c0ac8771017606d40e5951b047e14ac2e8858f068201a45a385dd0a2604b40948919121a033c4538157935e597a034c0bb03962d641d585e3036a546c11f8341167a163c2e883a5032e05643d580692f562d6c0ab875124e631243a143418ba2099cb178cbb185e47cc02189af0355055e3d585cd02ae2424b00423f839602ec1d583a5032e05642f181b52a362d643d580692f562d6c1c48b4f078a14a43ac85cb21f648dc484855d01e649449c581b90f9611fc25e406996b2176c1c489e90ffe083c5a380c1047e2d3c29487590b9601a441c88ab0372154c2ad82bf167a175c24088b51212130429b84970f810afe6118cba80d3172c3ac83891216230403487c108fe3cac59e423f8ffe1dc42e8858f15f208fc3cd8289950a5baa11fc58f0ba25f2a107c7ff0d8d063e19789f482b30edc05dc15901761564107814702b202ec0c79521193214a41d583a50712327cabd87ab0cca172c87d890912264e2c45e847f047e22e41d9853d19163284204876d138e5d5c649987b18d22ff211fc1590176063ca908c99193e0eac107957b21f624544468389074a065c33285cb1106051c09e830526ca57ac1fd420f831e548410785d30a325a2465d93f32c5e028c035898d16f5083e0ac80bb031e548464c820f0eb2327a107c1590176063ca908c9919261724107923927e613e2107c90f10fa063c05d85970756065c1d281590712327c3d587bd070a329417789f4831f02ec1d58159036a0e243a8818f0f021e2c11f820f057e05fc0c0808500d601dc4ee828913aa322c64c85ab0b82324c61b9647193e48e465287ab25f50afe05d83ab032e0e940ac85db041e327c0968cbb0f564fcc6498c8b0a26173464b842d0aad083e05d8159028e55ec0ac80bb193e063c1aa83ab074a0e240ac80bb06de2ff417383fb1112242c3a88c6921f6324c4e58c98831f02ec0ac81b5041e18543c3818f10b20f3c0e78a6f080e4c7a0c7c0bb02b215640da80bb07560f4c0ac8ca1031e083c3c38597074a0644bce81890aea069c0d2814b2b0a101c336865b18a6051c36187f32d22455211fc0bb02b21562107c0bb02b2156411f820f028e02ec0ac80850106322cc3d8bfd0c8a0b9c822423f81760eac0ac8389039e29bcb33939d269e062464c9153027a1fa464f87ab1172322cb1d8dbe8423043c73d420f8b2e4d9c0c78159017632841c49667269e062464c9153027a1fa41d98c9e831f02ec0ac81cf14de020c98f40bb817628941b6877112ca5c0c0c940bb83260db43b880bb2e0625920a7c72f100102ee1b681930176053c1e48161036a1dc4a6e878c829f02ec0c9836d02c21dc42cb81b507aa177c0a7834f008e063c05e9865042e39442f796d8831f064c0b0877106da08dc1a7414f817606d41ea85df03261dc42cb9487068224340a7807d0112063c8d08301003e17e421f848b12d248b20a7c2bf0bbe064c1b681610ee2053c0c7c1452459053ea43859723a60c042d096ec8177064c1b681610ee2165c1d583a5036a2a541a89487029e173c023818f1cb60d646c194fb06c2350405d8a3e831f05841b6877106a2064c54a8597047e2894728414f8756) (ReplayFast.packedGroup 6 0x4aec0cc44818ee208fc2b58169237202e40cd985f14ba178453e83a715621ea41c4813d034e307c0cc858f055605340a88149106210ac5078b7f01460d8c55085ff28c61b249818147123e137c457961d098e120454b456b8fea40321ffc3ff03a225221ffc9371292253c3fd85c70caa24941ff88ab12164984200d0fb16b90ffe2da8953129e15ac49f894912520ffc200935301724bc4a3084c7127a24ec3649627125e0664a8e854f126516d64a4894f0ff615ac49f892903360ffc2008655124a4d4c05c89370b6a4bc4a30893d1276174cb1393eb0355196609e940a8b6b16d44a68949126e253c3fd85c70ad624fc45588a912162334930944f0ea24b3449d45b5929224a432a8925259624ccbb0892f26a602e4976839f129e1fec2b5893f0802517c16c8a7b116515ae4a489290ad616d44a4819b0fa224bc976815d267a15849c8839f126e2634499838b200a0d5c178836f125a07dc1938873110e60143fd894e8cab075c4a4456b925225242b585b583ae24922b5d2ed26a6158407483d08ac305a499e922d27222632297c52b0a6256a223acb5303ae344a0d8c1b10a5611d41bd85a7050e4f143a180390c4a16dc29785310ada15843b087a106de46ea23ac1b10a564d542db93cc82070a447c68103007a52f442a41b18b6a06c4018856b0d6226f44e38a110cd211d469683131a7915ae2da84410a5e14c42b58c05050e0a0444883010926196432a895d8c1e127460b40a98152007a2b5c5b526a106c62b0856b08f206c43388b708cd328446a483131b6911d634a827d142235141898d708363169c2db85b5036215842b584790c321104297852b0a620a1c14083010ec2224423a80f709261954307865901364e1232ccd2d1a7a0c3469946559a9236d41868d78892736ac6a3830d1aed11d62b0856b08f211d430c85a70b6e16d40d88287050219544488493088214bc291865929b24f9c4cc9495100234fc6b98dad1b6e377404d86b68cab1cac32a94d88b6b16d42d9852b0a6215ac2d38561006a054c33484792f0e2792334c5310a5600d40a9856d2e0602240c0878d12c9124e33485b30ad6169c2b084b5137a124c0188c688cd316dc2d985a7096a0a1c14182dd27fa00d42db93fd0a5e14ac298856b0ac230e40a98669232107760ee81df03c23e42129c2531e662574658826f20720c148254cb184a63b0c12989c1060a3ada192ce971daa3a241928eb49937216c89f4c91a31a15e40cd85d309064bdc3e98e7e991b26342cb8ff298eb4fdc5bf847c98db46b44c64c698ce211e262fc4df044a468c30e46c189e613bc3608ab298a710bc0f74c4b920e022a61ec1a9279a00bc4c149bb8ba62ed2126c6870c3e09323bac06528b63aba368c6ab035119863fa89ba88331b44295858d2af259ac3ba84190cc24d62470c7b311c130d6bb8983e90a3174c42845ff8fde17fa4aac5f112a926a601389a889c31384c164c23810a58ea36bc2970dad09ae2f18286836709ac14040e181c206ca5fdc5d121152f663958d388d5f1abc1434bcf80ee01ac5dac983035d279e3a486028343279c4ce923102ba46345c0832f034110c60c08430903309c440c40c5844603122a0c3570a810ec61d89816972f1ea41cb96c296f7066cbb593d7162d1b9e00386e71b8d2dae3558274967347ec31f4b2584ce12c2252c4a51d5a047c77444a5822a044c83f446180860faa082d1a3265e136a07cc0f9000e04142528dd481f303e42304aab9d7a38b4871950321c12a265da828294b73b9c13d8ea68edf187c3b74a4f807e4824b2b4a258a3a11a2511c36306ae0e245898b1b162a2c642e1950928b9223e75c83051d01192ea7c96a880c7223c42588c910922074315803f0c16112ca33864b0156018a2b3c5672d19284669a98351b0d1296c1584a493ff280c50a854f142527c609197fe93df18bc5e749c78482309a4b5c77112c901ee0d281692a3a0704ad9807b12d124362c5812891d75e64113448d891a180a470c5df23624d7a460c8c111c2411c81a83051e95238647088eb060a3d3437c8f4891d7411437c904891c340dc37c90329183230437f870f1f06430c18290fe918343f446083051f021c147c348c1a1821c1486348a78dfe1c3c80e489fa16e3ddc18290ec910348847a1487f86de259243ed18d10eb05a446b46498f3a19243cd42a5a1223fb41528fa6882f105c64f486d867a5b2241ed47b1ca120e657f81d718b520ce5758b6a902b11143058d4290230a345fd43a9821e02b2085c3a91949041608580ff1b8903e608280f888c339c408e8460900701a450b47f38b4a15f23e0c1d70f822cac2748b388f8313d42718b2c8f7b11441d383a300d22e5a19dd5fb06751ebe0cd81c70afa1344ad189890c722dda3d3d3b71bdd1dfe1fd877994a2221a3b4c1d715611d960868e1e8eb7147452781228e97524c1ea8da48ddb4c5c02480450555155e38485568d8f29240a346c38e9656e2332d2cb0c7b04b4bff461580565d7440845db9b761c146d945d7a3ea473a2e7c57d0a62348a2e4d5450fbd168637682cc8ab3142c2754557822651d229ec1292ffd05960b295da8a531e2c3c8957c8a0f01a425e8ac11592140e5679707159513e625e8ac115922b3ca058aca89d70eec0348b7316da5c1c5b444bd83ae51145f444978ef2)) (q (ReplayFast.packedGroup 6 0x16d2163c2c708ff08d4b2a42c7850e11fc3c7878b098e595431187cd292a27b43ae93d7259e0b1a3e6d3e106a10b1e143847f0f1e1e2c1c483550ea204f41b592412d520c7c3a3886910de22a445e82c701721b04a4a8c590e7e1cdc36f93d309be1afc0768341255614649f292f513d51b069af82c530410b1e163812315ce0f4cb5583f6898f0a1c23f878f0f16188c01a8af5133e525439b89ed058a1d745bd447f834e1e3c3c587810f220e241aa8751027a178c1438623275a56fc01a831f06d60dbc434886f1152494446a894f0e2a2bd423f85430eba052441889ed1a46604c4a493bd2a0203cc54e447f806a267c1cf862315ea1784b6c81a5034e4f5c5bd96dd16ca02e407482c50b7e10ac39b847f12a6137c36084690f9a131c686495389820e1ca2e89cc929f5ffc450812d0292137c283494daa3a101c1b84949a68a12d4b3f84872c0925164818352927f165c1b793b0927b0e7c98d8b8a8617413c185902e927704644d449379db63b5c37c8ed892671e149a7407180e22632360c6c103b2074c0a384f3168d1b061df81d7028e2a84ae286c080e3057c038978c925f08dca5a492dae0a1cda494d6ef137524960d49555135d245e3a886329167052c916489790165dfa449c3891942326465298a1162922461c4836302820c5a445c0f30ad62adc0cc97071505195607b86548fa31e543cb96150e710f9644983e509ea28fa3dcc03131011dee9fc856717e60d4a3b1c897296d0f9660383e51805068e0d180dd038109ce6e382731c091c0e0ec866983ae073232ac1932ffd18062c795210bff1e6c6cd879c8beb432c1868f8a8bb33fdc79d830d205116d60798a2c8ad703cc559456183ae0efa113c8c9044d157630586090c0e459a2aac623153d05ce0b989571b8d1366b8193ad0f4512fe25f941128d21c0a25fc6fb2126423c8eb908888031ee471d405d8802017220fc397083d12061cb838b1959107e1c58b26880328d4aad8bfe877f0efc50a83b913b2283c1df8a1507721ab4bff897f079a282c4d08199140a13bc50987fb2e0d0efe1df8a1287871d643db43b994260ee450a83bf839a283a1dcd7ff2596280450283a32ffe066c509839714060bc41dc85e3050e283c2e387fb0fca27f41df86ad237e5d4c444888b12162354a0290fb2a2a491c3a8819924d228221dfc76d0bbe1ffc336873f0e6e137c36a97070332174447e8ff08773281450182f114260e5cbff83b9077e1ffc9bf43bf94260bc41cb91bf20590ee65098a05072e5bf48da96d1141e216c0cc93752e0e1ffc9ff943486574b2cbff42df8b1e2c5c5af8830839b0e5c0e682df03a227ec0cd80f30f8a27fc72b819885bf07440e689fb033603cc16f93cd14110b7e07981cd2b8e07444fd951d140205a48dc8771033615ac3308a0b27220394bbf8a071dfe06642e889af035907360e687a90ad60e5c2b041cd83a2171c0e68a1b0706246c4858187242907360798bfb03321604976839f02ba17842e387a90ad60e5c0c3854f09da464c91b85a70ba6165c489876314d223542be94312b2255c42198a6a837316dc4838982830f1d443ac860081e7107c1c4856b0bb212040c387ad05be0efc0cb839314e6171c0e68a030656242448980f324a2235497e87cb0aba15442aa86bf0372512c46180b90976137c23f84d914d50b7e24082df077217d450143b989020b7c50d83b9170e06621dcc41f0ad60b7c2408a73030e171c195891311aa286c976839f1212494497e85512896137c3d687cb122a223445e935302ba0e243e287592d4214dc09e840924ca178c1e8835501d20fec53587092b2226c45928a6885bf061c1c4856b24c64ac41c9891b0b36242c16f89fb14560cae1c4840128090b7e2f181870ad64ac449088d5123a21dc48d890b07120e4c2cf859b07720bc43b387ad0902107c3e2828705be0574976935307a20a2c07180dd131a49941aa832b0aa6245c26f83c3222e12fca278ab5151e19ac8b843c38712501487d85b485bf061c2b592b1123a21dc48d890b07120e4c2cd82f124c612043e28a1313fe0d5c16f8945280a06640aa8a010ea246e407180dd135e5b420c3c5f5140a061c2ff8a1c830f120453283c3030d17fe976839f030f2a042fa848114ca107c1c4856b26b6246c48591930ea21d640c345f583ae107a240c41f090217d40eb8a048beb120420f83890ad62a043d485608b6b17d40cc4481883e075c2da848102d246341cf951d0ad60e2420f87ad0ac2178c1438a010bfe066487d97071212245426f9251111a1f2c9d498050d7e19543bd45ff8ad60e2420f87ad090216d42b0951d140205a48c6839f2372066c2f087710bc60a1c2e387c50a56174415584d10bfe1d44ad19261246e46c44848913122a154492888d5111a4ea4a2598050ef6137c32acacd13f917fea8e8a0102d246341cf91b9071215ac3e294212da2312401b814913fa2dfcc028a71141516d624087ad083e0e242b5806903ae27ec2b0c36d245a4a749ea448180d228ac1d387ad083e12040cc81d7083e15ac2f18a13050e165c1b6819326a654742b09231008602e45308aa5034e26344a386c901462a6cb5b975489034bbc20f814d1ed1107e55887c50ad60e2453e83a7090229bc20f87670a9e0e4c0cc859b1d825482240c23f0ad6066c240922d076e) (q (ReplayFast.packedGroup 6 0x1cd409b90052e061d0c0c98b25293e0f4c5554137826e06cc400878325c506ce09b97030ce21c9401a8189065625d209bc5e300b20a0414386550cca177c3a781370a5e00d439287930f0606443dd865b0f661a4ca9c92cf2fba054a09bc6650bc6016414387ff2da247ec09b81b30a4d04de09b8a048ccb178c3f4805910021cd433687250e8600d4a108b2513b2091c5028117146919562f187e900b254848fd865510021cd43368b250e4a28d401a89d9048e045c5024655ae06062431ec0590e9e5c0c0d281a7006a5e7439285358bbe1eec64687b32421140e9908aca899b14d40cc44a5ae0606221d1c06915950ca659183a3160d06ce2e994ea826f12c430e4059a90e01643c187930bbe0ca409b86310afa140c0d98137290e177cb81819313e218f417ec04f08b6133421f41b38a06521c3c9878300b2177c19481370afa18c43ca82fd236a0bec3a684a5002a28341e781b30d2208e433882cb087e036cbff45038f0e01640cd933f236a5b44bc28329026e07043c98795094a521c3c185df0afa013c31887ff0fd25c0c3488671087e55b4266861d14260ede1df833f8332075c1db4137826e235c19f91a1263512960c6816111ad0ca602c87d30fb2521c3ca87830bbe1e1cb818329026a46d40d38303006a25a40c9920702a6261ca10848726510ca62f182870f0e5b44138832907cb174c59f43298f2a5c0c02c87ff0fb2062443e83292ffe0d0eae9930886531e54b8180590f061f643c396d10312177c43e94870fd219c434883210652137c22d834307ca1fa403484bc87cb01a4560850314050ca60c4866484e328243a1414f930606aa02cc8010cda0c0c4008059029e0f4c3c3866d0cd61cd42f187e92da25c0c3a1865504e1053e0d988010e52053c16487870ca619b4166964b0cd61cd42f180590fd25c0c18187430caa5b44138cb25025a28d20a7c7950f0e053c09a91b52e0600d418181931892054a0a7c0590f7a0f540d9814f2da209c440086f70e5219ac33683e50e4a47ec00580bd0652129418989ff1d7a026c7fc44a59eea3cb473d8f731ede3cdc14c82f286530ca48a1914f202a0bcc76e43e5910240fa138ce9104e21bf41898f4284e3404c76c82711d2901663ca87830f261e1c2f087e92e06521c43a88010c6215f439a866d0cd61d0c392830328425ac40059005087e55b451a8943094a284c189805910761d6441f4059938601641f24a3581e615ac54e9877111528560cc81d91971284e08d8006942313440e04a0f82ba598230ac09b0c290cfe19f88d6941b1f9c98d8fb480c3008c0304a0b82c24d724e0c247050e25441408f33013619ec42b89c110a6282633891fa90af00ac42b49c1850e25441408f330cf6091c04d87430e4a008442988578c1e12748f74853a1e23d6c186909a84b319c43dd96bb2a721472058c28705025c0c12389511e66026c33d825910a6215442b91f523be206c8f48813138228246f18f611e7e008c08786a501623d6c248849b08c63d72504c28712a20a04799824701365c0c4ec8a09060e37841d4c023075128265068023021e02c4248849b093a32742318f7893830a04799824701360a1c4a897032daa00a44e089d906260c1471390b90456043c0ba874300c208e401f8fae9383091c014828712a20a04799809b2e062704506904b21e2043c05884910936118c64e49c18052026cb81830d20560ea4710431593b25d2a123c97f138106463c38355048e186439483150c5e1e4c3c3970306aa531c40087d30e9e180c4cc868b141225a42b781910a5d282614396d123f6094c28e8cd5140b0d5464e8313060e3d4a129c5d30969091e30c8c0f03e6094c00682469407280c5d090051625280e0c994ef1591280674f8e8f20963cfc8208615208d27fe7ac90e721d6438475e8615893a18523bdd6390ef631dc4ff8b0b03522674a5849ff8ef6075c63b477b85b258e40a3877b0d5a06a44ce90068ef70b643bd4185806a5e1c7f8879b030a054a49dc70f1275241e483827d04f2178c89d49079de209ec2f18ed284b7163c29594212da205440a488a126f6241c09489af1306119412d80e12d0e14724fec5d11396548cb098aa90e7927ee266845d0a3d27664ec8313060a40e24eccf4f060e3cf24bfc97f1d6e0c14761497f86260c34758488583ae15aa3bdc1d7028d05960b2878f0f161cdc162877b25b61e2c3c7877b0e6e56141b5836f0c4622143ae897f2ffd271e0a083be92ff4f8439b82c50e7e585c28c80d7084e02bca4f83f920bd1dee3c5878f0e6e0b0c15e82c50da61afc39f84df28521b649f080b90f021d44005800d0c464eb401c888513ce1d7413a8c590bc6078c3bd897f02ba4fe407686271976292c61b88b511524f941a0806930991dee1c4835506e20d4c3bd816927a203b465d8a4b2a920504034984d159525fe3c8836f275a59540c541658f16525436085ab0e8e25fc0b2836f2dd525fe52696a882cb1e2ca4a87c505161e3c5e5974706e20f3410e81648a5359541b7897f058e14a4bdd96aa8a5359541b7897f058e14a24bfc78b0b7a06749af8a4d2b5114a60d793cd0b5614a44bf82749377240c24b497f8f16608415d935e92af4554c4c906a92a7477c46542c7858e0dbcb2a42c7a75a0b1a0b2c4bf02c90b1e2f182c68f9b048c57384c780d2) (ReplayFast.packedGroup 6 0x2e8a203c76d00d20e242038a2726ca02141dd9545254e0b9c4d28c232eee0e7c5e684df0fce1a5c38e440780d20bacba983a117650e6e299859700d204f40a284070eb2172c1cd8453122622f44518bc1176615045d184a506da48348e991ad152a3aac255c3c92631114e87d8bb2873701a42c097b3281607643289239119e243ca2e942f073613bc1438baf143a3be45d6440780d20e245f48407178a114c1b685912a69114e0348be907122e9c0ec8a2b25a616445ed836f09de2dcca2e836991b222341b4440797d2170c3b69247119e2364328888d27a61d44252887f174e2dcc1b4cc351349049603482a70a6601fc2cb80590fd21ffc1b48407027a069c0a2814b0b9e16d42298be9178a4c045e885191e224dac4c7898d0b6616bc09289332d96294a229c3890eb2172c229858127a612ac3288bc70a6a233c4e7944f17b9114e3ac838908a5173e03483890b9e12943a881d917d2114e5e0858309562faa203c06908a6101c2da45cf80d2173c0ec8bea8b9f01a42a9854f03b22e8a2a9c1d917d1114e034922d094214d42298be9178a2e9c5e885810b860eb43b384f527f62eda29acbeb17de2f1c3598bd28943174c96a85bb2d11114e2e580690712153c1e18ba31736244c77f88d5173a513c4e78b9e86d31ffc03482a70a6601fc02c8369080e23dc2da440780d207649168be917d6153c5d143698ffe01a4153853300fe1fa409e93f30b6a07645f48beb17660e9c60f407f80b24bb40ae84530ffe01fc0d38407094253441b4407f8b2e0684916807e8943165c0d0935300b201fc252819323aa010c75582372949114e2cb81a125da0164400835d0fb2178c143845308d205742928527267a4e444c6978488a7057440085e3050e4bb43ec87d52ec21db42cb81a10bc20164a68846908a64774250818b2f0a26fc22e85230afa14c457744a183424d4c0cd81a702960604268970a88a70574a68878b263d0a9e2cb806900b21fa4229880106ba177c3b682a703364bb40ae935303422e1c7e797610faa178c14385350f1640149a581a7028a052c2508c6d08b2134457793872bc112863c590050bc60a1c2cb81a1170e066425084df0a0a4ceca83453583320e7c3b6887f142a076464c8c6f181a0bc43f244a1900205742f1828725da1f54bb08b870b2e06849a9819b0eda177c3c59005034e1f0ca7584d12cfe15f441d8d631a750a9e034845306ba200402c87e9054e12844fe8bdf0b8e14d42a987510f1616445df944d119e242c9308bb08aa7016403489fd17be14d43f484a5067e2e845b682e70b9e154ca2545cf80d2236444685ce8aa701a42a985cfaea60e845d845538aa2154c034888710e646545d845358a0213bc5df92d317a9128622995311002177c2cb852b2a4205342e8873d094224640a742a780d20a9a229c06908a614d4153cbe317d254840a685d10f160a9ca9b453588a6165c0d08b870332076468944538ffe016422985350c7a01fe9a9815d25da17843ff859700b2178c1e8828701ba45c407180e9131a40140c597850f0a147c4fd807f0b9d18f65c3935302ba066c2f08597094a1dc4c2f922d2dba069c2688c050af914d6229953109d305342e8944319a200e49ab853488a71ffc02c87e913fa165c0d0806917ca1ea45ef85c707122ec49f98bbf0b0e18f41b7836d16da2e8474183932db62e3c0ca84e909ea46ac2298bc88c7b01a42cb81a1176218f41e98ba1130a5bf4628463d8b2e12940c995270f191646042937d25324b9c2c845e9a7a656bc09e84092b91114e2e9845325a916460be93f90f4a477229ac98325750da62cb83d1094a0db491691d5235a4c64755404982c214ac0a685d128864a742c889dd13a2558c1b4818b0092623a275d20504d102d605a85e881633b0c80080b121e112961b6896a882741a4186902e8687020c613423faa625c8411f930100d2287a19fc083126621fa18ac10d022a001a16dc027089600fc904820284e31c148a64259877601a455c424780d22dd45b441919e963d1473a8f31016319ec09b40598f0e1e542f180b10c320a1c02c9703050204b439a88010bbe1d3c12386710472078c32d87bb131209640c887d9310e1a2c1a1834913462e2c2e984b51b0247ec4b496d0848f178c0589703025a1cd440084df05021e1c3ca827101ee0a1c02c87e90e861c94b9f9421001600844a88315048e3ccc04d80ad104247d4a59828b017a0b6c4ba8361266a13aa16dc67b0136214c01580ad104a208441491df23ea204cbe186a51f7909c63ca80b104e21e4c16d81a726c61c9216dc0b1308a5c0c0588271130606ac02c812d2f3a1cd440087250f0e1d3c29a42718296606a0d9c5d1145e164448c966681631e1c3ca80b0826f183c24e86a1016b47ac00140b1826e02c422086712e7e479c2f1828700b2254414082711e66091c4ae8852816302c425280b10c7a06ca058c0b1034e06940d9879300b21d3c2ef81370bc60a1c3f49703050200d429789430e4a0efc3dd87b323621a4c19f40b1826e178c14380590fd2254418a96d1050227048fd80b11e66091c429809b0cf600ac307849d016a2094410882923be47d4409841329661a844ed828b0e26609c16d41b3826e2004335866d0366024c4a18655910a0efa0d9c8010cda06cc0a587248367178c400866d0cd6)))) (q (q (ReplayFast.packedGroup 6 0x2d647b480a7090a5b5c5a9939716822d2c2c084e327f62c9a074c3890f5208ec58a924f0a9e0eb43b3891d123e248c5a78877115e223405383fb077e047c08382d7160e2c8c1c991950b3e05542ad91b9098203a45a3423b8f520a9c4849251249e08ea153c7a907120f0c1538b13249e2734490848511aa20ec3e78b2f136a146c88f93128427020402e807f0fd2084c1b183570c8e2c6458d823b84762c4c153c0a70e0508ee1c4858107861c0c48984852dae235458795911621084e040805d00fe01643f487712e9a0e7c1e385e30426078c11d41578ba205a457b8419283610ec0ab423b8bc60a1c3b88169033617841b182250ba2029c1558c49077e10ac0ec8b5b160e2e248dc92bb09a2150c0a48fc10bda2cf45a384e7076108961128b55169e2c140ec80f3090a5b5c41d8661168908962f18287071208945ad8b23160e2d645c490fb0eb2172c4848913246e494445e85510f96518c29b86bf168e1ce457b850f187508962c0822516c22ca436e970703b204f48dc9785077e03641534225871208945858b270f5a08ec0ec945d01e61214b6b82a786ce1f0211dc8cd24a2518c0ec8b4b2dae03ca112c5c30f521d64b5092150e0604f448997852dae0d9c46a87c128b9084e112836306c2084c5708ae315ae2b9456f80f32e0e1214b6b8adb09c62b72112c58f0ba25ad4a1381f084270d8c0ec8ae081031ffc02ec07f00b2200402e80811b12340c0e296e50fb21b1c1128371042508968dc81630af2048c54980871cda609409485d30a39084e2f18287237221d40918e6d034e23020ddc78d02450206400805d0bc6066c3b6807f00b246e499f8569037625d41b887a12372059c0cd933f2dca0f3410982250fb20a1c02c823b010259540d5423b9f723c5475f90f5208643dc3664225adca1f641e691b90ade0a1c0cd85e109be317c2e9885116925a1c52341bb80fe1b1c400805d2dca1f648dc85e3050e01640dd819b08d2078c52395432d0e148a040c5a9010106eeb7287d9079a46e42b782870336178402c8b492b6611a4040c5d32a19017615381bf02d215a4400876d00fe016402e80111a0603644d180810fce110cbb287610f420dc42f181e2810300d4aa2405d854e06fc03f805900ba16e42f18287010206ec292852718ea5e1401b8252837706fc0b181bb27f2089463a85232a8a10540a94225806e55120ddc2870b721194129852318ea00bcaa24081900201742f182870fa616ac15381630af215a43b6807f00b206ec351842908e60204aa2880902a61e9499687a1131208ec32041bb854e05a40b18167037e089402e88010fa6178c8d085b90af2135402c9777050e16ac0dd807f0fd20da400680dd1c72551440481530736074c0ec83250d5a0ca43238384873729541df90b103ae4f3a1b4c28712c203bc42889a1000e59341db81d303b2043461d8ee0864b1e2ca10918b0bde12b418ac3150649017615381bf037615e42b788010eda01643f3805d0bc2133c29293e70ba65e142df80a30946258401789b680bb20043b682a7037e1f9c02c807f0ad205a40dd82250bc6373443a91970ade178402e8a47133e31d40518443064a5d94aa389690ec21e841b88241000e0da452a83bf033205047b84369821e1b9202ec8010eda1f9c6e6807f00b21ee40f18031000e25d41b8805d213a438c1bc8ffc844b0a9c0df81690af215a4400876d00fe01641cd83b50fce0da42f1822486d3137c02c8c9118ea18741b49414844b0a1c26f81bb044a174c42884b30146291a1dac4df100216e43e985e309aa0a1c40482248737137c06c89a3073655142f188d3006e0a1c2018cd48737268c68180110eda1f9cbb284430ec21e84a11837086d3020421442a7854e20040cd876d0bc217441558369231a1f541e684d0870b43a487243698ba20ed447f42a7900202e403f87e9054e051c1b48b5906c633040cd838903a6463499f8ab1073e0f3420b956d18ee0e1c16c877e86d3051c0cd80b907120e140e9918d267e0e7c1e6841706d232e40cc8c6f2ada0b6467f87792ea50da61b18389245e276c45f836910710e160a38b4f164643ec48a888d03360e248c6933f073e0f34323961f160d0a9e400819b017201fc1c487e903ae07648c6933f0d5a0efc1cf83cd2ada0a9c1cd838506ae2c4458684ef2e0d0e6e5a28b21160a2c4c3d582d919e65d4c2cf8b3b110d0e16356838518f613bcbc28659163d0e162c085c707121754c1388d915fe0da6446961e854f2c2c5a98b1916960b642c085c306ae13bc1fd92590ba904963eb961481831a745e640b38e5a48aa03fc06900b21fa4153853300fe0494400835d073602cc5f485c301824d949168b7306d2517492384ef178a4b4c5ed436980d22e9c1c48368818301a4a9b8be881670e6c2cb80690eb2101c0598453070a244c060438591aa22f4a2e95af070a0f142048dfa818301a487d80c088a71d64034838908a6233c48590fb0b322eb2229c58103b250bcb9040b38eb2165c0598453010a4a9c2f497770ca2137c467945c88a716042e587590a66114c4678651121656bc87d922288a7491ca178bba8167174c96a85bb0bc60a1c25983e509be1024059945c880f172c3ac839b00d2114c4898911122a22f447d888d080e2f042c18c370a6e0a14204826b07c9101e0348407245a) (ReplayFast.packedGroup 6 0x20402c852b0ba20b8c0d28151029247f4a10878b0ebe1d748ea8281062208dc5498301069e0d242bc87d90faa1904246896886231d6c09643018eba1d7c3b685df00da05ec15583010c0623f44c49539087d0c0631c843914490b8e2e891fd29e90b5e3f4807f0032178c04087ff054f5ffc1b38287054a078c0f2806901761eac16b81d70b8e2b0c5688587054e014c27a82e32db62afa153c3671976542c57b85d30c7e58bc8f9806d054e109a171c06901760a9498684f5119e141c48598a918910b5e03480bb054a5ffc1c48acb17d612f41b192630ba22e8c1b5877118921d443ae97a1310653744c18903257647cc09e8053063e21c4b0042a7938a03d2152c06903f50966b68822580d205643ac81fb9f862fa2058c0b12d71059e2c796a682731774b39411d80d22dca058c13925750206040801900fe1fa4bff80b1027a069c0d1814902a24dec08e880116fa58bc2c7854c823b006403f97ff01621fa409e81a30102178c2ef87ff0eda595412d40b180fe04743c58019010201643f4816710021b1c2f180b1050e17443ae8a4d2f4223020b3c11d0efa1e2403f878b003201643f497ff0942059c26f851b135a141a0b3c3c10259047600c807f2ffe1fa4b6880b10942141c03f801900a60204bff91ab0fd201a425e83a309c62b1a058c5e3050e1b1c28384df0e160172040c7e900b201fc00c811d044a1d0c12c85e3050e0a041f2958101621e5c08f801900fe1fa403480bb097a05640408abd159e49e43ac906910ce0a92058c7430bc60a04112828707ca56040d182592ffe0d843a180f701620c340fd81670bde17e40f8800f06023ccc4bf88530c2a25420fdc7431bee00c40f885f3054e20f40fd42a79bee005402183011402427c1118faa844b1d0c09e9421034507ee1e78b8b0fc5068e03484f882cf35741888122823f24c419d411d80fe006412c80590f161e346fb80e98e865954ac2864b001617e410b40b185c602c4883408180d20b4c55e8b9513b601a45c7405d80d212f42814053850a01a40eb8ac48033178c11280f70346014c03f80810f1601743ff8371023e016414383d10032078c1e8819b0386059cb7282fb01ee0dc40a98c7507d65e149aa8241046a4fe451b81fb0a3e03a408e40198f2e1e142f08019001e14c40b1988d23321fc496287d083f70f44794841301d303a40a081fa844b0174029807f01021ffc1b8811f0bc60f4432a81e31345068e029807f0102017408f87ff01e7029c1b883d10caa090451b8a3d03aa03a657e8c548103047c029805d00fe01643f4816901021ffc3c280f3034603a405382d681d3178c0b480e9090a5b5c8c6884d073e02e419484df0a360a9c1c38369044a0e146618d1513b634821c2c389070a31946378c771dfe31821c2c3890d92130cc02436996b62cf45918b07077a2cc2153c1d7054d0ca60b4925b23825b5c24282870bc204b439c803125ca123c202853112d1068e07987e900fe0174029811f0ffe1e140b4835501ee0b5c0ec81a2864b4b3c9eb909885af066c2f085d114220aaa0d1ca3d0712074c0d1415782d21784b68815102ae0aaa079c08100ba1ffc0cd85ab2b7656fc0d540e981e603a455b423b8bc60a02112cc0d04763042109d7c31fa5047608e8deb022e370208ec11d021e39f208fc5e300a601fc08f92dd0e2a09041b8411f8336014c03f811f30be0dc208fc05d00a601fc3f48241050208d40f180810ffe1e2c32a811f1a460724109841728aa074c5a7854f16b5084e02e807f0ffe076432a41c982925b4208fc2cb0e5a03e2074c3bf033203cc4ed8a8281030dac029c19b01d2617c3f4805900fe0174040821301d2014c08f81690712072424296d7231a0e7c11282a716b22d6c5a78b07070e56741e1923328c50a9e153832505ae2d345948b55114a2d0a192cb0515fe2c044528b0285af1ea41c482d728c6198448d883b12160f0a16bc389168a2b74c2183c2854f2d845938b0b16822d2c3d6894683931fa402c807f00ba020410980e900a6047c0b4819b07120efc0e1839f03b2068e5ac8b5b169e2c1c3ac87b705ae581a08fc5e3050e163c053951d1ca20efc3ae811f0eba1dc42f08169055617442c7852b033646e4bd0896d11fa068a029c1d700a5047e3b896b50bc205a415585d10b1e14ac0cd966b0c0612242df9505284e055a029c0e902d202043b885e1023e0aac02c858f1ca21d74029805d0bc60a1ca8e80a70ba2084c0cd856b23721344ad185f70d12068c06f89af25dd068e029852b2e2a10fc18093a730ca2b344fd894280a700540299540823f03a40cd808100ba01fc3f481d703460a9c63781c9023d0a9e0d182a7090a54aa153c1a31a2a32e41d38d130ee20a9c1c396d72a550a9e29d883b0f520e24a318ba51236336448592c283471dc40b4823b03a654748dc856b01b212141c38c5d034508ee1c4959d198d068e6908c7719ee2e24a318ba51236337c328891725c505560d182de81d3084c040805d00fe01643f480e902aa2d6c5b0823b16aa029c0ec83be84772d6c0ec83bf090a5b5c5a18b4d09c65c1c594415582aa075c69041558fd2075cace89671a2a029c08fc1d30ad503a6074815503ae08ec44980a7023d08ee1c487a9198e498c0e980f3014e32e20aac1d728a9047e0e980f281d303a458c83ad0ece)) (q (ReplayFast.packedGroup 6 0x4162164c1a911ba06ba0d9c58b2ff504ee4838774823f0064295858f0c02185ca10407d8b1e325203bc11f003204ecbb7816106da4abc03b807d0b2e064c0d9944308d64cca09dc0772dfa047e03b807d0b2e59543c6980b027601dc03e811f06821e041b6801904520b241fb9647098d0b2603e8077068208a43c69655023e0db42cb8019031606ec1648ae6827701dc03e811f06821e3c3c0836d0b2e04ea114c5ab0e8e5baa09dc62303da0a1c3c696550e8600640c594d52a9605749fc813b07ca551432585f9043206ecb2385270c3a08a400341bb87a60d3a09dc80303b20eea08fc59706b22e0403b83410f020db403e954503760d241b0811f0f1a527c00c87432b0a510c096812329b6137c289813b0ab10d862cb835917020d041b6807d00ee1e042f182872a8a06eca4f83490f1e00643c6818b025a048c0ad84df02ca22848a58e4f20d600e411794430ab106ee00c87e10fbe0f3c16281ba86b301dc03e965486930f441e982c717010d0600c807d27410ca6778870f1ddd0c46811870f203d0b5e8b4870f22c908fe8478eaf20ee057c7f74211803217d20afc02b01365cec24e8d4e8147006439f80f70a3e50a457340778bc60a1ca90801919e201f419480770302069c0a2814b2e7e56fc0c285ef0be217cc2b685730eda1ed44b48c47293e0f4c05184c7264e048c45084df0996592c37a85590e6e04eea4a95ee80ef178c140801919e201f4348859704222e04aa2807726ee048c096818b0f364a340af8725001a04ec188823f05931b04262413b93ea144c39583d3059203d203bc3290422178c140801919e201f434882872e0601dc035864903e2260c3b682d70be206ac09d83112042537c39b80cd1bb50ca600c96ed273e1e72108c01919e201f4348859704220b5c3cd97030c32602c11f88590e9e0f3c935954526bd0b5e00c8cf100fa1a443b682d7047f527c1e9823e85af165c9a9880b250a602c07180dd25c9084600c8cf100fa1a442cb831113ea084401882d707a60f44493935284230064678807d0d22165c4fa980b293e0f4c10884c686230064678807d0d22165c19494950eda1d3c3cd97030c32602c1e7926b0b9108fe00c9157216e0c347bb4211842208fc188810f08250c46726830d1c4508fe76e830d1d6508466f382111e85028e0c08a3680fb00641b780a312be028c1b7818901464d5c03e89830112020c1b785972462006449f970309b2188c95792f30ae61db41e994f912b25544b5e8340814704f41b785970032069c0a2814b029a32341a4978d269e5dcc950936f154e109c9a58e770ec21abc3a3938713ca0c440518ae707ee08fa1a4c36f029a00642cb834909b21e7a1a4c76b2d520d221a0c36f25da165c00c83490c460d040a692f310b209141a7d49f146e131a1a0c0190b2e4ee4976834086930dbc00c96ed0f3a09149a7434180320ca419d949f0aaa2e2a19dc019113d0ca60bc949485af4bb40bc8069309a32145f541798fd204240bc876d30421ddc3d888f50b2e188c3cd41798fd2042419487770bc6079408482d70fd260843d8832911ea178c19d83490b561db43bb97df2e8e4f1cb548179069e1922142c0690ff60d041428bc10abe2f7a1a7c7b10b565514bd0945727ae26ea1a4d8210b561db43bb97df0f6223d42dc944123f6094a19dc7e9021260843bb87b111ea188c60c43298fd24e3a180c1d50d590426084835106010426084814725da0c560eb96e0856360842d5876d2fbe21647f8410985620b5c3f483010212608440485b904a61ec4ba3862113321d842a1834928250ac63f4830106521db418a410986020ca43f4876d0562042418ac79b303e0d42158d2ed06a104263f4982102121e94aa2410985621e4418083290fd260843d885bd0b561db4ba385df06765f7ca7b815111fa29344cc95b90c7618e41a781090a3a0d440e2883108fa54bc1fb86ed01420c521a7c4730a460d26008835086771fa4c1087b12d510ac618083290fd21db43d182b106a10ca63f498212e8e1ec434489d70f7636a2180c85b07160b8e66296ae85af1fa4c1085bd0b56309414381ae84e300c4358425b8c32314a109c68d09a505ee13c8dd082cf09ec13f8dc4824b1f643784081a0ae44c4382913680ff174c0d7819f15110176386871920ad016648687388033006403f85e32ffe0a1c04080590fd20b5c40086c70eda017496f8ef906b2141c2c78b51083a049496a854913aa02c44e4878b1182620cb318122824b1fa403f80190bc60b5cbff808100ba4b7c1438ef906b2141c400876d00b204941b5816723aa150cc419813135d049600c807f0fd2178c16b97ff0102017496f82871df20d6428381490a56174c400876d0bbe1b1c02c812500da2a4c0bd8487270e0aac4b487c32f8a1f5412d8b8b012b419404a870f0dfe4522092c05d0fd201fc00c85e305ae5ffc04092df050e3be41ac85070b1e2d44295849110021db42ef86c701ee0164091894f079e2e2caaf82ab024a013c49b9065000620848fa8095087e1c3c2fb92491336084c453409584e2451a02ec2d710021db42ef807f00321b1cbff808100b21fa402e852b0ba2163c171808708364cb4091809513064aec4d780a312d226243e98365086a4cc40b6405d80ba141a171c07f00320b5c36388010eda177c2f197ff050e) (q (ReplayFast.packedGroup 6 0x8ec00c918320523bd417e916c86030a1c11d80191f163a047bd8f3b05fb19ec089813685bf08ec00c8907211e4ab475742c79b9a071c15d8ff485631bec38b9468823f047c8be917b0dfe4222153c02b1196478405640a5814a13aa08ec11d0ff60eea140d22f0549082662c814103eb619c3f787f516b1055e74c8e8b15a60824301410980320e72053c0a72e7e0a02053c0190ce204240538e9902ae021c96f9355136d055e3388019014e164c3cd815703e90a260a9967b006e26da0fac07710165ffa0abc0190ce2164c053879b0ed61e7460c8109034e069403b8287048207944bb8abb13da1b1c26f81571115029e1408109034e06942c98077050e006473b81f5005e021c0a98c7d014e14c4099873f08ba143c28a857d27ba1db4ad141f5821239dc00c828100ee4b3c9eb81a70b2607d43d182c703c65aa429781530e8e04cc962828927364b7c2f093dc85130c94bff42818b2659540e241f58aee2b4c31089b6838b01dc00c85fe8213069c0d28593003214ac03d8a85265a1db44708c190c06150c21a84d9136d029e0d5807718fa029cb11807b0eda1bb2053c077003231f40d5808b0b26029c12087a2814f01dc63e808b005e1db403d93d704821db403d85770af60064bc9859300ee0a1c3ce92f30ea2188423984df2ffe1b1c511880b2372258488182c5023d022e01780770116024c61080452b321db403d401180f617441438019150a1db4bef801102f2058c053810882c70064496401180f601dc11a8011014e30b41e78019150a17443b697df0a56066c47086030502163c3cd828725de20c42a1941b2e36604c28f94411c064204003915d1fb245cc49d917682130fdc2e8801900f61db4bef858f0f362a142ef852b050208d408483cf03362384301816313324c940df8ae682c70fdc03b828700322a8c21a84390a4a11a40aac301028d04261438154814f078c1218a2f014e04220aaca4d02ca0b2a053c019014e07d2084c0190b1e1db43cd87c5043a0a1c079828b149a12fc36340f3838a0f3a008c243048201ec0f28235043a0a0414380190eee2a7c08480f300222e2c8a8914b20d63f54727870f052a218a079c24303c6090403d801903ca2a7c3bb823505020a1c0798a5522a2452c835870f052a297a079c07b00322a7c5bb87770bbe1744143852b26d22e2c0cd88e10b1e1db415887af05be058c9778543129226dcb3f84c91dd501ee079807b07a20f4c14485d10b1e0064a1392ef058e61b40aa428981e601ec1e883d3003217442c787a30af6509c97781558292055203dc58f003201ea079c58f003203cc03dc77115321e8c3cd807b051103ce00c81c3050e0a9c8a8914b01e61c3c83540f380ee03cc36342a7a93e0044153928305fa076453a42fd83b26182153d49f00224a0c1d683a103b22a0a144c0f30b1e01dc0e1828700320a9c1448a990032527c10ad1512296085483542898ba2006414442a78ba2163c00c8a8507a61dc43d1836b2dd5085638786c681e7006454281c3050e08543af89ed01e617843a540f380322a1410a85d12dd601dc0e180f303360a9a079c1c3050e006439b8215150a1d7c4f685d10b1e2be403b88fd252603cc1534215850e006439b85d10b1e1e6c30096d1034a08520e1c287003252542c785d103861e6c30096d1034a1cdc10ac1e51575070e143949500321d7c2e8858f00ee1cfc39b81c3157606940cd94272ffe163c95585192cbd070e3af8287292a006454289ed03860f44208810b042a1cdc2c780770a561e8c1b882fd0b62067c0cd819d0afa2e0c1209229024606ea17ec5d100ee525414392bb231a150c1a782ab05fa16bcbff968914950d3e2b882de85fb163c1558d371b4212746cf4215850e525400c8a850ebe27b42e8852b0aea1cdc10a950525c10856a4a8019150a0a1c3af89ed0aea15ec2c787a300ee070c1b8873704821cfc10e85790822042c1e885d10a56078c11a82fd0096260c10a91b116f21ed4a0042fd9be60a1c00c873f0dee0bf422081230376291caa191a9090e147a17ec7dd1e06193c472882305fa0a3414b8f0085fb3a1c60e8efa842b17442c78077050e006400892ab0a3205b4b2f41c3a92a006454285d10b1e2be4b75407b838601ec2f182870f1e05a43b8819b0bc2006439b82150ba20aac16fc63911f908563c7828700321cdc73b924d03931cdc0b491b92a3a50a437a41c380f61e3c0b4877100ee00642f18287292a13643a186232caa192cb6c918d237254741f28333112a1b1c234811f0272398c7ed917b22fa42241108bf51815055e08f8e631dde043c844411fa822423c37c870f212501ee0b48771033600643cd807b023e178c0ab81c3292a0a1c0b485e100320cbc1e382810e86195c2ec86370392174c25a8215096216cc22d967e8393579404d872500421d0ca4a828700320764056882123ea34940e481b108b64b14a8086f1127220ea0e4c6190ce636a46dc863082af178c08f807b00321dc43cd865f0cd65d3419781570b4e16cc0e48421092602bc6a58dbd061a35ea0e4c2872c51055e0b4819b03821dc42f081690afa00643cd866b233e0a1c91482fd0e75047e00c877106921e6a03dc0190ee21e6c0b485e10a5650840e496d1023e0aac03d8631006e115c2f18157087e004c16f4349806a5e1a1a0d05324ce) (ReplayFast.packedGroup 6 0x2f6007801922120c4c1838f8b219646d409a83030d860cf48d082052e9a45443f087bc803b008c04d801d1ab252ca00ec67b0136003c3a8823b00320a2c05e8d751ae641340868313060e095c7a8903b308200e43a181352b721b0c436820b041a468400f85fd003a25a43f0848b0de902f6145800f00320a4c148828f017a21b41f990ec817b006405e8f17060e3c4a05ec1bd104a477c33d882910261a940878023003202f41f990a4817b0064183830d221643cc7b197e91f361894881821d0e1e02f20e0c1bd0e1e58d20dec09b0751068e757908f20d6026c15094b2803700fc0fe8203051a4222007c00f2fce0b7c00783492fce00d411d8019003618943a1821d046a068c74e8ef11dde3abc1948e8d0cf61834062862b08822064248918a8347022c00c81a3027a022c11d8019037a3fbc70f908f21123ea404d8103004602b4412884704060c841789840837b0874045823b003206f47068e011cca399c14697c30e1e48020dec21d0476006401181bd204645ec7ee809b007e18ac14695fe837b008c11d8019037a407c1088fda837b1834011821d011608ec00c870f017a3e5c91d8441084e462c008c01109220c841138002817b183404d867b015a209441488e710261a84248864f0882462a00dc00f06925f9c0458019003606f405e8e5520ee0b5c8b29169021a08bc18094752fca08d48b58f9b1e4506f600797e70692006c04580191ba63bc47778eaf065208bc08c97e506ca39cc11a96cd02563e6c76f974d29d2091a05ec08b003202f40d1c1130ec902f600797e70692006c04d808b003202f470f908f18d6422205ec00f2fce0d2400d809b005602b441091f5104a206c8ef8611006a04f43a8808b00320d3c6928e6722f6460422581bd045e019c299836502de054c0d18dfd27ed006e045823b0032408c7068fef1d3a4064188849d021a0d62007c3550ea2022c11d80190bc60a1c12c819b25de5e149aa80bd0f4e21d400d85f3231a07041a69723065e5b3400786912f0e08741b290231c1a3a7480c83879aca407a1b2c2870ea2022c00c83010c220d946e983699d1a3bbc19489a886cb0a1c0458019013600ac056882510360d3c733917b1fba112c08043019caa3f5c772916900460846be1809b1a5d02f62f1825925de5e149aa819b050e1d4411d80190bb2084432b86370cf6026c08983012f0e090c0058021025602b4c2f8825104220a405e91df23ea204cbe186a51fad09663a8807704b10c0614382110c1a00643a886370cae08ec2ec836506d21274180830d21750e1604580191c760c1471442f3803243cc18290ba84ef006488183052189089eafe82028207026c0118d2f2e75027604e810283ff3b1471d810f209904de045823b0032383413b8e66811704dc045823b00323a7476280312e063abc1b08eef050e3bc419481851d1a08dc91241858c0e19ec116828d0c56089cb974137826e022c00c824100625c0c19293ad0be6195c0e297a528f504de9d68181003209041b887712e06148400a8184814f029c3e1412b80ee0dc2045c23b003200c4b818361050e04ac0f895850e8617bc30281ff0136022c07b8387070a19ec12b813706ca4594a8081211e4646dc7eb83f307c624bc6ae82f3228a0b042d0438581ee026c847917b22d2342c0159177015a04844108f2523ea46dc6928fdd070a46021c3c08b01ee07fc04d8031025607c430285ef0e8656141b082872e06006408f8369211e45ec8b48719005645dc0568121104a3c9442391d11fba0e166ae82c107c645421b4c09b050e006433d825705ae0d3e24e836484af006484a907710ae1d6415341df80ee37640e2408b83fe026c018812b0e8656141b082872e060064045908f22f645a41b4802b102a02b48bb882103be11bc0e241dfaad6209c7ee8f25044620da045c1ff013604ac3a180312b0a0d8414380190cf6022c84a8f0920ee00ac42b834f23b5022e0ff867b00325c0c0188361050e04ac3a181f10c0a026c2f7958502260d9424e82d70116466c47691f504ae5f0c14592031fad022e00c812b0e8600c4ac2916d2e0645946d78361050e0b5c0f8860503fe044c1ff809b0bde1d540ef867501160c020efc1df104a20848e691f50c56095c7eb828b1ab90d9633d82870032000c412882923be204c350836505ad0da6089908e86cb006433d870f0d4a45fa0ffc03102561d0cac28361050e5c0c11d8019203e408c7f781ff205240643878359047600640898fee86b3000c05a834f904a1d644a9412b8476006412082f302560c261f98fee83ff08ec00c803106c20a1c81184910936127480d9473203104ae12082f3046e08740188361050e5c0c00c835903fe42247d4908f0c5619ec1848607069e04aa1b0c9bd05bd07fe37b823700320d647d49703211218ac04d821d050e423c08f860703fe1c3478790810242133c9f3852509221104232889d20ed0d6612083f305e50d3e33d82770922126c8fe9473088245cc7ec80c521010c26b818019046e0c2483b91651fae181c47597c2861309dc33d860f06110bce11d8019209a400c1378287221200c4b8191030e1e0d3c0f887430bde43cc179828d0516480c7df434fa212181c387867b043a08dc7df862b018a2064220849123fa55321a6c01902263b1408c8dd3064b09041a642fd850e))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec8ea80a71c52395478c8e1f0c1e215c089889d02be0a9c1bf88b88037043400885e30036002400780192e7e59543a1917f212a1c3c17e401b8bc600441358009027a003c11d80190712006c8ea80a7003a3fbc81d9077047e026c33d80290d6d00762f18009001e004410e801b014e008c135823b0032007401f80612032127433c844b0006407c412834910365214801401d8bc6002400780110036029c11d8019003a026c7cb9019047219e4225803a803b178c004800f0022006c05391d504d604f4045823b00320e2400e8f9706023ec433d81030cf200a6153885708920dfcb20401d8bc6002400780110036029c00c847f04720fccb4586b721e5006e00c9095013a0fcc886401184d6022c00c8e67211e0024007823b0032043c01a97e706c2408c8c180a7037a59548b4882510420874423881b23ea00447ee847f047244248bd81770896019a008c03f051a0042004c08b047600642f1828700d202c40048e672046423c7ee81bd051a088401f88251042211c8fa80119ab60802004c0b100d2003c00e85e3013a0a1c11d801900221d0cac2864b005200843a48009021e006c7cb8fd70f1e026c6358fda8037178c14380690162003c00e80110e8600a404e95850042192c3a480090f1e027a004c23b03ba00647f78f511e1241dc7d4903b0136476c1fe803f02620022008c09d050e08ec00c821d048600440148023018a3fbc7848fa90036476a062c23b0032043c04f8f971fb63f5c04d8c6a813f0a1c11d801900c2406449d901e80c3008c146809e80530a1c045823b003238346f88e1f1c023c6414680292ed9004612181e3013a188c045823b003200447068df11c3e3804732867b051a00a4303870f2eda0314248867e80230274121821d0476006401180111fde3ea404d972d0037006411d8fef050e2094410884723ea006c0d1973b05e2600c81d4011848608ec00c80111fb6018480f4011821e027411d80190c0e1c3c0088f971aa6355404d867b037a040c410882923ea204ca5986a123360a5424a849f0f565804c0189091f620df446140118046090c0f1808b247611048fe801126e502c603485e3050e0074045823b0032374c74e8ef11d5e3a3433d82210162090c1948eef0c0e18ac49d80c5103223cc77240b18bc60064757808b1ba601a474682871de2003c00e809d0e861e3c772893b1ddd01a6007801d0bc60274143823b003208d43a1812b01d2192c190833106660a2c3a080691d3a3bc47408edf1d7219ec1bc813105ee201412a4069803a08d4095800f0bc60274074828b06660ce400c822904c656140108743011601a405882c3038e1f32034c287011608ec00c8e0d00d2399a058c00f003a178c04e823501d20a2cac280210e860a1c11d80190162408c7f790190f1e043c1c340bd8896407a058c09b013e423c8c096490379027e04d94b32eda215478491e903790276143808b047600648148e6b1dea42548c1809b037a20848fa8f8d2f8634947938fe10bd64612034cf192ed900ee11d8019203e026c777401d8bc60a1c00e800f0476006404f80b1111e07040fe81ff021e01a401d83051fee026c0de882123ea5f0c6928fb12fd2433201dc1ff050e08ec00c8f3b1eae00ec08182390c6a0de4687833a80d30a1c0e0823b003202741828f3b00d23bda04ec23b00323fdc789806980d20272058c00f003a027c05e8619016102f6143808b047600647c790291cd6425477a918302ea026c0de822b104a208440d91f513725f0c6928f271fc25fa48c2409f850e022c11d8019013e3e3c8148e6b212a3bd48bf9183060a026c0de82310e1e433c41081852fca47d47f08f27296625ec1479156813f006404f97c7189e5bf204fc019111e07f404f83df0675027e0ff80bd050e07040fe870f045a08ec00c8203060a3cec6a697e5013e3bda101c1ff017a0a1c0e081fd0e1e08b411d80191fee35f4bf2809f1e2507fe0458019070a37c204fc0bd03fa08b414381c10c0e043c04f41fd80323d44182903a8383006449a409f817a08ec00c81c1060a3cec04f8f50838302f411d80191fee40ec04fc67b013e070205ec01904ee3e1204fc09b004602b441091f529660a2c4148813104a206c081867b050e00641c48491093a127c24d81fd009a03a405e81e31f76047c39b821b0d3e051c1a28347280a027c489817511aa4c3403341fd850e022c00c803b04921d0c17940bd803203a48cb81e3068a0d1c04f817505e6019c22092f8813f3dec7bf92f908aa4d5200ec00f011608ec00c8e3b2006362c6c685e3050e442433d8ec5013641340ff81bd0206208441491f510265f0c7c68d2529663efc78b910b05160a3cbf490ed220621b43878607214a1a7c350837d06fe58042e684950b45003e2f1800f0476006400e830920050076007808b0032007471d83f31c3d00ee7a88f8b00c23cba00ec00f003a00ea030c67b037a47fca32403b850e006405e81fd0136008c08680ad104a208440d91f504060434a438019062622dc0bb8061137200ec01f8efd1aae3cbc01a81a7026a261c8d0809e83fb00640fe40bd803202f476283071d7102f614380190136008c08680ad104a208440d91f5017a080e8268fbf2f86442205ec10d003222dc18381771f6200fc030401d850e003c00c80bd003a07f676283f31d5d) (ReplayFast.packedGroup 6 0x2fc472293c300c22ab48988fc9089a040203bc009044208bc7e4974322610186004821d0dee1ca41218239226e43647e48299007e0d5c913405f80120e5c3ac912c80a7002413a402d80120fc41f04029801206b200ecf691ecd006600483f0801f0024217400d83520026004800d292a0034004835100ee003c00683150011003e006800902f20f34bf583cb073e01dc00780f307ee0024006814700ee0072007c009001a051cabd838905c6236c32387f905e22d64448886910de21cc43c8835064e0e0446f82a30052015c528812301b2341a006c26b0bc6006403b80a70e7e1cdc00681e500a6018402f802d07aa08940048c5900ee07d4007886f117a0a02007c00918b201dc0fa814100320e2418e831f05de0d5400795a525e500b635f8077001200640bc876d0db60f3cc348af92f265f1c2b48ea300f64a6c15f802c80f701dc4f840618bc6006403d8a8502c5017e0cd80530bc600340f18019014e1cdc03b80090476017c0bc86cf0db61f6c03081ab00fa537c58b407d8bc601dc00681e300a60064053873700be1b3c36d800902f21f6c03097852596079439f84df017201f417d8aeb0ea2022c41d809d0ff632cc59e8c29192502765a081d719ed022e36d86bf00ee022c04e93e5115621ac23a800907121fec65c809f1931022e03b80090116028c3fd8b47192e30a465b40a380ee4f94455886b0ca218cc00483890ff62c8c58a809f8c8e0bc418c408b8712022c9f288ab10d6194431993ef16320d5c18c408b9696075c683407d8172066c2f18077001a078c0298019014e1cdc02f86cf0db600240bc87db00c206ac2e0978526aa07940b1874125961b54256839f0d7e1cfc26f8389025e4a14b8a82ef2f8e0424b0b879d0afe0d5403e808b062e21a443788a9117a4f9404e95490a721d6466b409d99fe075c5a2408b8d7e022c034809d08ea00243fd838919722d3c67f89e313c2326409f937114a222ac456886910f621dc18c8381064e1d5c127825103f102760048cdb0ff63362045c0090282050c04e808b2cea2cd2045c0090816022c4b78b4b12e2240444d842d07f20abc84387011f42026c33d855d3029022e20580090eb20fe483a407d801220ec4f5807d02823f3203ec389062e0c6c434875911524bd467540618bc200640d3815316f64f7415f971480bf066c2f080530032178c00681e5014e48740f1873700ee017c0d3815316f646c49fb942907a21bd41b590da80bf002403b81f518b2050402984112f0a4d54525805f07a2042ca9f8f6e80bf0034053801906d661a486d89550391014e2f1800d03c600640538737001208ec9f081c300a6066c4cf82c516f63d9458b40538bc6029c004801927c2070c39b86d90da600340f2873f00ee014c15f851523f60f94b11924b0375014e004807703ea31640a0858500320e2452580530ea2279caa48355001e4bcc10295b080a70024525807703ea31640a0858500320e243ce8355044a5522006c019014e1cdc35f873f0bc61d0c006878d03be5084b0b82bf0a26048400c986f23721d0ca108077005b002414282a4801b1d0c00c80a70e6e01dc00680352caa06940d3830303e21e74a1081c5237a17bc2f8812b02a64f5c2b1802d292e159c02986db25961f6c9ee8cbb2ffd014e00c81c907a900b601a81f10be2069c00c873727c21b7c4a695bb27ba1f3465d80ec801b1d0c053807700120064a7c800d005a4f84104402d801a1d0ca7c85e307ca006405387370e7e01dc37b823b00a600b404f880b00fa028c02f80612596515c09593a315b205cc6ef808b2209027e03b8019014e1cfc004874329f20f9439b86bf2ffe0a94b0b85130509014e029800d0e8653e41f28019014e1cdc39f8077001208ec405807d0146017c03092cb28ae04ac4ba93a320823fec4088fb680fb1d0c03b8019264601f49658ffe80a700343a194f90032029c39b873f00ee014c030929b15cd014e03b8019014e1cfc004811d0e8653e4091851329b65614029825920e9014e1129163045e394a006c74329f2178caa283e50032029c03b86f7001208ec00695850f3a3a6409589b70146017c0c88263259604746e18053013e12741128f78813f37b41178f80801b1d0ca7c85e307ca0064053873f00ee1bdc004823b00160034010809f2c2e048c289805f27c205e407a83cb025625d47ad8f351cf2022c7af409f801a002c3a183e5014e002400c809f15ce028ca148593264603bc0b281c4813f178c37b823b013d029e03b85e30dee08ecb81866d0cd65cfc3a1872507ca5514a7c800b001a017c4f994c52d5604b407780f900c2027e0c883f90011017e3a1800903ea189c62c850b015e050402f8de8813b002458587fb160d022e24e91db0c1e19ecb1a407d801201dc0fa8c590b0a05041aa8019071214542c99355149655243a88e99038a09044db4069960a075c6374061938e066201dc02f00f900a600483f702aa002401487f71ed100a6004801d8ff23eca00dce351c5e12746e3401189fe13f40a3400f801207d41ad8ca480130064007800900223bd422f801b011600640088dd302323aba00dc011001200640078ef5014e3b94757801b07e63b1200dc00f003200240088ef50116374c135834908fe0da2008c01104d6002409e800f011608ec00c83890036383473581370136)) (q (ReplayFast.packedGroup 6 0x44a401186bf00b21ce439d86a9047239141c68ecf2d6204448904041801200948948709004e008c02c8a41046e08d411c82051c8a43640749130804f002482b808b0012010401291291f92415c384803f004e0a6435f805900a60ae45668a5e808300247e4803f004a44a40118f1d00c20264767403f8012415c012882a804f002482b80252252009c08b8ece804f0024000838d2242009489490570e12008c35f805914821ce43b786a903de39140108447149d0006004802522523b3c08a80090002009c7e4400180123b3c01291290046415c384829905da218442f884710461f1c0009712804f415c0048027004a44a401186bf00b21c2413a82b5007a0a7488a96cd129500f651893b314bd009e0048ecf004a44a401186bf00b23c7404c84bb01fe01047e480271c8a415c384829f061e402c0634027806208dc0334025801200f4722905709be008c02c811910b6028c0318a3f07c607440eb9115142e0efc9a98bfb2d9a06647e485810b86517401f88cf004a009c40740638012008c01e80a31c8a415c08c86bf048608d489880811f920a64b2b89a9101a448442e80390c4a07cc176403d801209d400490570046018c76780771f9218b4051808f1e3a5ba407e8099108a208c01e408f801200c4120958522720164413959f08de11940c091211ed6152c08984cc80ef0024767803120ae008c35f80591b22364c11b804713ee55ac72185950882119489880812242182ca4488c910ca526c78e83eb02b60272031c0090062415c35491310c52309c120823721b23f240318f1d04e244e442788e3101a0c8c5f3911480c700248e8884b1192213c3589138807b0024056800300561244a3991208047002482b80231c8a00f486c822d00c500f600480231c8a0c9400480771e3a415c76780fd0046391401e86bf00b217bc30c9131010246dc7e489f706da24ba01ec21d184d008e00480771e3a415c76780fd04ea0a7c10e803d045608bc110802321b244c47e486190c6a08f495981ed00123dac88a821d186601dc78e8ecf01321afc02c808f04ba180c04f83310d21027e004911500b20ffc85581e10262201c41680c3036a1d8c3a2874e811f0024ae881c7127a1d8a03bc009043a023c722905700ee09d2047c00900b20874018959f0086023c2ca8d911b26415c13a83eb02b602747e4822300c5027615a982880cf041451d404180820ab47f1406180820ab47f5405d8012313202cc00900ba3f2402c821d00c1017605b80598012027402e8f1d20ae019c89b829f00b2027c898808117f2088c117822d1f92391486c8d5d0bde0c9204fc00920ae027c7e48061043e02c486c409f8012027402c8d911b261a9a04ec00920ae029c7e480610442088c7228063ae0644c2030c00920ae019c89b80610e0e0204062913a80c3002402e8f1d00ce44dc316905701ee51ac0308063013a002482b805d1e3a019c89b80f70c5a027ca35406380ba1aa409140618012415c03391370c5a03dc02e8f1d28d60184004805d1e3a019c89b9057053e03dc767862d28d60e34890802b00c6309c72240a78012029a05bc05d016d03a64d8844d06be61ca033c00900ce3f2402c82750c760adc2338d5d2ba5034615d821280cf0174091970300cd02c63ca8bf080cf002413a80092262002482b805d1e3a4744424882f052e010402c80f71d9e026436b80c3097206dc88a82bb0de21f645f8405d8012415c02e80670162358404540b1801201740908e451d9e008c13a905700b203dc6c88d93226e02c4040861901a23f2401f817702e243649598f6a81a30ad4353403f844200fc14c884280bb002489480b100ba44c40338009018b1e544a540b180ce0164057c14700f71b1c0e8835c80cf00245f8406184b644c202cc0b100ce049c03380b100b201847cd80c50e71019e004807b224202c4722806101ee146c0578bf122621cb4225860b20ae44dc1178c07291223a440e81d700cd031600482752e86049a058c05900c2011c01880b12b0e085a058c00900b2029e13a90570566022a02cc00900b2448403dc0610e8501660048fc9014e0024898807b1c8a415c0588f1d02423b3c13a8059102a44a2058c60b0dee23ba053c0091f9201ecb818e4480f7002403d822120ad01ee00480610162029c22080c5224201ec8fe40c580121bdc07b89a9088e44c405791288163002401380b0814f002403086f701ee029c89889a901631d0c89040a7801203dc5f880090e5244dc527905681170f8c88a406180121bdc07b8061014e39140589131011608d404f8fc8816300240538e4500c209d47679057043a01ec07b866f047247f47e49121015e44a409384470b16040489b97ad102d02be004873517e1022e00480a71c8a018413a905700f6190c1248be11e3a049c28d8bf123fa06cc04540a78482028e004894a80c30024030809d81463912030c00903c6415c03d86f701ee018486c8243046a44c47e489a922420d9c8fe40618012079410e86f707ea0d8c89d806122620274c3940a38482252a04fc009226226a41bd9120813b0024220844b084a4482045d1210bce44da03ec0092f2901ee0048c410c7e30bc01c862503e2174c9fe91f300f6021c03689af167101ee004849101ee310476780d120ae000c412881b1df218fc01c862503e2087413a85192252) (q (ReplayFast.packedGroup 6 0x94608f800d253a170409e8b9719b1091e1b68202845708ac0c9420f841e08fe50f81d91781083e5e0820f177e084c101420f8ff6003432c8baa8407075c56141e983ae2cda0f0c1d914ed06fe65581d7163906de66981d1177a075c59681d90b2e0684543418f87e603a2040c72f0e6202020bbc44b034d055e2528eab05f2474a077c1bf083d02060bb8081088e023a05bd537156100f600781c8805b003cac240278d0a551cb4c40238eda1ffc01680b70cda1e6c3d180232d5614a4aa24023807a1b6c3ff802d0eda02dc33687a30f362a64b6385df02ae07943bb921d2e0a0f3c3ae8023031e009c07781b7077206fe0eb826a81df06fc2be804f04a603ba0dbc05304821c9c07c418f805a1ffc3b680b70cda1e6c01e815703ca5c143ae86cf2d8e094c1344027805a1ffc3b680b70cda1e6c54c802682af1ffc0ab403d805a1ffc3b680b70cda00f43cd4157872a30c40f440b7805a1ffc3b680b702ae0dc40c7879b036e00f6a7297bf0e6e16ac3d894512d3200f412841b7805a1ffc3b680b702ae0dc40c7879b13d21b3c0f09451016e055c1b889e90ffe00b43b6818f0f361b3c0f082030e4e1b6c2ef87772db22ba419a857d0a7a06dc6044203872a2d5c0f4c1f9002d078617a8202831f1ffc3c7865f031e21620abc0b7005a1ffc3b6815714321e6c36d8a3882af02dc3c7802d0ffe1db400797c0816f00b49b38065ae7e0032016c7ff005a1e643b68791041e54bc324815704e200642cb858f0ad246e411f801d03d20e5c8e38065048e02dc3ac81e100d108fe0f287ff0eda08fc006420f8ffe00b40ab85970b1e5ffc107800d27ae4b3c07a8123048200ea0abc2710b2e163c3ff876d24de4f1c4f481572f6d09c600c87ff04db08a4012426b872e5882129d3d7001907a62c987ff27c251047e582532b66014a013c66d243a507c3b696c7004e082c2a381e92a89009e3b085f9004e47040068367001e10fc9eb8b64847f46d49b7866d0f3a3fc43cd934d064a08d48fd8833269a19b4c3791b5136a527c1e9823f04220fbc8a591451c9e112c24041e98eee4d9c29483ce82af19b40138547079e1ecc9f081e92d32055a12ccbfd04b207445b3425983b2075c5198ad500c3165c0d0405980b209f413f851b23fa01940ba872d0c1e057c33b851b23fa019439a800d08be042410b872d02be18a40ba83fd0dee01848e0899d041620ec12c81d71682258c595875308962314062821d287d0966084875919ed018610b91fd02ea01940308ccd179a112c0e580c506862cf2030c00d03ae074422f8ac5067e2e4a02cc49109360964a0b806100b20002132d0631c26112c82f423f847e41a20f1c1e3049d098e099828884b716ac2de811e807b1db42ef803d15f5096624e827f04fa05d2004c0090681095e004826480ff002403f41db8012076a12ac0090ef509460048924849f002416442478012326a11fc009061508f60048bb48477002461e423180125cd2117c00916d508b6004925c845700245e7422980121b42113c009130108960048c448447002419642218012555210fc00912f9086e00484ec842f00244bc421380122652108c00904d90836004899084170024579420980123662101c0091885019600480648403002485741ff80123db20fec009271907e6004885a83eb002421841f3801236720f7c0091ad907b6004840e81f7002407d41e1801231c200bc009002d077e004969483bb0024c0441c980125c220e3c0091c7d071600497e2838700241a541c18012571a0dec0092ee906ee0049512836f002455741b380121aea0d7c00907c106b600483dc835700244d341a9801239620d3c0091d99069600491128347002488c419180123b1a0c2c0091d91060600490d282f300248874177801244920bac00920a105ce004911c82e300248914165801236520b1c0092255057e004905882b70024899415580123b420a9c0092279050e00490ac82830024854413f801235aa09dc0091b1d04de00491108263002484b412f8012429a095c0091afd047e00481ae823b00248164115801238f2088c009224d043e00490548217002486b41098012416a083c00921b904160048f9c8207002482940ff80123f12079c0091d9503b60048dc881d3002486a40c780123a82062c0091c21030e0049008816f002480740b180123f92053c0091c0d027e0048eba813b0024715409980124342047c009225d022e004913481030024723407780124172033c27904fa0002031c1671c35018600480610a8a3b2a030c27f14b5016683d82791dcd0146158811e808300249e640058012001201fc009125100f621e857d00a21902013c7b10ee50096004813a804700243ff800480030024000913717e2009488a802305823f241628f1d1296415c3ec88010f161bdc39491392262182447740238012000489b8bf1004a44543ec802300b2415c4a5878b0f0a1e5c89c802707ae00f452e8a630e06298201ec00905a600f41b7801d0eb206642e896d12aaa20c201ed875148619a4522402786da0dac1df81d730e9009600483e320ad008e0049057004a00240119057000244dc02997fd11e23912012c1071e39008e0048ecf022a44a2000c03f0012000482b82d100120184012912920ae1c2401380230d7e0164020803c80c300240138001004a) (ReplayFast.packedGroup 6 0x6560918ae70039062e12e8ad2830f46740d641718cd6194c3c98783087e2d920aac44b02e9042e0c080e9088a042a0a1c103021e11140ba408181020682098c1fb039604c2060c1430396075c06081fa828704c434e812f167904c60988b5882831bfc37c810e826307440fd412f83a22b12084c51b00c103260b8849902a902de0b183e921f1011e2cb92870af9007605b801d02de5ffa00ec3bf0192006402380b7003a04245138a6f18c62aca084c3bf019202dc00e81cd03a228b2064c019008e02dc00e80c90b8e08ac084812f143628740c382f10742220c0ca8040825f074406441098456008c06484e9033216040e880b7003a28a450e8a6d1441032601180b7144e011c5378019003a061c53e93cf0f56065c61f8cf30b8203240fe836f0419012603a8060808f012409780b7003a289cbff8397245a0db409e814d03320ecc5598047079206b2023c049025e02dcbff8193245a053400e8397144e04f40cc83b315661f240118147028a0db42cb818712b604242528131008e00fc98c9721241a1a5c030861d1b9504c68e98eaa82131e1c084412f803a1fe410d8023028d01260e88049025e0072024c01d0ff602dc19581d1245a012409e819928162872097c0b70e0628b2071c53116c902de00e80b701c6088c0c5813d0642066c2f08a7d071e0e841008199170e191c9e791b503fe04c409787d50fb21e2c3ca954729ca050ca108141094e051c37c8000840304f42e587590a81062e53e838f03f20c849e7835703160efc1d581992da25bf4100878b0261088e2b08223031705742cb90050462062a111d35301722e1c0cc80e32ec200743fd813d028a052c1158b7f28165eccb508a5714f222d42ce80231152517c53f40e3816e007407181d70e060efc5c381990b02171c111839706ae061c02e831a84470bc454140e3816e066c00e8ab301c6234210dc01d0fde61aa08ec19b01c7174408f40b78336007405b92cb01c6075c3fd8703077e2a0ca2381992fa6502a071c01d2596066c53e951d14ba2acc1c7959d003205a4405974d073e46e40208a9701c624249289463154203940d58199045a169c44b8eff00c1038e0cd8041152e58043a887590332163c11140b7816e0efc0eb8a6e816f0074532838f0f56066ca23801914de0664381858114ea02dc10d8a68816f29bca2381990b0200741c78a6d004626c200ec11d156e2a043d6801d077e2ac405b8b8725da4d4c0cc85c30b02094453983d12db60a2c0719117007e138c54d4251803a0efc55880b726a6047455b951d14c20db42cb90051016064c459814500862bbc01f8aa50cc22a6a00ec16f003904763b483bf04a229cc05b815d15020474115835705e204c48da9264823b04743b48231077d04763b483bf04a6094453980230b2e0954540822b2e220bc408e4253803a5d8405b4251a59602da11fc43300c108ae1c583971501082e34c820a8437174c10d41b18a5606c48fd42238ba247941108830841f07e41114085810a0182105c399000107a627093410df2615a0f0c5a5023d06fe23b8060836f022403041a184461ccc12b416b98e6014a030c16b004608ac0308a4900c209445e1822b0342165c25b8280834305ac128806125962f0a030c061037e09440308bab02d65d845c393530456006462b8ca9017201f42c08ca7285e23344549559036e03640f0406184560684030827083431ff40f4806103420e840b581d703b2281cbb08b8704ea066487d929f2ea507a60308251047d01861288061178a0944107806184a608ac105807d00c22cac5978b350b020e3c53641a184a206845cd822b003207a403e820b190e322427d945d119e242c63f9515191d07a60d0828914cd05ae115816b152205ac0e88bc7001a26740f441a182d60684657816b03420a14671428983b208aa142c1a1071e09de37b824790020012101c6970001068612892cb1756094496581a104561fe41c787ab048e080c94e922d27962efa13ac2eb05b229620d0d2cb04ea08aa0b5c01909020684115816b03a2075c59a81bf15861ab41d387eb00fa2caa0b5c22b050a07440b58bc5170e09da0b5c22b0e06084c0b54285850a08ac0eb81a116690a1611581d7050a0a24597416b8456075c0e8816b04162b0a144c22b03ae07440b581bf166a2b0cb6b807d0f825c1a0d0c22b03b2074414281a0831b06b450783d307a206348dc81450296348a143c14b001906862cb8bc503422a3a142c5970456074438181a1041d0a060ec8a8c84ef075c59a427583a22f12138c1d9151d094e0eb822a84a30744115ccab19be09445e08253071e07e41288bc1032e0e941158ce103962cc42cb821319b2172c3ac8c3f1106322c177836d2a4e2a545059845095509461158ce10046051c12882d905d631846818a8a84a308ac6708cdf04a2322c011814705e20e841ab838f03f21eacba98cf31112166c435890b24c243ec9ef875119b23334167854884a308ac9658ce08457337c1388275151608ac5e0820b19b20e9c60f854f13b604f46458b3106da4012115d65104e209d454583a72552322c1b6822b0b5a094466f427584ee09c413a87ad170e3364140890921f6337a140d353017222a4928924f1916547491688b318c205145bf8941036d09de0e78bc084eb074c5984271871607e2129c1cf1515)))) (q (q (ReplayFast.packedGroup 6 0x51e21b8060828710d403041418b260182094c5df169101ee641814700f604a209fc213003904a65f68127872e0012087cbdf072e006477f802317d502460488e5e81f319c4030408381060072077c0f901b3049c00e40d780a60fac0ca40c588ee018406280d7021e385a06bc445089a3852062c477018a0182027c04f1c39031683c8e19088e41ba031c063007902ce0ac81d103962d3a048d17308964572044d17b1cce112c8b440678112024403381748147085c0338c1b034d018e031816702f50246044806704fe41c2044cea51dc609ec0c240819d52420c24e906e8063008c3368161094a1dc4102924b29ba055c01880892f8e47548e492d52aa101a649e80a2807700640944017802e008c0404017801a02440408d03002e231c1174017805a02440408d030336047c2e8807d03ca005c0778e772491005e006803513460244040899d0336047c2e8807d01b2340c09e801901ee02ccbc396cd064a04b426f851d08823064ba2803b002e09549e486c705b201a200bc1d70d8e107c00b403b828e035c1358017802e03149dd803a81af006416c825504d601a458386cb18b502ce016800d0336047c2e8899d2d3a00d44d18091010203649658d03027a170403e80d710161e7472e974519aa1474030879d0166051c32380b721ea1c1482140b3b00e01ec00c9247119e194416c80692602228c63340918166024209acb59071e2c8a059c209237215e405984d68253093401240ef9cee05aa06bc2450ce24c22040c08101b25b5c4008019005a0654065c241035d020604080d7025202ce0a08194812301f4a88802c81030204048409f98de2e5c63c4091801a04a4065802d025a2a4c09a802f1346291c043899d003209040d7880101221aac5768ea3027d024600c812d005a09040d7880100a602cc566408183360204030851b1002047c2e88019001a01f407b802d035e08740438195048e032c01a93552f0e08d452389a3027e0c841f690891c3e3ea416d9076810301f4220851d028201f48e0819b023e174400684412c12267401a969d0102014c4d193d7148e00b437b85a7003204fc077826104d20b1c73b814302e20dac048820d07e6027a0a1c1af2f0e1cda040c01901de02020a0c19b023e1744006802f02422dea09fc9b507a504ee0e785528267165c4d995b7132504be2ca806080eb018403a81aa801f003c00e410ba1020fb404740ed9cc2111c8af40bb817640f4aea40e782860fcc08540a3971a08cc228407f936e0182027d085089641ca00bc0930001003e00b80ed0a32039c0068041032a00b400785b11306013c02588010eda5e5c584401781ce174c03f80170b2e061c110800f0486294a00bc0e70146174c076807f025e12a400b82dd03c6163ca1097cb0eba1eea097c0ed0a32145c03f8b630c32005c00c85d300fa014c09986c7025e163ca1397cb2f0e3c143dd89ef0d1e097412f94ff17722e2c4ab413381da145c4e5812fa3f606f203fc01701da146400c80e70ba601f403f81870082003c09181e50b62013c069804b009a5e5c124824f06d62ccc1e78b8b05ba0852091c5d3001e08f203fc0e70245005e00c802500fe005a08cc209095d043e836844b20f104362c791c3135d03b609680e7806201044e486bd00822724c1140b188f20182057c13f02764e94384816480cb589402cc1d7025d00f60328229000200f41bd80af00c202c40fc802501ce58dc02c873502ee0612073c00d045207e4012806508be039c2cb8b9307b224cc19f82430ccd039e114800106f606f461581d72b8502be032812d00ca146c00280af0452000402981950b16024c33882290002014c0ca858b16e2024a058c12d00c9029e047870902a5019600e80a70232019400e40a783da0314076803d04de0004053824d277612a439887330a2a083c03040938282057c387815a812303140aa810e80cb0434063403d818a09f4076403b821e0414058815f2ff2031a016c0e7001a028c0178187007a070401d802d1002177c3b681b9012206a4b2a813325821e82016c00d1726028c006803d007600b4073822500ca4b44335851b2caa1d0c48287a080cb028c006803d007600b42e881ab00de153201ec02d030e00f4073800d014600bc035814503060fac09480650ffe1cd4b2a84a5031901960c380e7001a20043b6965500c900b60d080a301ce024c016806580ca25920d0c0a3001a039c04981830eda1dc40c64093801a00bc61080930ba24cb40f8418781ce003460a80a282fb09740c340e7814608c4006802f007a0dc40e08771007607d407381a100de05f41f580a1026604d4bbf948d155a0ae44a241a1989616c40f0417d84620704006802f025201bc22e84710356098c3f9824e81cf00f4006974d2a3a4b2c0d0884c814700340ca80e7014600f40be837103424bb20bec03d01ce065400681a12e99039e0be8195001a00f405081cd01b6039c4c697fe82fb028c0ca825b001a06cc0a2814b02fa00f40508aad039a0ae415e8af1003a28dc18181fb03261db4a4f41fb8fce0d4ca4f41cd832a003401e867d249106ce0518195001a00f41b880a103422ab43b8800f060625120c0c7331001041e0ca8d23032d028e0d68195001a068401e409f8146250c4cb809f0302041c0dd835883432f9c0d9419993a620020cbc8a12ffd) (q (ReplayFast.packedGroup 6 0x4d5431280390cfe054c7d28743036206ac08f80490b62010c0ca404d8e86034402980fd007218947d2800726aa005433f8153036203941f580d301aa051c025804d2652014c050801703960924084807b00a2047c04a85df014a0cdc24b40e581fa0652028c07b1002014200ac0150292053a068c0fd000e4d5431280390cfe054c7d280b50e8606c40298107002a051c091811b0bba03440cb825b032a07bc08b91c281a3004c523819b01ca0342091c16500c205dc08dc00d01e306a40ca819b01e1041e00381ab26a903f600393550c4a00e433f80750e85001e003800c80a31bc4028404395a6470a003c0fd00f6048c00a8625007202d43a181b1259e14fc0b881a900fa096c2d880070952010c036812b00a6065400c81f3238601a48ce819912ad010e00a81a9008616c412d807d002a014c0ca8dcd2386041c08bd19d00d228da021c0430372014c0d3968f031607ca003c0b50072048c00a81a9259e05c429f80fd00f61d0c3128f4105ba045c282811b000e04a656981b8822f01b400e40fd824602d400692cf02e2189401c818d0246005405a80fd04ce014c2308af7035201f47a081e101e3041c07840fd8a7e099c0298123002a02d401c86250352065403e81b9064a05f456940d18032463400b93bd0252200205ac62500723e943a1822100e2003204ec79d23ba200201ec17700f50086a7f810c8037087401640039c1e27e40018e050042006c1418e348037383c00d807b0dfe1c3c71b80d11c65006e0108dc7003602740018e05050638d437b83970169006e0018e0500420a0c71a8dc70922126c00d8e310c4a00e433f81088043371c04e82791c1d000e125803d00060084023809d06ea0ddc7168e21058221b2010c00301a209240164003800638c471b824b1c1e371c2ab809b043a349442a91e9015a00840e440039c6e383c1258dc700a6026c30f8d2510aa47a40568003004200ac2488e2f08c619fc719810902b10346707809d1b8e09e407e8e3500a6034471886e70e26126c03d80b50e521002068c09d0e5601ec3888e3b01a207fa07ece0f013a371c13c862f0d021c8c08b81c501fa375c2678bd902f21bbc70284a9058a026c71785d7032103f608b87230d02383c04e8dc701fa05e40e692a5003238ec3ec81ff87b638b20e2c7230c2607120bcc6130e46516208bc7230c26383c04e8dc704f238c408b817900060716248945882f3383c6e38e31022e0364391807b0e3638ec3408179104247d40c8ce2d1c1e027413c97e9050638146f983750bc905e616284d2822b04542258178821b0714086804682230024088870502c5057e0af817703f10436086901682b31c1403d410d86ea0dcc7fb401180f60044279892a81c714ac3b6810c803f038c00f4095879e2e2c37980948287050c0ac80b0826f527c1e9819102f2126409b41fd96fe135a0fbc0510e6e01ea0e5c061037e054c9aa41c38c5e25ca0c9c087003902160428192834711a439c807a8313057c03d41058b5259b2035c1d3002d011e023806b020902ee03d815f041d01ae0ec806a8047008c03d4099821201ea035c017017602645cc81930176005c04c8b99027e2ec4023801900d6021401f8bad2fa64c02095c0d3032902660c48099002e02ec5db4099872e0262082c12b008d026608280988177074402340998132062409f80ba83130764023409986ae011c04c810503a22eda082c105008d026602380990257041405d4099808e0414190812b03a2062404c9067293e011c00c802300f6096c00689d3027a1ba49e484ef175d026604c82110f161d640d14189808e074419083d3079e008c023801903b201ec006813d2792140427784fb010a2ebc0fe8bac8257011c08281d1176104160ec8016808f070c0828c01031232041ab876d04022c8c1b7859704d604ac0fb852d03962eccbb0935325da0574802978d1fe601c402381b701be26aa0fbc20109d22c8a0c4c18903962eca0c4d2cb038504160c4820d03120b9410e81c303962ecc9a98fcf2ec252a46408c5b03ee09ac08241c38312006466181ff18020b9466081c319024a0c2fd41c3831208340c481ff18020b941b681c31981083e0bb8185847e06120ffc18903fe08360e98b228403074c0c441ff9986072c5d992ed170e0e7c65c836f200a04f40d98cc08397073c0c4c02d002e07fc0e58b2306de020c0c48195035a01c406683ce83ff005c05d81d786d6165c04193828397072c0eb8017176507f60e680db01b101ee651807a83f714ac08641f9828208fc03041f5a67a263203dc01700f503de11f84d6811b03dc04641f181ee365a0d3c0f7034d07b607b8522825b03dcb9540f181ee03c200ec12d0039059e0b3801c8213042400e4087810e0072037c06f00390216042801c83c3146400e41cd8a1a0072090c1210039036e06d801c80db01b400e40d381a6007206ac0d5003901ae035801c819f033c00e40cd819a007200bc0170039011ea50804682530f3409441b98b6206e201ec273007906ce3f78c1e834f110429241a1888210820c6c441084d061e220842280c311ec030418588e601820bdc50900c105de287806082e3105403041678a2201820b2c66f00c1057e3358060810f021c03041598cba01820abc46d00c10556238806080df01bc030407380e601820a9c58d00c1) (ReplayFast.packedGroup 6 0x1c0c34153800e068205ac0b50025004600380110025024e0498012815f02bc00940a7814e004a02cc00700b1019600380648153001c0548012829f09dc009414783d2004a09bc2d7002504d62ed80128147001c051801282670b540094129800e14ea055c0ab0025025604a8012824b369c009412394da004a046c013000e023203ec00700fa004a034c013000e01a2033c00700ce004a08fc013000e520208ed2470025046e00387a48093012400941198e0a004a08bc2e900250456175801282270b9c009411185c2004a087c69b0025043637c801281d71c3c00940e78dfe004a06fc697002503760038d2b0025035e0038b3c81a7001c41d40d1800e2f32060c007192502fe389801281771c2400940b989ca004a052c4f70025027e38c8012813313ec009409789fe004a045c00719cd00fe01f8012807300e4009406d8c8a004a031c5050025015e3fc801280971b1400940458e3e004a021c2d90025003e007801280831c84009403d800e319201dc00717a100c60038013014a082a009c03b0025009600d800c804703cc0898102803705749c881f48027010400d801300462d6a009c00700362cf400c8b590f52004c58a83831236242c9ed80150b9a04d492287512842153c5a74013804a066cba48007003600c45a78b59004a008c5ad87a902d21dc459e85e10032004c1cf83c7160e04d405f8b47008608fc0a080d1017600f42be80330a6216cc0fe404380323bfa018c11d0049006e00380250b2e008c976839f170e4d4c00c8013003600c40218d131076303429d87a906de3fcc918898d027a037c06e809f017e33fa021c025003600c4021836f06da30442a782588087009400d80310b2e4bb41cf9353269648c409e814b028a06cc5bf8d23020e31dc6088d072f6a06da018c0070b2e008c9a980b9170e057467c8d1518260dbc7f9978d2462263402b81b701be226c6844025802607640228013004a1d44a9081cf17be1d645f44025800e0114009802300960db40128be9179a2fac1cb85cd242a244c45e80430062077c5b74043800e008c5f58be90f522f3400c80131b9e2e4405f8bd709d2010c61b8bde8097008c00981cf000e2fa45e68beb0b122e8a021c597007a010a022c0130082012a021c161047e17740c480bb03f21dc41b68e5105561162020c1d9002500ee0e98012804b073c009c019005a004c01280428027001c009801700760e640608229000100ee003801700ca00b4011804100260e5c01d836b008a026400a80630356011c0368ba901d5018e003801700ca004c1cb803b008a0264006813d004602cc9808eff2b96034a022c02d06d6005c0118015026d00ee0098397005a01040d7803b02120054073403b802a011400081bb07e605d424e80c6806b007404181308027004c00b80250261004e0098035002e04c2009c00d005a005c0098071026100960038019027e00b40068083029608bc00e803b013201140c380248087003401a801300e100d60168083003a005404c8195001a05140a5821d0032263406b83eb012e011401a804300c639a4a38808a819b003409580cd131904260c9802c80ef03544d7400380ee09941f3800303ba112c87040bb828202ea083c00719ed03ae1e98076800f089c003401f803e03aa030c7d9001d002e2ef800e800f002c003806080f7051c0584025804a01ea07ec6f71f2503ee37b81c281e31bdc092409d8dee0272077c6f712e5039637b81f081c71bdca5140d3821e01ea068c15f00f502f637b81ec816b1bdc0cc40118dee0042018c03100f502a637b816a814b1bdc35c40a38dee13c204ac6f72805023637b923480fb1bdc71240698dee56aa033c6f72b35012637b8466808b1ccc03d40438e4e01ea020c66d00f500fe37b86ee80731bdc37540358e6201ea007c6f71001002e007800b02f600e400680350082067401680f1009208ea01cc00b0072089c09785d3002a0a1c104803f04b6051c4f29787016100e6039803e8017174c1138015001e019c0d38483096a07ac16e8039008200fc006800b0086060c09440438072174c1138015001e019c0d38483096a00fc0058041033a16dc110825b00fa0b740f58019011a060402284cf170a01a40218a36811b002c0d385dd131604ca022d3bd001d00e60078039044e174c00a8067034e120c25a82dd03d61774006802f011a10ec0228ad30556093a01cc039000a01f40078047072204ea01cc2270ba608840068015001e019c0d38483096a17740c0803901c6078c0164039801e03ec03e803880cf089c00a82670379018e80c80bd1c1900960318067004a112c39a80a2811741dc70f844b211101de08a81a480eb01dc0458719011d01862e9811880ab4584839871922b5014621d80d509ad00860108046809b0e3c101404b839e2b2a021c5bd033653fa004c11100121c64384815a8073011c1c88130802b00e40038743265200640268007113200e43128fa526aa005433f8153016a1d0c0d880432b365164bf084a70d0601440258061028e012402a84dd01de0bfc0f68017008e0f3c03a4061930602a2025c05102a65f8434194592b3606ac0a981470092012c0308019023e5e8402385b10336553c8ce807583320432028c01500a2348c03a819680a3516416582cd040e08144c1949d2469010e02682a9000e))) (q (ReplayFast.packedGroup 6 0x11c1e781c680470744010c02500b20064002811d119e01bc274806b0051006e00b806e800b006c01f801700de008c002801b007e014c0548681005a019c084812104b6003400b8019025e1ad4066814505fe00841e780b4807f00fc08a80bd02060e2c0234023805a06540118086800b006c01f805101421b8400a800d005a001400b807100dd001608a80bd0009014602a822900bd00fe01f80510071006e004816700ba006a000c00131490046040801080df0004098406b843e0042034d3410021019629c801080c7113c00840618816004202cc5c50021015e0008c9e80ab043c008405181720042024c0a5002100fe04c80108073000468340378002344a018c001182100be0008b588057000463b402980022f8a012c00117d1006e004801b02ce002c017802c804706dc005401b8012059c0aa81570046002c00d980a80470004004813b02cd00760a680368013002400e8025003f000409d401d8012002e00081d91f6500260008017007200c400e80110016005c00c80090092008c0d1801f00022dcc009824103590026011800b002e187c01f802902a60144008801f014a00ac370800920fa3a9c8368fe9081a102c04d8b6d015a08dc41088411f4500261f6800880a30044052800b01b2031406d804324da015201fc61f023d00ae1148111014641ea011c011014a0064015810b07da0fcc0114029805205240a884db019e01da014c5d1020a00a402884d513061594a13402b80220064052802a8073033c06a800d131a04c201ac001311604c2018c20901ed00ae08190810f2a03f2011c79501d1007e00880a5022601b483c400b8002073c0da80350059001601f8ea68003004403c80390002001408180a500b10006002807900ae002c011800b0002001403c818f0022010c08980a5013203e45fb40018022001406f8079000201a402b8031003e045408980390c2601f4057811f0d061a1c00a80a7016a003c3c1879307920184946802b01760322015c163018605cc07980ff013600ac42081e68073015c005800500f2008e0048075002606b200fc011006201e400a8005020605d424c80c6800b00140118031003e00b40178026803f00140038058800b00b4008801f00f200143c3864309be03e401c8125008d00e6008803900ca00c400a84df00f2015c06f804328420034637813d1b9500e6008801f01be01e4000803900d2018c0ca80db01c60162032c02d002201e400f80f90b0e048c023406382aa091407240618bbe57d416582390431007e030801101be01e4000803901ba00c400580150282007c03781ab1ced0186008800d027a037c03c800100720374342811f09be015c01180e31b9601340d580b31cee002c04e404d81aa55fa01cc01109be037c03c800100ae008c30d86130016027400f81410b1e1fb4059402783b2009a017c039000e00ba013c1cf03a62b2a011c397029e004400b8097022a066c2f08047071e0134005812500ce190c01180070282007c04487b3004d008e0088017012e008a02fc3950001017600882290155016607c802c807f0044331907a807b00344c68083025500ee008805d028d00e60038060805f04bc0db802e8067004404b821d022e04b470b402f802a02c2008c011005e0764083402f802e00bc0088106805f00440e8803a802300440b7806500d6004601780d7005e00cc02b800b001a0e5c0a2814b039e03449a992ed0036348c008808b017a00f4025808f01de02da019c02f09d204a40698057002e0344006813d072e1d6402387ab187e22e404280c0805f003409e802f029a034c0238057281500be0ec801700b1007e3d0879d0eda003a005c1270f0a002c01c803100fd002e0938797024e00c400f80330f2a002c0e08007017a00fc11f857d001a00bc371403380f6049c018801f0f2e1e54006813d002e04a41cb87e900720d540e093d7259e003c016836b02da09040ca8033008e1eac8da81e5310e024c3df80b3121e1d64ac44033827203d200fc01f002e00e403d81090066017c0594033814a019200fc12703b21e5c007808d0022025c03181cf03a6034406b976126a61e5411f81f9030a00cc039817f2722007a046c397004501fe00a942080f70dbc0164037806e056203cc391008d01be037807a80ab015408c9158807300643c0878f0f161e4401c82290c36047c00a80790c36037403396992db225542e88151011a067c0dc81fb032901e609a8d748073006400693ad0c461e2c3c787910236595401c80c5012206fc04f80bf01d900e601c8052807f001c03f403983ee00e4267819480731a340718143007201e401f40898c360372024c26d00a600547849501009204dc8b480e722d62f6414d8194809309b400a81db2a023c2402980491de203ac0738eef1de61864044816701e2090c1f3954c811318bc34680fb05760252024c02d093a09b400a81db1e12012412183e722110126065849d22f6182c0fb826d043a0054a8080531e3202240b380491fba18ac080864d103d024604881be81fb0fa4821407f817a005411f807e80c308fc05e401380c2004a005c00b002503ee07e801280eb01d400940f181f6004a02ac055002503be0788012809b0134009409d813a004a072c0ef0025001e00380e50025038e009800701c500260048012817b004c00380bc82b3) (q (ReplayFast.packedGroup 3 0xc00580168007005c0028b87000e00240ec8039007600da000c01f00a201bc09f80050026038c006813d04120004010804903a200dc00186bf021a0134031898d0856033c4584003800a003409e813f0042074401b8065117623ec0088001075e00640218049008a04cc3218031006a020c00181ae8027003409e8021000a002403781d1027e00e401b804b00d10046002801d00dd000e34a80050022000c0868013009d000601081d1004a010c0028015000200dc0309070804b010c00a8023004a00640028049000200dc03588f9008201b401881d700dd009601180248003510c0004025801a015c033828b230e) (ReplayFast.packedGroup 2 0xc0b7801b000607540028007000605bc013805b0066045400c8001009200ac0189081001e0f3402389df20c20e8402b4003801600bc00180010056007c2748037001a00e40288008801b00ec002400b83b2005c011400981c200f401640018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36825 : (runProg 6 (evenMask 217) (s36825,get4 s36825 0) p36825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h32 h70 h78 h81 h82 h88 h90 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u18 := (R u82 Z883 82)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z3314 u96 96) u112 112) u126 126),Z7595,(R u1 Z3 1)⟩,⟨Z959,Z4737,Z959,Z959⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5368 u93 93) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z6805,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3595,(R Z7677 u88 88),Z183⟩,⟨(R u82 Z1126 82),(R (R Z4857 u93 93) u126 126),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u45 Z1892 45),(R (R Z5658 u93 93) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z6916 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3854,Z7761,(R u16 Z358 16)⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),Z4971,(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2066,Z5839,Z2066,Z2066⟩,⟨Z2845,Z7099,Z2845,Z2845⟩⟩,⟨⟨Z605,Z4220,Z7850,Z605⟩,⟨Z1487,Z5215,Z1487,Z1487⟩,⟨(R u43 Z2243 43),Z6538,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3082 124),Z7283,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7628,Z35⟩,⟨Z995,Z4776,Z995,Z995⟩,⟨Z1778,(R Z5452 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z6829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,Z7693,(R u65 Z232 65)⟩,⟨Z1159,(R Z4884 u112 112),Z1159,Z1159⟩,⟨Z1964,(R Z5701 u112 112),Z1964,Z1964⟩,⟨Z2757,(R (R Z6973 u70 70) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z386,Z3885,Z7778,Z386⟩,⟨Z1360,(R Z5006 u93 93),Z1360,Z1360⟩,⟨Z2098,(R (R Z5868 u112 112) u126 126),Z2098,Z2098⟩,⟨Z2866,Z7147,Z2866,Z2866⟩⟩,⟨⟨(R u109 Z657 109),(R Z4364 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1573 32),Z5252,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2311 45),Z6616,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3102 124),(R Z7505 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3471,(R Z7645 u88 88),(R u1 Z100 1)⟩,⟨(R u82 Z1029 82),Z4795,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1837,(R Z5489 u112 112),Z1837,Z1837⟩,⟨Z2626,Z6850,Z2626,Z2626⟩⟩,⟨⟨Z320,Z3719,Z7723,Z320⟩,⟨Z1192,(R Z4926 u93 93),Z1192,Z1192⟩,⟨Z2018,(R (R (R Z5745 u93 93) u112 112) u126 126),Z2018,Z2018⟩,⟨Z2795,(R Z6997 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u26 Z475 26),Z4024,Z7797,(R u26 Z475 26)⟩,⟨Z1399,(R Z5034 u126 126),Z1399,Z1399⟩,⟨Z2197,Z6140,Z2197,Z2197⟩,⟨Z2893,(R Z7229 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4548 u93 93) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R Z5280 u112 112),Z1590,Z1590⟩,⟨Z2329,(R Z6714 u70 70),Z2329,Z2329⟩,⟨Z3183,Z7531,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z162,Z3547,(R Z7661 u88 88),Z162⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z4824 u126 126),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1874,(R Z5554 u112 112),Z1874,Z1874⟩,⟨Z2666,Z6874,Z2666,Z2666⟩⟩,⟨⟨Z342,Z3774,Z7741,Z342⟩,⟨(R u32 Z1216 32),(R Z4947 u112 112),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2050,(R Z5810 u112 112),Z2050,Z2050⟩,⟨Z2827,(R Z7016 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),Z4088,Z7824,(R u107 Z548 107)⟩,⟨(R u32 (R u26 Z1424 26) 32),(R Z5056 u126 126),(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨(R u107 Z2226 107),Z6430,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7255,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4673 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 (R u16 Z1631 16) 32),Z5299,(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6753,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3260,Z7566,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7599,(R u1 Z18 1)⟩,⟨Z969,Z4743,Z969,Z969⟩,⟨Z1731,Z5391,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6810,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,Z3615,(R Z7681 u88 88),Z187⟩,⟨(R (R Z1145 u70 70) u88 88),Z4870,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1930 109),Z5674,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R Z6953 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3873,Z7765,(R u16 Z362 16)⟩,⟨(R u26 Z1313 26),Z4975,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2076,(R Z5846 u112 112),Z2076,Z2076⟩,⟨Z2850,(R Z7109 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z612 u80 80),(R Z4236 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1519,Z5221,Z1519,Z1519⟩,⟨(R u43 Z2249 43),Z6560,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3090 124),Z7288,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7632,(R u1 Z40 1)⟩,⟨Z999,Z4780,Z999,Z999⟩,⟨Z1782,(R (R Z5462 u93 93) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z6838,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3680,Z7700,(R Z244 u70 70)⟩,⟨Z1164,Z4890,Z1164,Z1164⟩,⟨Z1981,(R Z5719 u93 93),Z1981,Z1981⟩,⟨Z2764,(R (R Z6977 u70 70) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3983,Z7783,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1382,(R Z5011 u93 93),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2871,(R Z7203 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4404 u112 112),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u32 Z1577 32),Z5257,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2315 109),Z6638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7511 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z7649 u88 88),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),(R Z4802 u93 93),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1852,(R (R Z5501 u112 112) u126 126),Z1852,Z1852⟩,⟨(R Z2650 u60 60),Z6856,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z325,Z3739,Z7728,Z325⟩,⟨(R Z1196 u88 88),Z4931,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2025,Z5789,Z2025,Z2025⟩,⟨Z2807,(R Z7002 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),(R Z4031 u112 112),Z7809,(R u78 Z492 78)⟩,⟨Z1407,Z5038,Z1407,Z1407⟩,⟨Z2204,Z6218,Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R Z7233 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,(R Z4604 u112 112),Z776,Z776⟩,⟨Z1616,Z5285,Z1616,Z1616⟩,⟨(R u45 Z2334 45),(R Z6722 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3234,Z7535,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z167,Z3563,(R Z7665 u88 88),Z167⟩,⟨(R (R Z1094 u81 81) u93 93),Z4841,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1878,Z5566,Z1878,Z1878⟩,⟨Z2670,Z6882,Z2670,Z2670⟩⟩,⟨⟨Z346,Z3799,Z7745,Z346⟩,⟨Z1220,Z4954,Z1220,Z1220⟩,⟨Z2054,Z5819,Z2054,Z2054⟩,⟨Z2833,(R Z7025 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z557 107),Z4100,Z7829,(R u107 Z557 107)⟩,⟨Z1447,(R Z5197 u93 93),Z1447,Z1447⟩,⟨(R u107 Z2230 107),(R Z6454 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3019 43),Z7260,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u82 Z928 82),(R Z4688 u126 126),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (R Z5305 u112 112) u126 126),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u49 Z2491 49),Z6757,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3264,(R Z7572 u88 88),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7607,(R u65 Z23 65)⟩,⟨Z980,Z4747,Z980,Z980⟩,⟨Z1755,(R (R Z5410 u112 112) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6820 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3632,(R Z7685 u88 88),Z191⟩,⟨Z1151,Z4875,Z1151,Z1151⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6961 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z3877,Z7770,Z366⟩,⟨(R u26 Z1320 26),Z4995,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2082,(R Z5853 u112 112),Z2082,Z2082⟩,⟨Z2855,Z7118,Z2855,Z2855⟩⟩,⟨⟨(R Z616 u80 80),Z4256,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1526 26),(R Z5230 u112 112),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2272 107),Z6586,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3094 124),Z7490,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3432,(R Z7637 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1009,Z4785,Z1009,Z1009⟩,⟨(R u43 Z1793 43),(R Z5476 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z270,Z3686,Z7706,Z270⟩,⟨Z1173,(R (R Z4896 u112 112) u126 126),Z1173,Z1173⟩,⟨(R Z1992 u70 70),(R Z5726 u93 93),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2779,(R Z6982 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),Z3996,Z7787,(R u1 Z414 1)⟩,⟨Z1388,(R Z5024 u112 112),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6054 u70 70) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R Z7215 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4500,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u32 Z1581 32),(R Z5262 u93 93),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),Z7521,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R Z7653 u88 88),(R u65 Z128 65)⟩,⟨Z1057,(R Z4811 u126 126),Z1057,Z1057⟩,⟨Z1859,(R Z5521 u93 93),Z1859,Z1859⟩,⟨(R Z2654 u60 60),Z6863,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z331,Z3760,Z7733,Z331⟩,⟨(R u32 Z1203 32),Z4936,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2035,(R Z5794 u126 126),Z2035,Z2035⟩,⟨Z2816,(R Z7006 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z503 78),(R Z4044 u126 126),Z7814,(R u78 Z503 78)⟩,⟨Z1411,Z5043,Z1411,Z1411⟩,⟨(R u43 Z2213 43),(R Z6354 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7237 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4624,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R (R Z1620 u93 93) u96 96),(R Z5290 u126 126),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6727 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3238,Z7539,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z175,Z3570,(R Z7669 u88 88),Z175⟩,⟨Z1099,Z4845,Z1099,Z1099⟩,⟨Z1882,Z5573,Z1882,Z1882⟩,⟨(R u124 Z2674 124),(R Z6895 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z350,Z3816,Z7752,Z350⟩,⟨(R u26 Z1255 26),Z4959,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2058,(R Z5826 u126 126),Z2058,Z2058⟩,⟨Z2837,(R Z7033 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z576 16),(R Z4115 u126 126),Z7834,(R u16 Z576 16)⟩,⟨(R (R Z1460 u90 90) u96 96),Z5204,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2235 107),(R Z6486 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7266,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R Z4703 u112 112) u126 126),(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5319,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2507 113),Z6763,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3272,Z7578,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z7617,(R u65 Z28 65)⟩,⟨(R Z986 u81 81),Z4769,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1771,Z5423,Z1771,Z1771⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6824 u88 88),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7689,(R u1 Z195 1)⟩,⟨Z1155,Z4879,Z1155,Z1155⟩,⟨Z1956,(R Z5693 u112 112),Z1956,Z1956⟩,⟨Z2749,(R Z6967 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z370 16),Z3881,Z7774,(R u16 Z370 16)⟩,⟨(R u26 (R Z1329 u18 18) 26),(R Z5000 u126 126),(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨Z2091,Z5859,Z2091,Z2091⟩,⟨Z2859,Z7138,Z2859,Z2859⟩⟩,⟨⟨(R u45 Z638 45),Z4336,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u32 Z1534 32),(R Z5247 u93 93),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2300 45),Z6598,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3098 124),(R Z7501 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3462,(R Z7641 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1019 82),Z4791,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u107 Z1827 107),(R Z5483 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3710,Z7716,Z300⟩,⟨Z1188,Z4921,Z1188,Z1188⟩,⟨Z1996,(R (R Z5738 u93 93) u112 112),Z1996,Z1996⟩,⟨(R Z2784 u126 126),(R Z6991 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4008 u93 93),Z7792,(R u65 Z449 65)⟩,⟨Z1394,Z5029,Z1394,Z1394⟩,⟨Z2177,(R Z6072 u70 70),Z2177,Z2177⟩,⟨(R Z2889 u88 88),Z7225,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,(R Z4524 u93 93),Z750,Z750⟩,⟨Z1585,(R Z5267 u93 93),Z1585,Z1585⟩,⟨(R u109 Z2325 109),Z6706,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3173,Z7525,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z158,Z3542,(R Z7657 u88 88),Z158⟩,⟨Z1067,Z4817,Z1067,Z1067⟩,⟨Z1867,(R Z5536 u93 93),Z1867,Z1867⟩,⟨(R u124 Z2662 124),Z6870,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z335,Z3764,Z7737,Z335⟩,⟨(R u32 Z1210 32),Z4943,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2046,(R Z5802 u112 112),Z2046,Z2046⟩,⟨Z2820,(R Z7012 u70 70),Z2820,Z2820⟩⟩,⟨⟨(R u43 Z531 43),Z4064,Z7818,(R u43 Z531 43)⟩,⟨(R u26 Z1415 26),(R (R Z5049 u112 112) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),(R Z6402 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2965 26),Z7249,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4652,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R Z1624 u93 93),Z5294,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6739,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3246,Z7556,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z179,Z3589,(R Z7673 u88 88),Z179⟩,⟨Z1109,(R Z4852 u93 93),Z1109,Z1109⟩,⟨Z1887,(R Z5580 u112 112),Z1887,Z1887⟩,⟨(R u49 Z2686 49),(R Z6907 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z354,Z3827,Z7756,Z354⟩,⟨Z1296,(R Z4964 u126 126),Z1296,Z1296⟩,⟨Z2062,(R Z5831 u112 112),Z2062,Z2062⟩,⟨Z2841,Z7086,Z2841,Z2841⟩⟩,⟨⟨Z589,Z4196,Z7843,Z589⟩,⟨Z1477,Z5210,Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z6518,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),Z7276,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z953,(R Z4732 u126 126),Z953,Z953⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5336,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2512 113),Z6797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u32 Z3279 32),Z7589,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7596,(R u1 Z4 1)⟩,⟨Z960,Z4739,Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5382,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6806 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z184,Z3596,(R Z7678 u88 88),Z184⟩,⟨(R u82 Z1128 82),(R Z4858 u93 93),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u109 Z1918 109),(R (R Z5661 u93 93) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z359,Z3861,Z7762,Z359⟩,⟨(R u26 Z1308 26),Z4972,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2067,Z5842,Z2067,Z2067⟩,⟨Z2846,Z7102,Z2846,Z2846⟩⟩,⟨⟨Z606,Z4224,Z7851,Z606⟩,⟨Z1488,Z5216,Z1488,Z1488⟩,⟨(R u43 Z2244 43),Z6540,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3083 124),Z7284,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7629,(R u1 Z36 1)⟩,⟨Z996,Z4777,Z996,Z996⟩,⟨Z1779,(R Z5455 u93 93),Z1779,Z1779⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6831,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3658,Z7694,(R u65 Z233 65)⟩,⟨Z1160,Z4885,Z1160,Z1160⟩,⟨Z1970,(R Z5703 u126 126),Z1970,Z1970⟩,⟨Z2758,(R (R Z6974 u70 70) u88 88),Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3886,Z7779,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1365,(R (R Z5007 u93 93) u112 112),Z1365,Z1365⟩,⟨(R Z2099 u112 112),(R Z5871 u126 126),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2867,Z7157,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z659 109),Z4368,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1574 32),(R Z5253 u112 112),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2312 45),Z6626,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3103 124),(R Z7506 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7646 u88 88),(R u65 Z115 65)⟩,⟨(R u82 Z1030 82),(R Z4797 u126 126),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1844,(R Z5492 u126 126),Z1844,Z1844⟩,⟨Z2628,Z6851,Z2628,Z2628⟩⟩,⟨⟨Z321,Z3722,Z7724,Z321⟩,⟨Z1193,Z4928,Z1193,Z1193⟩,⟨Z2020,(R (R Z5746 u93 93) u112 112),Z2020,Z2020⟩,⟨Z2796,(R Z6999 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u26 Z479 26),Z4025,Z7801,(R u26 Z479 26)⟩,⟨Z1400,Z5035,Z1400,Z1400⟩,⟨Z2201,Z6182,Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R Z7230 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4552 u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,Z5281,Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z6717 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3184,Z7532,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z164,Z3550,(R Z7662 u88 88),Z164⟩,⟨(R (R Z1090 u81 81) u93 93),Z4825,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1875,Z5560,Z1875,Z1875⟩,⟨Z2667,Z6875,Z2667,Z2667⟩⟩,⟨⟨Z343,Z3793,Z7742,Z343⟩,⟨Z1217,(R Z4950 u126 126),Z1217,Z1217⟩,⟨Z2051,(R Z5816 u126 126),Z2051,Z2051⟩,⟨Z2828,(R Z7018 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z551 107),Z4089,Z7825,(R u107 Z551 107)⟩,⟨(R u32 (R u26 Z1425 26) 32),Z5193,(R u32 (R u26 Z1425 26) 32),(R u32 (R u26 Z1425 26) 32)⟩,⟨(R u107 Z2227 107),Z6434,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,Z7256,Z2999,Z2999⟩⟩,⟨⟨(R u82 Z921 82),(R Z4675 u112 112),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5301 u126 126),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u16 Z2455 16),Z6754,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3261,(R Z7568 u88 88),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7601,(R u65 Z19 65)⟩,⟨Z970,Z4744,Z970,Z970⟩,⟨Z1742,Z5396,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6812,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3618,(R Z7682 u88 88),Z188⟩,⟨Z1148,(R Z4871 u112 112),Z1148,Z1148⟩,⟨(R u109 Z1931 109),(R Z5675 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R Z6954 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z3874,Z7767,Z363⟩,⟨(R u26 Z1314 26),(R Z4977 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2078,(R Z5848 u126 126),Z2078,Z2078⟩,⟨Z2851,(R Z7110 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R Z613 u80 80),Z4240,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 (R u26 Z1520 26) 32),Z5223,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨(R u43 Z2251 43),Z6565,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3091 124),Z7289,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7633 u88 88),(R u1 Z42 1)⟩,⟨Z1006,(R Z4782 u126 126),Z1006,Z1006⟩,⟨Z1784,Z5473,Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3682,Z7701,Z263⟩,⟨Z1166,(R Z4892 u126 126),Z1166,Z1166⟩,⟨Z1983,(R (R Z5720 u93 93) u112 112),Z1983,Z1983⟩,⟨Z2770,(R (R Z6978 u70 70) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3984,Z7784,(R (R Z404 u80 80) u88 88)⟩,⟨Z1383,Z5021,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,Z7206,Z2872,Z2872⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4472 u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u32 Z1578 32),(R Z5259 u93 93),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2316 109),Z6646,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3115 45),Z7512,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R Z7650 u88 88),(R u65 Z125 65)⟩,⟨Z1042,Z4805,Z1042,Z1042⟩,⟨Z1853,(R Z5502 u112 112),Z1853,Z1853⟩,⟨Z2651,Z6857,Z2651,Z2651⟩⟩,⟨⟨Z328,Z3756,Z7729,Z328⟩,⟨(R Z1197 u88 88),(R Z4932 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2026,Z5790,Z2026,Z2026⟩,⟨Z2809,(R Z7003 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z496 78),(R Z4032 u112 112),Z7811,(R u78 Z496 78)⟩,⟨Z1408,(R Z5040 u126 126),Z1408,Z1408⟩,⟨Z2205,Z6230,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R Z7234 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4608,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1617,Z5286,Z1617,Z1617⟩,⟨(R u45 Z2335 45),(R Z6723 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3235,Z7536,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z172,Z3564,(R Z7666 u88 88),Z172⟩,⟨Z1095,Z4842,Z1095,Z1095⟩,⟨Z1879,(R Z5567 u112 112),Z1879,Z1879⟩,⟨(R u124 Z2671 124),Z6883,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z347,Z3800,Z7746,Z347⟩,⟨(R u32 Z1221 32),(R Z4955 u93 93),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2055,(R Z5821 u126 126),Z2055,Z2055⟩,⟨Z2834,(R Z7026 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z558 107),(R Z4104 u112 112),Z7831,(R u107 Z558 107)⟩,⟨(R u124 Z1448 124),Z5201,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2232 107),(R Z6458 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7261,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),Z4692,(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨(R u32 Z1638 32),(R Z5306 u112 112),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2495 49),Z6758,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3266,(R Z7574 u88 88),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,Z7608,(R u65 Z24 65)⟩,⟨(R Z983 u81 81),(R Z4749 u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1756,(R Z5411 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6821 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z192,Z3633,(R Z7686 u88 88),Z192⟩,⟨Z1152,Z4876,Z1152,Z1152⟩,⟨Z1950,(R Z5682 u112 112),Z1950,Z1950⟩,⟨Z2731,(R Z6962 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z367 16),Z3878,Z7771,(R u16 Z367 16)⟩,⟨(R u26 Z1323 26),Z4996,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2085,(R (R Z5855 u112 112) u126 126),Z2085,Z2085⟩,⟨Z2856,Z7127,Z2856,Z2856⟩⟩,⟨⟨(R Z617 u80 80),(R Z4296 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1528,Z5231,Z1528,Z1528⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6588,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3095 124),Z7492,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R Z7638 u88 88),(R u65 Z65 65)⟩,⟨(R Z1010 u18 18),Z4787,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u107 Z1815 107),(R Z5479 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3688,Z7707,(R Z271 u14 14)⟩,⟨Z1185,(R Z4897 u112 112),Z1185,Z1185⟩,⟨(R Z1993 u70 70),(R (R Z5727 u93 93) u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2781 u126 126),(R Z6984 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4003,Z7788,(R u65 Z434 65)⟩,⟨Z1391,Z5025,Z1391,Z1391⟩,⟨Z2155,(R Z6058 u70 70),Z2155,Z2155⟩,⟨Z2880,Z7216,Z2880,Z2880⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4508 u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u32 Z1582 32),(R (R Z5263 u93 93) u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2322 109),Z6688,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),Z7522,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R Z7654 u88 88),(R u65 Z130 65)⟩,⟨Z1063,Z4812,Z1063,Z1063⟩,⟨Z1862,(R Z5527 u112 112),Z1862,Z1862⟩,⟨(R u124 Z2659 124),Z6867,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z332,Z3761,Z7734,Z332⟩,⟨(R u32 Z1206 32),Z4937,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2041,(R Z5797 u112 112),Z2041,Z2041⟩,⟨Z2817,(R Z7008 u70 70),Z2817,Z2817⟩⟩,⟨⟨(R Z509 u90 90),Z4047,Z7815,(R Z509 u90 90)⟩,⟨Z1412,(R Z5045 u126 126),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6397,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2952,Z7242,Z2952,Z2952⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4628,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5291,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6730 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3239,Z7541,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z176,Z3572,(R Z7670 u88 88),Z176⟩,⟨Z1103,(R Z4847 u126 126),Z1103,Z1103⟩,⟨Z1884,Z5576,Z1884,Z1884⟩,⟨Z2677,(R Z6900 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z351,Z3817,Z7753,Z351⟩,⟨(R u26 Z1258 26),Z4960,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2059,Z5827,Z2059,Z2059⟩,⟨Z2838,(R Z7035 u70 70),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z577 16),(R Z4116 u126 126),Z7836,(R u16 Z577 16)⟩,⟨Z1467,(R Z5206 u126 126),Z1467,Z1467⟩,⟨(R u107 Z2236 107),(R Z6490 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z7268,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R Z4704 u112 112) u126 126),(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5322 u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u32 Z3273 32),Z7579,(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3353,Z7622,(R u65 Z30 65)⟩,⟨(R Z988 u81 81),Z4772,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1772,(R Z5426 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z6825 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,Z7690,(R u1 Z200 1)⟩,⟨Z1156,(R Z4881 u126 126),Z1156,Z1156⟩,⟨Z1959,Z5694,Z1959,Z1959⟩,⟨Z2750,(R Z6969 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z371 16),Z3882,Z7775,(R u16 Z371 16)⟩,⟨(R u26 Z1330 26),Z5001,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2094,(R Z5862 u126 126),Z2094,Z2094⟩,⟨Z2860,Z7139,Z2860,Z2860⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4337,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1537 26),Z5249,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2301 45),Z6599,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3099 124),(R Z7502 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R Z7642 u88 88),Z88⟩,⟨Z1023,Z4792,Z1023,Z1023⟩,⟨(R u107 Z1828 107),Z5484,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6847,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z3712,Z7717,Z308⟩,⟨Z1189,Z4922,Z1189,Z1189⟩,⟨Z2006,(R (R Z5741 u93 93) u126 126),Z2006,Z2006⟩,⟨(R Z2785 u126 126),(R Z6992 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z455,Z4015,Z7793,Z455⟩,⟨Z1395,Z5030,Z1395,Z1395⟩,⟨Z2178,(R Z6078 u70 70),Z2178,Z2178⟩,⟨(R Z2890 u88 88),Z7226,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z761,(R Z4532 u93 93),Z761,Z761⟩,⟨Z1586,Z5277,Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z6708,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3180,Z7526,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z159,Z3543,(R Z7658 u88 88),Z159⟩,⟨Z1071,Z4820,Z1071,Z1071⟩,⟨Z1869,(R (R Z5537 u93 93) u112 112),Z1869,Z1869⟩,⟨(R u124 Z2663 124),Z6871,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z336,Z3767,Z7738,Z336⟩,⟨Z1211,Z4944,Z1211,Z1211⟩,⟨Z2047,(R Z5805 u126 126),Z2047,Z2047⟩,⟨Z2821,(R Z7013 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z542 107),Z4068,Z7820,(R u107 Z542 107)⟩,⟨(R u26 Z1416 26),(R Z5050 u112 112),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2223 43),Z6406,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2966 26),Z7250,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4656 u112 112),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u32 Z1627 32),(R Z5296 u126 126),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3252,Z7560,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z180,Z3591,(R Z7674 u88 88),Z180⟩,⟨Z1110,(R Z4853 u93 93),Z1110,Z1110⟩,⟨Z1888,(R Z5582 u126 126),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z6909 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3829,Z7757,(R u16 Z355 16)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),Z4965,(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2063,(R Z5833 u126 126),Z2063,Z2063⟩,⟨Z2842,Z7087,Z2842,Z2842⟩⟩,⟨⟨Z593,Z4200,Z7845,Z593⟩,⟨Z1480,(R Z5211 u93 93),Z1480,Z1480⟩,⟨(R u107 Z2240 107),Z6530,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),Z7277,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z954,Z4734,Z954,Z954⟩,⟨(R u32 Z1647 32),(R Z5338 u126 126),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u113 Z2513 113),Z6798,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u32 Z3280 32),Z7590,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7597,(R u1 Z8 1)⟩,⟨Z967,(R Z4740 u93 93),Z967,Z967⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5384,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6808,Z2522,Z2522⟩⟩,⟨⟨Z185,Z3613,(R Z7679 u88 88),Z185⟩,⟨Z1130,Z4868,Z1130,Z1130⟩,⟨(R u109 Z1924 109),(R Z5662 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R Z6950 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z3866,Z7763,Z360⟩,⟨(R u26 Z1310 26),Z4973,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2068,(R Z5843 u112 112),Z2068,Z2068⟩,⟨Z2847,(R Z7107 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z607,Z4228,Z7852,Z607⟩,⟨Z1489,(R Z5217 u112 112),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z6546,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3085 124),Z7286,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7630,(R u1 Z37 1)⟩,⟨Z997,Z4778,Z997,Z997⟩,⟨Z1780,(R Z5456 u93 93),Z1780,Z1780⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6833,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,Z7696,(R u65 Z237 65)⟩,⟨Z1161,(R Z4887 u126 126),Z1161,Z1161⟩,⟨Z1972,(R Z5707 u126 126),Z1972,Z1972⟩,⟨Z2759,(R (R Z6975 u70 70) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3975,Z7781,(R (R Z401 u70 70) u80 80)⟩,⟨Z1371,(R Z5008 u93 93),Z1371,Z1371⟩,⟨(R Z2100 u112 112),Z5978,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2868,Z7169,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z703 78),Z4376,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1575 32),Z5254,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2313 109),Z6628,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3104 124),(R Z7507 u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R Z7647 u88 88),(R u65 Z116 65)⟩,⟨(R u82 Z1031 82),Z4798,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1849,(R Z5494 u112 112),Z1849,Z1849⟩,⟨Z2647,Z6852,Z2647,Z2647⟩⟩,⟨⟨Z322,Z3733,Z7726,Z322⟩,⟨Z1194,Z4929,Z1194,Z1194⟩,⟨Z2021,(R (R Z5748 u93 93) u126 126),Z2021,Z2021⟩,⟨Z2797,(R Z7000 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z486 78),Z4027,Z7802,(R u78 Z486 78)⟩,⟨Z1403,Z5036,Z1403,Z1403⟩,⟨Z2202,(R Z6186 u88 88),Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R Z7231 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4592,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(R Z5283 u126 126),Z1592,Z1592⟩,⟨(R u45 Z2331 45),(R (R Z6719 u70 70) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z7533,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z165,Z3551,(R Z7663 u88 88),Z165⟩,⟨(R Z1091 u81 81),(R Z4838 u93 93),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1876,(R Z5561 u112 112),Z1876,Z1876⟩,⟨(R u124 Z2668 124),Z6877,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z344,Z3794,Z7743,Z344⟩,⟨(R u32 Z1218 32),Z4951,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2052,Z5817,Z2052,Z2052⟩,⟨Z2830,(R Z7021 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z554 107),Z4092,Z7826,(R u107 Z554 107)⟩,⟨(R u26 Z1427 26),Z5194,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2228 107),Z6442,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3015 43),Z7257,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u82 Z922 82),(R Z4676 u112 112),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u32 Z1634 32),Z5302,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2456,Z6755,Z2456,Z2456⟩,⟨Z3262,(R Z7569 u88 88),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7602,(R u65 Z20 65)⟩,⟨Z971,Z4745,Z971,Z971⟩,⟨Z1744,(R Z5403 u112 112),Z1744,Z1744⟩,⟨(R u49 Z2527 49),Z6817,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z3619,(R Z7683 u88 88),Z189⟩,⟨Z1149,Z4872,Z1149,Z1149⟩,⟨(R u109 Z1936 109),Z5676,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),(R Z6958 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3875,Z7768,(R u16 Z364 16)⟩,⟨(R u26 Z1317 26),(R Z4991 u93 93),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2079,Z5849,Z2079,Z2079⟩,⟨Z2852,(R Z7112 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z614 u80 80),(R Z4248 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 Z1521 32),(R Z5224 u93 93),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u107 Z2270 107),Z6567,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3092 124),Z7291,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7634 u88 88),(R u1 Z44 1)⟩,⟨Z1007,Z4783,Z1007,Z1007⟩,⟨(R u43 Z1789 43),Z5474,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z6840,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3683,Z7702,(R Z268 u14 14)⟩,⟨Z1167,Z4893,Z1167,Z1167⟩,⟨Z1990,(R (R Z5723 u93 93) u126 126),Z1990,Z1990⟩,⟨Z2773,(R (R Z6980 u70 70) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3987,Z7785,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1385,Z5022,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6034 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,Z7207,Z2874,Z2874⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4488,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u32 Z1579 32),(R Z5260 u93 93),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2317 109),Z6650,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3121 45),Z7514,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R Z7651 u88 88),(R u65 Z126 65)⟩,⟨Z1044,Z4806,Z1044,Z1044⟩,⟨Z1856,(R Z5504 u126 126),Z1856,Z1856⟩,⟨(R Z2652 u60 60),Z6861,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z329,Z3758,Z7731,Z329⟩,⟨(R Z1198 u88 88),Z4933,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2029,(R Z5791 u112 112),Z2029,Z2029⟩,⟨Z2810,(R Z7004 u70 70),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z498 78),Z4035,Z7812,(R u78 Z498 78)⟩,⟨Z1409,Z5041,Z1409,Z1409⟩,⟨Z2206,Z6232,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R Z7235 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4616 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1618,(R Z5287 u112 112),Z1618,Z1618⟩,⟨(R u45 Z2337 45),(R Z6725 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3236,Z7537,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z173,Z3566,(R Z7667 u88 88),Z173⟩,⟨Z1097,Z4843,Z1097,Z1097⟩,⟨Z1880,(R Z5570 u126 126),Z1880,Z1880⟩,⟨(R u124 Z2672 124),(R (R Z6889 u70 70) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z348,Z3810,Z7747,Z348⟩,⟨Z1224,Z4957,Z1224,Z1224⟩,⟨Z2056,(R Z5823 u112 112),Z2056,Z2056⟩,⟨Z2835,(R Z7027 u70 70),Z2835,Z2835⟩⟩,⟨⟨Z559,Z4108,Z7832,Z559⟩,⟨(R u124 Z1449 124),Z5202,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2233 107),(R Z6460 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7264,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),(R Z4696 u112 112),(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5308 u126 126),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u49 Z2505 49),Z6760,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3267,(R Z7576 u88 88),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7610,(R u65 Z25 65)⟩,⟨(R Z984 u81 81),Z4750,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1768,Z5414,Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R Z6822 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z193,Z3635,(R Z7687 u88 88),Z193⟩,⟨Z1153,Z4877,Z1153,Z1153⟩,⟨Z1953,Z5683,Z1953,Z1953⟩,⟨Z2734,(R Z6963 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z368 16),Z3879,Z7772,(R u16 Z368 16)⟩,⟨(R u26 Z1326 26),(R Z4997 u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2087,(R Z5856 u112 112),Z2087,Z2087⟩,⟨Z2857,Z7131,Z2857,Z2857⟩⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨(R u32 (R u26 Z1530 26) 32),(R Z5233 u126 126),(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u107 Z2277 107),Z6590,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3096 124),Z7494,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3437,(R Z7639 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1017 82),(R Z4788 u93 93),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u107 Z1818 107),Z5480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z6844,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3707,Z7708,(R Z272 u14 14)⟩,⟨Z1186,(R Z4899 u126 126),Z1186,Z1186⟩,⟨(R Z1994 u70 70),(R (R Z5730 u93 93) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2782 u126 126),(R Z6986 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4004,Z7790,(R u65 Z440 65)⟩,⟨Z1392,(R Z5027 u126 126),Z1392,Z1392⟩,⟨Z2175,(R Z6062 u70 70),Z2175,Z2175⟩,⟨Z2883,Z7217,Z2883,Z2883⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨Z1583,(R Z5264 u93 93),Z1583,Z1583⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7523,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3524,(R Z7655 u88 88),Z139⟩,⟨Z1064,Z4814,Z1064,Z1064⟩,⟨Z1864,Z5531,Z1864,Z1864⟩,⟨Z2660,Z6868,Z2660,Z2660⟩⟩,⟨⟨Z333,Z3762,Z7735,Z333⟩,⟨Z1208,Z4940,Z1208,Z1208⟩,⟨Z2043,Z5798,Z2043,Z2043⟩,⟨Z2818,(R Z7010 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z512,Z4048,Z7816,Z512⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R u43 Z2217 43),Z6399,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2953 26),Z7244,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4632 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1622 u93 93) u96 96),Z5292,(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6736 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3241,Z7545,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z177,Z3574,(R Z7671 u88 88),Z177⟩,⟨Z1104,Z4848,Z1104,Z1104⟩,⟨Z1885,(R Z5577 u112 112),Z1885,Z1885⟩,⟨Z2681,(R (R Z6905 u70 70) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z352,Z3818,Z7754,Z352⟩,⟨(R u26 Z1261 26),(R Z4961 u112 112),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2060,(R Z5828 u112 112),Z2060,Z2060⟩,⟨Z2839,(R Z7036 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z579,Z4120,Z7837,Z579⟩,⟨Z1468,Z5207,Z1468,Z1468⟩,⟨(R u107 Z2237 107),(R Z6492 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),Z7269,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z936,(R Z4708 u112 112),Z936,Z936⟩,⟨(R u32 Z1643 32),Z5333,(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u113 Z2509 113),(R Z6794 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u32 Z3274 32),Z7586,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3357,Z7624,(R u65 Z32 65)⟩,⟨Z989,(R Z4773 u93 93),Z989,Z989⟩,⟨Z1774,(R Z5429 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R Z6826 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3653,Z7691,(R u1 Z206 1)⟩,⟨Z1157,Z4882,Z1157,Z1157⟩,⟨Z1962,(R Z5698 u112 112),Z1962,Z1962⟩,⟨Z2754,(R Z6970 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z372,Z3883,Z7776,Z372⟩,⟨(R u26 (R Z1332 u18 18) 26),(R Z5003 u93 93),(R u26 (R Z1332 u18 18) 26),(R u26 (R Z1332 u18 18) 26)⟩,⟨(R Z2096 u112 112),(R (R Z5864 u112 112) u126 126),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2864,Z7141,Z2864,Z2864⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4348,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),Z5250,(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u45 Z2309 45),Z6600,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3100 124),(R Z7503 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R Z7643 u88 88),(R u1 Z89 1)⟩,⟨Z1024,Z4793,Z1024,Z1024⟩,⟨(R u107 Z1830 107),Z5487,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z6848,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z3713,Z7721,Z309⟩,⟨Z1190,Z4923,Z1190,Z1190⟩,⟨Z2012,(R Z5742 u93 93),Z2012,Z2012⟩,⟨(R Z2786 u126 126),(R Z6993 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z459,Z4019,Z7795,Z459⟩,⟨Z1397,(R Z5031 u112 112),Z1397,Z1397⟩,⟨Z2180,(R Z6094 u70 70),Z2180,Z2180⟩,⟨(R Z2891 u88 88),(R Z7227 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z764,(R (R Z4536 u93 93) u112 112),Z764,Z764⟩,⟨Z1587,Z5278,Z1587,Z1587⟩,⟨(R u109 Z2327 109),Z6710,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3181,Z7529,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z160,Z3545,(R Z7659 u88 88),Z160⟩,⟨Z1072,(R Z4821 u112 112),Z1072,Z1072⟩,⟨Z1870,(R (R Z5540 u93 93) u126 126),Z1870,Z1870⟩,⟨Z2664,Z6872,Z2664,Z2664⟩⟩,⟨⟨Z340,Z3769,Z7739,Z340⟩,⟨(R u32 Z1212 32),Z4945,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2048,(R Z5807 u112 112),Z2048,Z2048⟩,⟨Z2822,(R Z7014 u70 70),Z2822,Z2822⟩⟩,⟨⟨(R u107 Z545 107),Z4076,Z7822,(R u107 Z545 107)⟩,⟨(R u32 Z1418 32),(R Z5052 u126 126),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2224 43),Z6410,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2975 124),Z7251,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4668 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5297,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6747,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3255,Z7563,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z181,Z3593,(R Z7675 u88 88),Z181⟩,⟨Z1111,(R (R Z4854 u93 93) u112 112),Z1111,Z1111⟩,⟨Z1889,(R Z5586 u126 126),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z6911 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,Z3830,Z7759,Z356⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),Z4967,(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2064,(R Z5837 u126 126),Z2064,Z2064⟩,⟨Z2843,Z7094,Z2843,Z2843⟩⟩,⟨⟨Z594,Z4208,Z7847,Z594⟩,⟨Z1483,Z5213,Z1483,Z1483⟩,⟨(R u107 Z2241 107),Z6532,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3079 124),Z7281,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z957,Z4735,Z957,Z957⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5358 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6800,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u32 Z3284 32),Z7591,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z7598,(R u1 Z11 1)⟩,⟨Z968,Z4742,Z968,Z968⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5385 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z6809,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3614,(R Z7680 u88 88),Z186⟩,⟨(R u82 Z1139 82),Z4869,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u109 Z1925 109),Z5672,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R Z6951 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3868,Z7764,(R u16 Z361 16)⟩,⟨(R u26 Z1311 26),(R Z4974 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2069,(R (R Z5845 u112 112) u126 126),Z2069,Z2069⟩,⟨Z2849,(R Z7108 u88 88),Z2849,Z2849⟩⟩,⟨⟨Z611,Z4232,Z611,Z611⟩,⟨Z1490,(R Z5220 u126 126),Z1490,Z1490⟩,⟨(R u43 Z2247 43),Z6554,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3089 124),Z7287,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,Z7631,(R u1 Z39 1)⟩,⟨Z998,(R Z4779 u112 112),Z998,Z998⟩,⟨Z1781,(R (R Z5459 u93 93) u112 112),Z1781,Z1781⟩,⟨Z2575,Z6837,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3675,Z7697,(R u65 Z239 65)⟩,⟨Z1163,(R Z4889 u112 112),Z1163,Z1163⟩,⟨Z1975,(R Z5717 u93 93),Z1975,Z1975⟩,⟨Z2760,(R (R Z6976 u70 70) u88 88),Z2760,Z2760⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3976,Z7782,(R (R Z402 u70 70) u88 88)⟩,⟨Z1381,(R (R Z5010 u93 93) u126 126),Z1381,Z1381⟩,⟨(R Z2101 u112 112),(R Z5982 u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2869,Z7172,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z716 78),(R Z4380 u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u32 Z1576 32),(R Z5256 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2314 109),Z6630,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7510 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R Z7648 u88 88),(R u65 Z117 65)⟩,⟨Z1035,Z4801,Z1035,Z1035⟩,⟨Z1850,(R Z5499 u112 112),Z1850,Z1850⟩,⟨(R Z2649 u60 60),Z6855,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z323,Z3735,Z7727,Z323⟩,⟨(R Z1195 u88 88),Z4930,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2022,(R (R Z5752 u93 93) u126 126),Z2022,Z2022⟩,⟨Z2804,(R Z7001 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z489,Z4028,Z7808,Z489⟩,⟨Z1404,(R Z5037 u112 112),Z1404,Z1404⟩,⟨Z2203,Z6206,Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7232 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z775 u80 80),Z4596,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1615,Z5284,Z1615,Z1615⟩,⟨(R u45 Z2332 45),(R Z6721 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3232,Z7534,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z166,Z3557,(R Z7664 u88 88),Z166⟩,⟨(R (R Z1093 u81 81) u93 93),Z4840,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1877,(R Z5564 u126 126),Z1877,Z1877⟩,⟨(R u124 Z2669 124),Z6880,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z345,Z3795,Z7744,Z345⟩,⟨(R u32 Z1219 32),Z4952,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2053,(R Z5818 u112 112),Z2053,Z2053⟩,⟨Z2831,(R Z7023 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z556 107),Z4096,Z7828,(R u107 Z556 107)⟩,⟨(R u32 Z1430 32),Z5196,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2229 107),(R Z6450 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z7258,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u82 Z925 82),Z4680,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u32 Z1636 32),(R Z5303 u112 112),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2490 49),Z6756,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R Z7570 u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7604,(R u65 Z21 65)⟩,⟨Z979,(R Z4746 u112 112),Z979,Z979⟩,⟨Z1754,(R Z5408 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z6819 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3620,(R Z7684 u88 88),Z190⟩,⟨Z1150,(R Z4874 u126 126),Z1150,Z1150⟩,⟨Z1939,(R Z5678 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z365,Z3876,Z7769,Z365⟩,⟨(R u26 Z1319 26),Z4994,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2081,(R Z5852 u126 126),Z2081,Z2081⟩,⟨Z2853,(R Z7117 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z615,Z4252,Z615,Z615⟩,⟨(R u32 Z1523 32),Z5229,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6578,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3093 124),Z7292,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R Z7635 u88 88),(R u65 Z63 65)⟩,⟨Z1008,Z4784,Z1008,Z1008⟩,⟨(R u43 Z1792 43),Z5475,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3684,Z7704,(R Z269 u14 14)⟩,⟨Z1172,(R Z4894 u112 112),Z1172,Z1172⟩,⟨(R Z1991 u70 70),(R Z5724 u93 93),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2776,(R (R Z6981 u70 70) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z406,Z3995,Z7786,Z406⟩,⟨Z1387,Z5023,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6050 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2877,Z7214,Z2877,Z2877⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4496 u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u32 Z1580 32),(R Z5261 u93 93),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2319 109),Z6652,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3125 45),Z7520,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z7652 u88 88),(R u65 Z127 65)⟩,⟨Z1056,(R Z4808 u112 112),Z1056,Z1056⟩,⟨Z1858,(R Z5508 u126 126),Z1858,Z1858⟩,⟨(R Z2653 u60 60),Z6862,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z330,Z3759,Z7732,Z330⟩,⟨(R Z1199 u88 88),(R Z4935 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z5792,Z2032,Z2032⟩,⟨Z2815,(R Z7005 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z500,(R Z4043 u126 126),Z7813,Z500⟩,⟨Z1410,(R Z5042 u112 112),Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z6350,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R Z7236 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4620,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R (R Z1619 u93 93) u96 96),Z5288,(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u109 Z2360 109),(R Z6726 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,Z7538,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z174,Z3569,(R Z7668 u88 88),Z174⟩,⟨Z1098,(R Z4844 u112 112),Z1098,Z1098⟩,⟨Z1881,(R Z5572 u112 112),Z1881,Z1881⟩,⟨Z2673,(R Z6892 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z349,Z3813,Z7748,Z349⟩,⟨Z1254,Z4958,Z1254,Z1254⟩,⟨Z2057,Z5824,Z2057,Z2057⟩,⟨Z2836,(R Z7030 u70 70),Z2836,Z2836⟩⟩,⟨⟨Z565,(R Z4113 u126 126),Z7833,Z565⟩,⟨(R u124 Z1459 124),(R Z5203 u112 112),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2234 107),(R Z6484 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7265,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R Z4701 u112 112) u126 126),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u32 Z1640 32),(R Z5312 u126 126),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2506 113),Z6762,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u32 Z3268 32),(R Z7577 u88 88),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z7611,(R u65 Z27 65)⟩,⟨(R Z985 u81 81),Z4768,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1769,(R Z5417 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2551 113),(R Z6823 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3639,Z7688,Z194⟩,⟨Z1154,(R Z4878 u112 112),Z1154,Z1154⟩,⟨Z1955,(R Z5688 u112 112),Z1955,Z1955⟩,⟨Z2748,(R Z6965 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z369,Z3880,Z7773,Z369⟩,⟨(R u26 (R Z1328 u18 18) 26),Z4998,(R u26 (R Z1328 u18 18) 26),(R u26 (R Z1328 u18 18) 26)⟩,⟨Z2088,(R Z5858 u126 126),Z2088,Z2088⟩,⟨Z2858,Z7136,Z2858,Z2858⟩⟩,⟨⟨(R u45 Z634 45),(R Z4328 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 (R u26 Z1532 26) 32),Z5234,(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6597,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3097 124),Z7500,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R Z7640 u88 88),(R u65 Z70 65)⟩,⟨(R u82 Z1018 82),Z4790,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u107 Z1819 107),Z5481,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z6845,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3708,Z7711,(R Z273 u14 14)⟩,⟨Z1187,(R Z4903 u126 126),Z1187,Z1187⟩,⟨(R Z1995 u70 70),(R (R Z5733 u93 93) u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2783,(R Z6990 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),(R Z4007 u93 93),Z7791,(R u65 Z446 65)⟩,⟨Z1393,Z5028,Z1393,Z1393⟩,⟨Z2176,(R Z6070 u70 70),Z2176,Z2176⟩,⟨(R Z2888 u88 88),Z7219,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4520 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1584,(R (R Z5266 u93 93) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6698,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3169,Z7524,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z141,Z3525,(R Z7656 u88 88),Z141⟩,⟨Z1065,(R Z4815 u93 93),Z1065,Z1065⟩,⟨Z1866,(R Z5533 u93 93),Z1866,Z1866⟩,⟨Z2661,Z6869,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3763,Z7736,Z334⟩,⟨(R u32 Z1209 32),(R Z4941 u93 93),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2044,(R Z5800 u126 126),Z2044,Z2044⟩,⟨Z2819,(R Z7011 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z4056,Z7817,(R u43 Z522 43)⟩,⟨(R u32 (R u26 Z1414 26) 32),(R Z5047 u112 112),(R u32 (R u26 Z1414 26) 32),(R u32 (R u26 Z1414 26) 32)⟩,⟨(R u43 Z2218 43),Z6400,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2964 26),Z7247,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4636,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R Z1623 u96 96),(R Z5293 u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6738,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3242,Z7551,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z178,Z3575,(R Z7672 u88 88),Z178⟩,⟨Z1105,(R Z4850 u93 93),Z1105,Z1105⟩,⟨Z1886,(R (R Z5579 u112 112) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z6906 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3825,Z7755,Z353⟩,⟨Z1280,Z4962,Z1280,Z1280⟩,⟨Z2061,(R (R Z5830 u112 112) u126 126),Z2061,Z2061⟩,⟨Z2840,Z7052,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z582 16),Z4192,Z7839,(R u16 Z582 16)⟩,⟨Z1471,Z5208,Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z6506,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z7271,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z941,(R Z4716 u126 126),Z941,Z941⟩,⟨(R u32 (R u16 Z1644 16) 32),(R Z5335 u112 112),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 Z2511 113),Z6796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3278,Z7587,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3359,Z7626,(R (R u65 Z34 65) u81 81)⟩,⟨Z994,Z4775,Z994,Z994⟩,⟨Z1775,(R Z5449 u112 112),Z1775,Z1775⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6828 u88 88),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3654,Z7692,(R u65 Z231 65)⟩,⟨Z1158,Z4883,Z1158,Z1158⟩,⟨Z1963,(R (R Z5700 u112 112) u126 126),Z1963,Z1963⟩,⟨Z2756,(R (R Z6972 u70 70) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u16 Z373 16),Z3884,Z7777,(R u16 Z373 16)⟩,⟨(R u26 (R Z1333 u18 18) 26),(R Z5005 u93 93),(R u26 (R Z1333 u18 18) 26),(R u26 (R Z1333 u18 18) 26)⟩,⟨(R Z2097 u112 112),(R Z5865 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2865,Z7144,Z2865,Z2865⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4352 u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,Z5251,Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6604,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3101 124),(R Z7504 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7644 u88 88),(R u1 Z91 1)⟩,⟨Z1025,(R Z4794 u112 112),Z1025,Z1025⟩,⟨Z1833,Z5488,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6849,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z3715,Z7722,Z310⟩,⟨Z1191,Z4925,Z1191,Z1191⟩,⟨Z2017,(R (R Z5743 u93 93) u112 112),Z2017,Z2017⟩,⟨Z2787,(R Z6995 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u26 Z473 26),Z4023,Z7796,(R u26 Z473 26)⟩,⟨Z1398,Z5032,Z1398,Z1398⟩,⟨Z2196,(R Z6098 u70 70),Z2196,Z2196⟩,⟨(R Z2892 u88 88),(R Z7228 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z767,(R Z4540 u93 93),Z767,Z767⟩,⟨Z1588,Z5279,Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R Z6713 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3182,Z7530,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z161,Z3546,(R Z7660 u88 88),Z161⟩,⟨Z1078,Z4822,Z1078,Z1078⟩,⟨Z1873,(R Z5541 u93 93),Z1873,Z1873⟩,⟨(R u124 Z2665 124),Z6873,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z341,Z3773,Z7740,Z341⟩,⟨(R u32 Z1215 32),Z4946,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2049,(R (R Z5809 u112 112) u126 126),Z2049,Z2049⟩,⟨Z2823,(R Z7015 u70 70),Z2823,Z2823⟩⟩,⟨⟨(R u107 Z547 107),(R Z4080 u93 93),Z7823,(R u107 Z547 107)⟩,⟨(R u32 Z1419 32),Z5053,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2225 43),Z6422,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2986 124),Z7253,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4672,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1630 32),(R Z5298 u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6751,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3258,Z7565,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z182,Z3594,(R Z7676 u88 88),Z182⟩,⟨Z1115,(R Z4855 u93 93),Z1115,Z1115⟩,⟨Z1890,(R Z5654 u93 93),Z1890,Z1890⟩,⟨(R u49 Z2699 49),(R Z6915 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z357,Z3831,Z7760,Z357⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z4968 u93 93),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2065,(R Z5838 u112 112),Z2065,Z2065⟩,⟨Z2844,Z7098,Z2844,Z2844⟩⟩,⟨⟨Z599,(R Z4212 u93 93),Z7848,Z599⟩,⟨Z1484,Z5214,Z1484,Z1484⟩,⟨Z2242,Z6534,Z2242,Z2242⟩,⟨(R u124 Z3080 124),Z7282,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z958,Z4736,Z958,Z958⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5364 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),Z6801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3295 124),Z7593,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36825 ok36825)
