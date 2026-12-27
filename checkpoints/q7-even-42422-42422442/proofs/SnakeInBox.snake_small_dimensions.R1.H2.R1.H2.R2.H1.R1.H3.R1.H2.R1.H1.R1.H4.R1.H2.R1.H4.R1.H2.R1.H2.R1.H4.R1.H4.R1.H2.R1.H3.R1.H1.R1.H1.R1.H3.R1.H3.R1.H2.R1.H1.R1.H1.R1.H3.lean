import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 927847088569040960) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 7231862348601457147924) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175112365)) (node (node (lf 110512261111941) (lf 1144026468625399884) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089971177395601554) (lf 1826976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 1044939577892864062) (lf 729111) (lf 729111)) (lf 1135041812513980628)) (node (node (lf 5435957257) (lf 105565330604056) (lf 5435957257) (lf 5435957257)) (node (lf 12685041819) (lf 7010510420318724866056) (lf 12685041819) (lf 12685041819)) (node (lf 1810525) (lf 9003056034351061729318) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 106113677910161) (lf 136352327729216) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840344261) (lf 7231889365801174908940) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 104466221613116) (lf 16443547813) (lf 16443547813)) (lf 3490133))) (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 9150666030031676768320) (lf 11611234469) (lf 11611234469)) (node (lf 44535523156041) (lf 9002812830075578630164) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574799)) (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (node (lf 7852204053) (lf 14966669354) (lf 7852204053) (lf 7852204053)) (node (lf 1826967) (lf 6936741473815424745508) (lf 1826967) (lf 1826967)) (lf 2039929)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 101164197019656) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 8781496949281563050026) (lf 1040479) (lf 1040479)) (lf 3244301)) (node (node (lf 1351717) (lf 138552156323916) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 8560136003903971360780) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 1044939574134571070) (lf 66528037642313) (lf 66528037642313)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 954870333990141982) (lf 10000375941) (lf 10000375941)) (node (lf 516111) (lf 9150593983432754987092) (lf 516111) (lf 516111)) (node (lf 62128917192777) (lf 127553281785876) (lf 62128917192777) (lf 62128917192777)) (lf 1144045712696983758)) (node (node (lf 112711552868493) (lf 8855355968876922372112) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 1099005866588143720) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 7010609514903689986084) (lf 15101272277) (lf 15101272277)) (lf 1121531563521933496)) (node (node (lf 31337759285257) (lf 123156577386536) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691372703) (lf 6789041407241773760524) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095008) (lf 6936804531906789441586) (lf 123709958095008) (lf 123709958095008)) (lf 3326245)) (node (node (lf 1035927981128999074) (lf 139653010145376) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485861384) (lf 1071944681774759950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132506789388489) (lf 3375485))) (node (node (node (lf 13355835527) (lf 138550680248444) (lf 13355835527) (lf 13355835527)) (node (lf 925713) (lf 1099000914021089292) (lf 925713) (lf 925713)) (node (lf 102762974726248130400632852) (lf 1044928582776586282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 113810124955787) (lf 14227767320) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023577) (lf 6272559592575707807752) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 8560054953404329705510) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 34636696870935) (lf 12886392896) (lf 34636696870935) (lf 34636696870935)) (node (lf 106115624304824) (lf 10738565132) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 134152364916786) (lf 1990819) (lf 1990819)) (lf 3375433)) (node (node (lf 7046766601) (lf 1144014372185554984) (lf 7046766601) (lf 7046766601)) (node (lf 15772278987) (lf 8560145012202737745934) (lf 15772278987) (lf 15772278987)) (lf 2056427) (lf 878294295977984016)))) (node (node (node (node (lf 1106053) (lf 1597622) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1135017069474971720) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 90169885884436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980418765)) (node (node (lf 900812293645844612) (lf 1135030264486920288) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852204083) (lf 950362886474530852) (lf 7852204083) (lf 7852204083)) (node (lf 974871) (lf 1310800) (lf 974871) (lf 974871)) (lf 8523800691)) (node (node (lf 88520417976457) (lf 136351656640536) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819259563) (lf 6936741458422261956616) (lf 12819259563) (lf 12819259563)) (node (lf 6241820749) (lf 134151559610406) (lf 6241820749) (lf 6241820749)) (lf 1148553160883421374)) (node (node (lf 105563922088080) (lf 113263120072776) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377247941) (lf 6789203536828359393292) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1044938474622943292) (lf 7047274535) (lf 7047274535)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 7600977402648716738632) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 8560117993903508357140) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735787)) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 7852040213) (lf 950362887816708152) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002143725928598) (lf 93469494558756) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466033208)) (node (node (lf 14228299922) (lf 123155906297886) (lf 14228299922) (lf 14228299922)) (node (lf 16980123837) (lf 8560145008904202862600) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 9002866885365735079978) (lf 2089183) (lf 2089183)) (lf 3424537)) (node (node (lf 125905692598437) (lf 131955220676686) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 8781532961585907662860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 130854635290686) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 1144021518340046878) (lf 13221666949) (lf 13221666949)) (node (lf 2886000655) (lf 1004392885984198664) (lf 2886000655) (lf 2886000655)) (node (lf 101553901283135817486237712) (lf 801730904363253796) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584211025)) (node (node (lf 918828891447050372) (lf 9150539902853831098384) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 16376291444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 9002857874867945439268) (lf 16711950553) (lf 16711950553)) (lf 1121530463204868280)) (node (node (lf 84628054252196339615170568) (lf 139649252048936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114325175) (lf 6567707499954620760076) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 846774591849726002) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 6936714440123032567822) (lf 128107668906181) (lf 128107668906181)) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 1122313) (lf 1080971125838446656) (lf 1122313) (lf 1122313)) (node (lf 4362444817) (lf 950360686377500692) (lf 4362444817) (lf 4362444817)) (node (lf 134705007206597) (lf 97867272945714) (lf 134705007206597) (lf 134705007206597)) (lf 8389566549)) (node (node (lf 927820697673220230) (lf 16912449560) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136901614297257) (lf 765699906710355976) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056413) (lf 8560090982201348735014) (lf 2056413) (lf 2056413)) (lf 1711436586065559612)) (node (node (lf 10551960982613777367054) (lf 14228570196) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115490054304) (lf 6936714439023520940044) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047258149) (lf 8781505964177399201848) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 101716168335497) (lf 900819992575541292) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921869) (lf 1071934784022380558) (lf 44535388921869) (lf 44535388921869)) (lf 16040943819) (lf 918841536031588368)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 7822320312737077985344) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 6789167512429386874900) (lf 113813078204559) (lf 113813078204559)) (lf 1135039063198040268)) (node (node (lf 1006739467) (lf 1144050657881211000) (lf 1006739467) (lf 1006739467)) (node (lf 3422855189) (lf 1071979317867429924) (lf 3422855189) (lf 3422855189)) (node (lf 1777863) (lf 16375873652) (lf 1777863) (lf 1777863)) (lf 16712130791)) (node (node (lf 87970662170760) (lf 1117002666804314136) (lf 87970662170760) (lf 87970662170760)) (node (lf 855787295240175770) (lf 8560054936911655288840) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 9002812842170206535722) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 1008911880453079184) (lf 136352864600136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 97865930522636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 8781695117560772362300) (lf 15638257831) (lf 15638257831)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 8265069196502723313736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412305) (lf 8560136008302017871892) (lf 53331750412305) (lf 53331750412305)) (lf 140203907735759)) (node (node (lf 81000834017446539126980612) (lf 138548129792016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957911) (lf 14966784056) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 8560090981101837107236) (lf 8120901717) (lf 8120901717)) (lf 136905775554793)) (node (node (lf 1237015) (lf 139648580960286) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 107761266884616) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 107763548586026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 1026913085091496068) (lf 123159530176596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 127552744914956) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 134153572876356) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375481))) (node (node (node (lf 1006706695) (lf 1144021519011135528) (lf 1006706695) (lf 1006706695)) (node (lf 532525) (lf 14966390792) (lf 532525) (lf 532525)) (node (lf 1745107) (lf 1044925284241702948) (lf 1745107) (lf 1745107)) (lf 16175186152)) (node (node (lf 43432789811215) (lf 10603446296) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543145) (lf 720652915320127496) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 107763145932836) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 2080595987) (lf 112161729380396) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 8559955859918876213260) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 882803388868755506) (lf 1876131) (lf 1876131)) (lf 3440961)) (node (node (lf 2751782921) (lf 7379454321087469649950) (lf 2751782921) (lf 2751782921)) (node (lf 972888033719779464) (lf 8560054940210190172174) (lf 972888033719779464) (lf 972888033719779464)) (lf 9150666052579048063176) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 1117002671837872200) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583834153) (lf 14161182740) (lf 7583834153) (lf 7583834153)) (node (lf 9003002018649834406084) (lf 1044936279357980728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028069)) (node (node (lf 1187857) (lf 100066832744472) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 10738532360) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826971) (lf 101166210285606) (lf 1826971) (lf 1826971)) (lf 16980549821)) (node (node (lf 105014166282391) (lf 16912924796) (lf 105014166282391) (lf 105014166282391)) (node (lf 1663171) (lf 90169349013516) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 1044936275599687736) (lf 1908965) (lf 1908965)) (lf 3457359)) (node (node (lf 128105521160357) (lf 9150485875051465343020) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493458444) (lf 801728704534691860) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16980517099) (lf 1144021517400522768)))) (node (node (node (node (lf 1204363) (lf 13826023502) (lf 1204363) (lf 1204363)) (node (lf 4094009357) (lf 8265069192104676802624) (lf 4094009357) (lf 4094009357)) (node (lf 999912930287337614) (lf 9002776801278559600660) (lf 999912930287337614) (lf 999912930287337614)) (lf 1135035764260307116)) (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (node (lf 4094107669) (lf 1044951123167608870) (lf 4094107669) (lf 4094107669)) (node (lf 2023635) (lf 747687703466000420) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 12013707411) (lf 92369580261406) (lf 12013707411) (lf 12013707411)) (node (lf 1126003272882405530) (lf 8560090965708674318344) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16980353229) (lf 101166478721066) (lf 16980353229) (lf 16980353229)) (lf 3227913)) (node (node (lf 1351843) (lf 116561923440716) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 101164465455116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 134153036005436) (lf 16577781927) (lf 16577781927)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 107214598815774) (lf 9463472261) (lf 9463472261)) (node (lf 909355) (lf 8855365009061525962828) (lf 909355) (lf 909355)) (node (lf 44535388905489) (lf 882786896194338836) (lf 44535388905489) (lf 44535388905489)) (lf 1144046262788374758)) (node (node (lf 95117487743115) (lf 7822320286348798918672) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802505339063) (lf 14966816828) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 8560118002699601379364) (lf 6510288921) (lf 6510288921)) (lf 136905641238713)) (node (node (lf 10671546503) (lf 109962437656616) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 127552476479496) (lf 8523341855) (lf 8523341855)) (node (lf 123709890961569) (lf 127554758180906) (lf 123709890961569) (lf 123709890961569)) (lf 3522847)) (node (node (lf 127005875314855) (lf 139652204838996) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 6936642382528994508814) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 130857453863016) (lf 136904835915977) (lf 136904835915977)) (lf 3506553))) (node (node (node (lf 11208302727) (lf 123158390030432) (lf 11208302727) (lf 11208302727)) (node (lf 335889) (lf 1004392886252634124) (lf 335889) (lf 335889)) (node (lf 1744981) (lf 1044926383753330726) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 113809185431691) (lf 12885426200) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639529) (lf 720654014831771656) (lf 8120639529) (lf 8120639529)) (node (lf 679963) (lf 127554355527716) (lf 679963) (lf 679963)) (lf 17114816747)) (node (node (lf 1302683) (lf 131952938975276) (lf 1302683) (lf 1302683)) (node (lf 106115691421881) (lf 765699906978791436) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990891) (lf 11946033202) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 7046766629) (lf 9298023791147809767454) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 828740402130911246) (lf 5302231115) (lf 5302231115)) (lf 9150666052579047833768) (lf 107212047581200))) (node (node (node (lf 92918464454791) (lf 1008918479804039244) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 14161281104) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 103364831084604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040563618513108)) (node (node (lf 5435957263) (lf 954857684640038936) (lf 5435957263) (lf 5435957263)) (node (lf 12819341483) (lf 8560027915313891016712) (lf 12819341483) (lf 12819341483)) (node (lf 2056395) (lf 8560172046994641551398) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104918) (lf 113262583201856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 8560036924712169029644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007269) (lf 130854232637496) (lf 2007269) (lf 2007269)) (lf 3375445)) (node (node (lf 1044936279962468516) (lf 8265069181109560524844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980237) (lf 10738630676) (lf 13758980237) (lf 13758980237)) (lf 16980467885) (lf 139651063988248))))) (node (node (node (node (node (lf 90117) (lf 11544059948) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 1008911881861857344) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 738671708118220820) (lf 1695823) (lf 1695823)) (lf 16980517069)) (node (node (lf 110512261177481) (lf 1117009268907638868) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094107699) (lf 1004393987374891044) (lf 4094107699) (lf 4094107699)) (node (lf 778263) (lf 12751994942) (lf 778263) (lf 778263)) (lf 1135043461982748884)) (node (node (lf 79724190736521) (lf 109963377180696) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845873331) (lf 8560036922513145774088) (lf 16845873331) (lf 16845873331)) (node (lf 6510321749) (lf 127554489745446) (lf 6510321749) (lf 6510321749)) (lf 1148555360443678942)) (node (node (lf 123705863954577) (lf 138551351017536) (lf 123705863954577) (lf 123705863954577)) (node (lf 112713432342661) (lf 8781415867995595816972) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 882808886426894396) (lf 15369543845) (lf 15369543845)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 16107462768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 9372026958916594040896) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 97866467393556) (lf 53331750412365) (lf 53331750412365)) (lf 8523751535)) (node (node (lf 11476885643) (lf 109960827043856) (lf 11476885643) (lf 11476885643)) (node (lf 4093943829) (lf 1044951123972915250) (lf 4093943829) (lf 4093943829)) (node (lf 2023623) (lf 7010528450110397169700) (lf 2023623) (lf 2023623)) (lf 66528306077753)) (node (node (lf 5704458261) (lf 112160789856286) (lf 5704458261) (lf 5704458261)) (node (lf 68723839311917) (lf 103363220307976) (lf 68723839311917) (lf 68723839311917)) (node (lf 778271) (lf 9002857878166480322602) (lf 778271) (lf 778271)) (lf 3293453)) (node (node (lf 3020234789) (lf 139651667968076) (lf 3020234789) (lf 3020234789)) (node (lf 13490512007) (lf 9002857861673805905932) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 12751339582) (lf 66528037642281) (lf 66528037642281)) (lf 3228009))) (node (node (node (lf 11074117765) (lf 1080971123556745246) (lf 11074117765) (lf 11074117765)) (node (lf 909375) (lf 9298167936022699835476) (lf 909375) (lf 909375)) (node (lf 53331750363153) (lf 130851816718356) (lf 53331750363153) (lf 53331750363153)) (lf 1974385)) (node (node (lf 774698310208405636) (lf 9298077826646756917264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010591510958326464662) (lf 1099005867393450088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 7231970443788607258660) (lf 14564368585) (lf 14564368585)) (lf 1121531563521802424)) (node (node (lf 10330428896601853558792) (lf 131952670539816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200686117047) (lf 639588118269378572) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 8560118010396182773810) (lf 123709958062240) (lf 123709958062240)) (lf 3162407)) (node (node (lf 1035920284480454790) (lf 136355548954736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 10738581518) (lf 128106595147973) (lf 128106595147973)) (lf 132506789388457) (lf 3391869))) (node (node (node (lf 11208417415) (lf 138551552819324) (lf 11208417415) (lf 11208417415)) (node (lf 4362444841) (lf 14161117196) (lf 4362444841) (lf 4362444841)) (node (lf 102762974708232082422267924) (lf 11409817642) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 68727597867093)) (node (node (lf 113810124955783) (lf 15033171992) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279021593) (lf 8559955857719852957704) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827037) (lf 9002776811174164250662) (lf 1827037) (lf 1827037)) (lf 1711436586065756252)) (node (node (lf 10551960965571011592206) (lf 13423263816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194305118368) (lf 6272631652368769122316) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 9002857885863061717048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408201)) (node (node (lf 101716168335525) (lf 9150449844055423057960) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 104463134605326) (lf 13893197963) (lf 13893197963)) (lf 1925323) (lf 107214598701072)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 3020251173) (lf 1135019268498227276) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 6789149498030877360148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980418733)) (node (node (lf 900812294115631238) (lf 1144037463741677664) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4094058533) (lf 1004406082002976804) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038938879508502) (lf 1071984265401319528) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800679)) (node (node (lf 720655664502898824) (lf 1080969471201902616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819259547) (lf 7010528434717234380808) (lf 12819259547) (lf 12819259547)) (node (lf 8389369941) (lf 6789203553321033809962) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 123156108132496) (lf 116561655005256) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289221) (lf 7231925394598193938444) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1071960072789819452) (lf 16040927463) (lf 16040927463)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 8265060189303468556360) (lf 12684992677) (lf 12684992677)) (node (lf 62127843434569) (lf 9002839851673342902292) (lf 62127843434569) (lf 62127843434569)) (lf 132507192090831)) (node (node (lf 42334217707533) (lf 123154966773776) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950965997588) (lf 1044957721445335096) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1777753) (lf 6789203550022498926628) (lf 1777753) (lf 1777753)) (lf 113643491687329514818043960)) (node (node (lf 116558232961156) (lf 131951999451166) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091053) (lf 8781505937789120135176) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 104465013653546) (lf 1826975) (lf 1826975)) (lf 3490073)) (node (node (lf 774711505958748292) (lf 136353267253326) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 107761535320076) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 134153170223166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 100066833752104) (lf 13221798021) (lf 13221798021)) (node (lf 7449436199) (lf 1004400582565707784) (lf 7449436199) (lf 7449436199)) (node (lf 101553901350691461298454544) (lf 828752502127525924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584161873)) (node (node (lf 918828891648401540) (lf 9298113855443775946768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651826838) (lf 16376389748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 103365099356196) (lf 16711885001) (lf 16711885001)) (lf 2056315)) (node (node (lf 10330573028832560988168) (lf 12215222316) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 6789068428839538032652) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 8560136024794692288562) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 2751782949) (lf 139654620758136) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 90169483231246) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803241) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 1144021520621748288) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583834157) (lf 1004410478975811604) (lf 7583834157) (lf 7583834157)) (node (lf 121510330671253) (lf 11946688562) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028083)) (node (node (lf 927828394321764490) (lf 17046683672) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 136902151184553) (lf 828750301493657608) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810587) (lf 97867675353126) (lf 1810587) (lf 1810587)) (lf 1711436585662906428)) (node (node (lf 88521357615247) (lf 15033876576) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 7231862344203410636812) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 104465953177656) (lf 7852564549) (lf 7852564549)) (lf 3457357)) (node (node (lf 128105521160359) (lf 7527172396562072010796) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 9530114062) (lf 44535388872717) (lf 44535388872717)) (lf 16040943787) (lf 1008913528579162128)))) (node (node (node (node (lf 1138823) (lf 13691543628) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 9150485886046581620800) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 6936741465019331723284) (lf 131405532717199) (lf 131405532717199)) (lf 1135039063198040236)) (node (node (lf 1812045835) (lf 1144052856904466556) (lf 1812045835) (lf 1812045835)) (node (lf 7852154917) (lf 14161313828) (lf 7852154917) (lf 7852154917)) (node (lf 2023641) (lf 6272640672762163413028) (lf 2023641) (lf 2023641)) (lf 16712130743)) (node (node (lf 87970662154376) (lf 954876376337989656) (lf 87970662154376) (lf 87970662154376)) (node (lf 1126004373065187498) (lf 8781415865796572561416) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 97867943788586) (lf 16980386013) (lf 16980386013)) (lf 3547567)) (node (node (lf 123158188531856) (lf 138551887888456) (lf 123158188531856) (lf 123158188531856)) (node (lf 7822338331541218279556) (lf 828739302619283468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 9003056046445689634876) (lf 16577847527) (lf 16577847527)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (node (lf 352295) (lf 8855365006862502707272) (lf 352295) (lf 352295)) (node (lf 62127843434513) (lf 9002857866071852417044) (lf 62127843434513) (lf 62127843434513)) (lf 140203773485263)) (node (node (lf 9887797121270329483274) (lf 139647641436176) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135802102669491) (lf 12617146428) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 9002812838871671652388) (lf 5973385241) (lf 5973385241)) (lf 136905775554745)) (node (node (lf 2080579607) (lf 94569274638376) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 1071931485487497224) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 1044928579018293290) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440927)) (node (node (lf 1026915284114751620) (lf 131955623329876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 130851279847436) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 15570108496) (lf 136905372803303) (lf 136905372803303)) (lf 3408249))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 2617319431) (lf 2617319431)) (node (lf 368657) (lf 116009215295500) (lf 368657) (lf 368657)) (node (lf 1728707) (lf 11007164452) (lf 1728707) (lf 1728707)) (lf 1990771)) (node (node (lf 5301739535) (lf 11274616856) (lf 5301739535) (lf 5301739535)) (node (lf 4362543129) (lf 6567671468958578475016) (lf 4362543129) (lf 4362543129)) (node (lf 1007709) (lf 1044925280483409956) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 2080595979) (lf 113261241024556) (lf 2080595979) (lf 2080595979)) (node (lf 4362592317) (lf 9002677717688710758412) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 8560172053591711318066) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 7046766631) (lf 8264898036627138740254) (lf 7046766631) (lf 7046766631)) (node (lf 1044945627757707400) (lf 93468018163726) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9150666052579048063144) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 1135017070347386952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583637521) (lf 14966489108) (lf 7583637521) (lf 7583637521)) (node (lf 8117540287063797563540) (lf 1071957877122252856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104933028053)) (node (node (lf 9346855575561) (lf 864783491727163416) (lf 9346855575561) (lf 9346855575561)) (node (lf 136351858475176) (lf 6125057697579801018376) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728715) (lf 7231970444888118886438) (lf 1728715) (lf 1728715)) (lf 16980353213)) (node (node (lf 105014166282383) (lf 17047142526) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 6272640659568023879692) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 12348686392) (lf 16443580645) (lf 16443580645)) (lf 3490127)) (node (node (lf 128104447385737) (lf 7600977387255553949740) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052438445024641036) (lf 828750302298963988) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175161549) (lf 1335320)))) (node (node (node (node (lf 1335435) (lf 14228414548) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 9150539929242110165056) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998050958) (lf 93468420816916) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1135039062795190444)) (node (node (lf 11476770955) (lf 92368640737296) (lf 11476770955) (lf 11476770955)) (node (lf 7852236857) (lf 1044957720237375526) (lf 7852236857) (lf 7852236857)) (node (lf 1728663) (lf 8560036937906308562980) (lf 1728663) (lf 1728663)) (lf 17114783927)) (node (node (lf 12013723795) (lf 94568603549726) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372394033306) (lf 8781451894593591590920) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1135030266232471756) (lf 7231970447087142141994) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293449)) (node (node (lf 1368227) (lf 123158993305676) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 7010609501709550452748) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 882809985938522174) (lf 15503777959) (lf 15503777959)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 878307491057238046) (lf 10000343173) (lf 10000343173)) (node (lf 516135) (lf 8855446073854818779212) (lf 516135) (lf 516135)) (node (lf 62128917192781) (lf 107762072190996) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317913796814)) (node (node (lf 112709673787531) (lf 9298059812248247402512) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107859607) (lf 14161526846) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 8781478931584518651940) (lf 8120901705) (lf 8120901705)) (lf 136905641107641)) (node (node (lf 12282224791) (lf 112161460944936) (lf 12282224791) (lf 12282224791)) (node (lf 12953575607) (lf 130851011411976) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 9003083058147849257002) (lf 123709958095064) (lf 123709958095064)) (lf 3195173)) (node (node (lf 127004935774343) (lf 131956428636256) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 747685508603494414) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 134155988795496) (lf 136904835915945) (lf 136904835915945)) (lf 3539321))) (node (node (node (lf 13355786375) (lf 131954483052656) (lf 13355786375) (lf 13355786375)) (node (lf 925737) (lf 950362884863918092) (lf 925737) (lf 925737)) (node (lf 64327135043605) (lf 1071947981517602854) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 87420906365063) (lf 13422362648) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639513) (lf 78074452492296) (lf 8120639513) (lf 8120639513)) (node (lf 1007691) (lf 130852890460196) (lf 1007691) (lf 1007691)) (lf 2089211)) (node (node (lf 1269907) (lf 136350985551916) (lf 1269907) (lf 1269907)) (node (lf 106115691421857) (lf 828750301762093068) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 9003056040948131495986) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 57727112224777) (lf 9298113863140357341214) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 8560117990604973473806) (lf 13893214411) (lf 13893214411)) (lf 9150666052578913616040) (lf 10939924496))) (node (node (node (lf 110510650499207) (lf 1080976073842098252) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282388627) (lf 14966587472) (lf 12282388627) (lf 12282388627)) (node (lf 778329) (lf 1044938478381236284) (lf 778329) (lf 778329)) (lf 1135043461982863588)) (node (node (lf 1140957193) (lf 1008900880973791256) (lf 1140957193) (lf 1140957193)) (node (lf 12819341467) (lf 90169080578056) (lf 12819341467) (lf 12819341467)) (node (lf 1663131) (lf 107763280150566) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 8191210140627843104910) (lf 116561118134336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 91268860657676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876165) (lf 134152767569976) (lf 1876165) (lf 1876165)) (lf 3391829)) (node (node (lf 1044928033423917192) (lf 8855364991469339918380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832738501) (lf 6567779561946705330196) (lf 14832738501) (lf 14832738501)) (lf 15772262573) (lf 10940039198))))) (node (node (node (node (node (lf 90119) (lf 13087637548) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 1116998272918945856) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 8560027921910960783380) (lf 61028331806735) (lf 61028331806735)) (lf 16980517037)) (node (node (lf 756683911430455428) (lf 1135023667417153620) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3825623077) (lf 1004396186398179364) (lf 3825623077) (lf 3825623077)) (node (lf 974919) (lf 13154648132) (lf 974919) (lf 974919)) (lf 2023543)) (node (node (lf 88520417992845) (lf 112162400469016) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684976283) (lf 91268592222216) (lf 12684976283) (lf 12684976283)) (node (lf 6510321741) (lf 9003083055948826001446) (lf 6510321741) (lf 6510321741)) (lf 1148555360443547838)) (node (node (lf 123708011454623) (lf 139650862661696) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 9002776796880513089548) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 8560172059089269456956) (lf 1892455) (lf 1892455)) (lf 3359063))) (node (node (node (lf 1089541) (lf 16107724912) (lf 1089541) (lf 1089541)) (node (lf 12684992683) (lf 9298276011418640646208) (lf 12684992683) (lf 12684992683)) (node (lf 62127843434573) (lf 6936804515414115024916) (lf 62127843434573) (lf 62127843434573)) (lf 7584211023)) (node (node (lf 13624500363) (lf 112159850332176) (lf 13624500363) (lf 13624500363)) (node (lf 7852236837) (lf 1044957721042681906) (lf 7852236837) (lf 7852236837)) (node (lf 1630359) (lf 765702101975515172) (lf 1630359) (lf 1630359)) (lf 13872496543863466164312)) (node (node (lf 10000416900) (lf 113260301500446) (lf 10000416900) (lf 10000416900)) (node (lf 8389107757) (lf 7231979435594699227144) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 103365502009386) (lf 1843423) (lf 1843423)) (lf 3375385)) (node (node (lf 88255274378863047984037892) (lf 116562057658446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 103363488743436) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 127556100358206) (lf 62129453998121) (lf 62129453998121)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 1134996726899245086) (lf 13221601413) (lf 13221601413)) (node (lf 909327) (lf 9298276029010826690656) (lf 909327) (lf 909327)) (node (lf 62127843385361) (lf 134150351650836) (lf 62127843385361) (lf 62127843385361)) (lf 62129856913489)) (node (node (lf 918813498284261508) (lf 8265069165716397735952) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 15571083368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 846766895268331556) (lf 16711885013) (lf 16711885013)) (lf 9187586568371679461560)) (node (node (lf 10330573011789929414664) (lf 136350717116456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117023) (lf 6051198665889813790732) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 9002839868166017318962) (lf 843877) (lf 843877)) (lf 3211569)) (node (node (lf 8486322021408760414342) (lf 138554572243056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 6272631653468280750094) (lf 110514274869385) (lf 110514274869385)) (lf 136904835899561) (lf 3416479))) (node (node (node (lf 13356032135) (lf 139651064447102) (lf 13356032135) (lf 13356032135)) (node (lf 3020234769) (lf 14966423564) (lf 3020234769) (lf 3020234769)) (node (lf 134704738771141) (lf 828760198708920370) (lf 134704738771141) (lf 134704738771141)) (lf 8389599349)) (node (node (lf 711647915559436422) (lf 16107044888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106115288719529) (lf 81372987424776) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 93469628776486) (lf 1810643) (lf 1810643)) (lf 1711436586065756220)) (node (node (lf 10551960982613777399830) (lf 13691699276) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624304800) (lf 6567779557548658819084) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 103366441533496) (lf 7852597349) (lf 7852597349)) (lf 3424585)) (node (node (lf 92919941079177) (lf 7822320299542938452008) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 882783597659455502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1925291) (lf 878307490117713936)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (node (lf 4094009387) (lf 1135020368009855054) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644900102929432590) (lf 91269397528596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15369609389)) (node (node (lf 900812294115631236) (lf 1144046259834699888) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4094058517) (lf 1044957720103157796) (lf 4094058517) (lf 4094058517)) (node (lf 1777875) (lf 15570567272) (lf 1777875) (lf 1777875)) (lf 16712130803)) (node (node (lf 79724123619464) (lf 1116998268757737496) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819194011) (lf 7231889363602151653384) (lf 12819194011) (lf 12819194011)) (node (lf 8389369933) (lf 7231925411090868355114) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 123158188531870) (lf 123158724870216) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840311429) (lf 8560090967907697573900) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 1098981670956695612) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 8855355999663247949896) (lf 11611185293) (lf 11611185293)) (node (lf 44535523123217) (lf 101165002326036) (lf 44535523123217) (lf 44535523123217)) (lf 140203907735783)) (node (node (lf 9887652990688889487364) (lf 131951059927056) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091763) (lf 1098994319904112696) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 6936777502612443775012) (lf 6510288981) (lf 6510288981)) (lf 13872496543862660726840)) (node (node (lf 116558232961156) (lf 136350046027806) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472877) (lf 104462731952136) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 882798990822244394) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 1026915284316102818) (lf 138552290541646) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 1071933684510752780) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 13153992772) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 107214598897704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449436175) (lf 1004403881100640264) (lf 7449436175) (lf 7449436175)) (node (lf 101553901350691461164236816) (lf 846766900637040676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1657386792662138960)) (node (node (lf 1171471) (lf 8855446040869469945872) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 5239505895649074839560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454554312) (lf 104464611000356) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 8523849851)) (node (node (lf 10330573028832560971784) (lf 105564659515436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200551833759) (lf 6936642381429482881036) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 9002857882564526833714) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 57727112241189) (lf 139654889193596) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 8781397854696597929998) (lf 128107668906121) (lf 128107668906121)) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 918844288233209928) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583670289) (lf 1044957719029415956) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206549) (lf 846777895753318456) (lf 134705007206549) (lf 134705007206549)) (lf 136905641320661)) (node (node (lf 927828394321764486) (lf 756691601501437976) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105565532897448) (lf 1044923083607834632) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 8560118003799113007142) (lf 1827019) (lf 1827019)) (lf 16980599029)) (node (node (lf 105014166282395) (lf 16107618416) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 8560027917512914272268) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8560172056890246201400) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 128104447402121) (lf 7600959372857044434988) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132727140365) (lf 130851414065166) (lf 51132727140365) (lf 51132727140365)) (lf 16846250155) (lf 1080971122617221136)))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1204359) (lf 1204359)) (node (lf 4094009381) (lf 9298077853035035983936) (lf 4094009381) (lf 4094009381)) (node (lf 131405532684431) (lf 7231889370199221420052) (lf 131405532684431) (lf 131405532684431)) (lf 1080992568731861164)) (node (node (lf 2885787659) (lf 9663873040) (lf 2885787659) (lf 2885787659)) (node (lf 7852154901) (lf 14966620196) (lf 7852154901) (lf 7852154901)) (node (lf 1777815) (lf 6789149506826970382372) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 10134659219) (lf 1008922871206674456) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065187482) (lf 93467615510536) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 14832804045) (lf 8560118005998136262698) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 8560117989505461846028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 127555966140476) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (node (lf 516139) (lf 8855446071655795523656) (lf 516139) (lf 516139)) (node (lf 53331750395977) (lf 103364025614356) (lf 53331750395977) (lf 53331750395977)) (lf 140203773452495)) (node (node (lf 9887797121270128132100) (lf 7822176171160722800656) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 14161510460) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 97867541135396) (lf 6510288969) (lf 6510288969)) (lf 136905775456441)) (node (node (lf 10671546515) (lf 12215189544) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 9127460872) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 11409162282) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473695)) (node (node (lf 10847144904496058220550) (lf 136353669906516) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 134149814779916) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 15972810832) (lf 132506789404873) (lf 132506789404873)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 107215270101056) (lf 9597689991) (lf 9597689991)) (node (lf 925741) (lf 122606285062156) (lf 925741) (lf 925741)) (node (lf 1990867) (lf 828753601639153702) (lf 1990867) (lf 1990867)) (lf 16577896691)) (node (node (lf 5301854223) (lf 11543085080) (lf 5301854223) (lf 5301854223)) (node (lf 8120705081) (lf 9002641686692668473352) (lf 8120705081) (lf 8120705081)) (node (lf 761883) (lf 1071946878650286116) (lf 761883) (lf 761883)) (lf 2072827)) (node (node (lf 10671579283) (lf 116559775957036) (lf 10671579283) (lf 10671579283)) (node (lf 4362575929) (lf 81373255860236) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 107764085456946) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 3825541157) (lf 7379472335485979164702) (lf 3825541157) (lf 3825541157)) (node (lf 1044953874296258696) (lf 6936777490517815869454) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8855486620552901755048) (lf 3506559))) (node (node (node (lf 79791760605869320014209030) (lf 1144024269602144328) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7583834129) (lf 122606553661476) (lf 7583834129) (lf 7583834129)) (node (lf 9003002018649834406036) (lf 12349341752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641205973)) (node (node (lf 1140973581) (lf 954855485616750616) (lf 1140973581) (lf 1140973581)) (node (lf 136352328261800) (lf 6272631650169745866760) (lf 136352328261800) (lf 136352328261800)) (node (lf 2056403) (lf 103365233573926) (lf 2056403) (lf 2056403)) (lf 1139548161054572732)) (node (node (lf 105014032031895) (lf 109964048269376) (lf 105014032031895) (lf 105014032031895)) (node (lf 46734412161093) (lf 6789149493632830849036) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 9003056044246666379320) (lf 15638241477) (lf 15638241477)) (lf 3539279)) (node (node (lf 128105521160329) (lf 8265060173910305767468) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493409292) (lf 846764700808478740) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16175161517) (lf 1597464)))) (node (node (node (node (lf 1597579) (lf 14228676692) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 9298113881832055013440) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978770998018190) (lf 6789203541226405904404) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1957999)) (node (node (lf 13624254603) (lf 94567664025616) (lf 13624254603) (lf 13624254603)) (node (lf 3825508373) (lf 14966636582) (lf 3825508373) (lf 3825508373)) (node (lf 1827015) (lf 91270471270436) (lf 1827015) (lf 1827015)) (lf 16577781943)) (node (node (lf 12013756563) (lf 12215107614) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 8560117987306438590472) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 846770193803214890) (lf 794719) (lf 794719)) (lf 3326217)) (node (node (lf 1400995) (lf 131955086458956) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 7231970430594467725324) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 8560172060188781084734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309923))) (node (node (node (lf 11074084997) (lf 900827138461597726) (lf 11074084997) (lf 11074084997)) (node (lf 319503) (lf 9298113889528636407886) (lf 319503) (lf 319503)) (node (lf 53331750395921) (lf 1071938082557263892) (lf 53331750395921) (lf 53331750395921)) (lf 1144046262788374734)) (node (node (lf 95117487743109) (lf 7600977371862391160848) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802102669479) (lf 134154579509328) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 9002839860469435924516) (lf 5973286937) (lf 5973286937)) (lf 136904835801273)) (node (node (lf 12282159239) (lf 113260972589096) (lf 12282159239) (lf 12282159239)) (node (lf 12953575583) (lf 134149546344456) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 130853293113386) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227941)) (node (node (lf 127005875298439) (lf 136354475212896) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 828750301896310798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 134156391448686) (lf 128108608430249) (lf 128108608430249)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 136351656992888) (lf 10134610055) (lf 10134610055)) (node (lf 532497) (lf 1004406080392364044) (lf 532497) (lf 532497)) (node (lf 102762974726248130400632900) (lf 11141382182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 113809185431687) (lf 13690830872) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737953443865) (lf 720657313366704136) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 134151425392676) (lf 614427) (lf 614427)) (lf 2056435)) (node (node (lf 1269899) (lf 138550008840236) (lf 1269899) (lf 1269899)) (node (lf 106115691389089) (lf 846764700271607820) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925283) (lf 127555295051826) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 3825541129) (lf 9371954882630858309662) (lf 3825541129) (lf 3825541129)) (node (lf 15772262603) (lf 101164599672846) (lf 15772262603) (lf 15772262603)) (lf 7449960491) (lf 13087408144))) (node (node (node (lf 92918464454789) (lf 1117004870861127756) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308953267) (lf 134154579869812) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 1098981673909780540) (lf 729159) (lf 729159)) (lf 1135043461982863572)) (node (node (lf 44531361882121) (lf 1080958476085461016) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845889725) (lf 6272640657369000624136) (lf 16845889725) (lf 16845889725)) (node (lf 2056347) (lf 1044926379995037734) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843072142) (lf 123158187999296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 6789167508031340363788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876133) (lf 7231979464182001549372) (lf 1876133) (lf 1876133)) (lf 3424597)) (node (node (lf 1044936279962468488) (lf 8265096202707324796972) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758931085) (lf 6789140490831622602772) (lf 13758931085) (lf 13758931085)) (lf 16980517093) (lf 13087522846))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1491107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 1135012671428460608) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 9002749779680795328532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16174915757)) (node (node (lf 900799099506311300) (lf 1144030866671910996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3825623061) (lf 1004403882979688484) (lf 3825623061) (lf 3825623061)) (node (lf 581655) (lf 134151156957264) (lf 581655) (lf 581655)) (lf 8523817079)) (node (node (lf 88520417992841) (lf 123157516910616) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845873323) (lf 6567806576947399835656) (lf 16845873323) (lf 16845873323)) (node (lf 8389402717) (lf 130853024677926) (lf 8389402717) (lf 8389402717)) (lf 1148555359906676926)) (node (node (lf 123708011454609) (lf 112163608428616) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 93467883945996) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 107764756545596) (lf 7449944167) (lf 7449944167)) (lf 3424599))) (node (node (node (lf 872488965) (lf 16644333688) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 9372081002112122585152) (lf 11611234445) (lf 11611234445)) (node (lf 44535523155985) (lf 7010591491709087449108) (lf 44535523155985) (lf 44535523155985)) (lf 8523735119)) (node (node (lf 7453250302387237781643) (lf 113259361976336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852236821) (lf 14966734898) (lf 7852236821) (lf 7852236821)) (node (lf 2023575) (lf 8560054952304818077732) (lf 2023575) (lf 2023575)) (lf 13872496543863466164280)) (node (node (lf 116558232961156) (lf 116558836432926) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 855758701360300040) (lf 12953559213) (lf 12953559213)) (node (lf 1827023) (lf 8560145027595900534826) (lf 1827023) (lf 1827023)) (lf 3408153)) (node (node (lf 95119098552453) (lf 123159127523406) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 104463000387596) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 9003083069142965534782) (lf 66527500509225) (lf 66527500509225)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 1135014319085289502) (lf 11074183301) (lf 11074183301)) (node (lf 4228210727) (lf 1004384089891045384) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192721) (lf 765702107344224292) (lf 62128917192721) (lf 62128917192721)) (lf 7584211049)) (node (node (lf 918828891648401546) (lf 8855364976076177129488) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925142) (lf 15973736558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 8560136017098110894116) (lf 15101272265) (lf 15101272265)) (lf 1121531562716496056)) (node (node (lf 10330573028832560988180) (lf 138549740404776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819292319) (lf 6272559594774731063308) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 101167015591986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309873)) (node (node (lf 1035927981061849222) (lf 139654083887216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 6789140487533087719438) (lf 128106595147913) (lf 128106595147913)) (lf 128108474212521) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 918841539252813888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583670313) (lf 122605076611086) (lf 7583670313) (lf 7583670313)) (node (lf 134704738771093) (lf 846774597218435122) (lf 134704738771093) (lf 134704738771093)) (lf 8121131093)) (node (node (lf 7600770206283894702214) (lf 16643981336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136902151184567) (lf 747685508200841224) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 6789203551122010554406) (lf 1810635) (lf 1810635)) (lf 14020088513050675216444)) (node (node (lf 10551960982613777399822) (lf 13825917006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624272032) (lf 6789140486433576091660) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047258181) (lf 855785089639366712) (lf 7047258181) (lf 7047258181)) (lf 3457353)) (node (node (lf 128104447402149) (lf 9371954888128416448552) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 107761669537806) (lf 1679437) (lf 1679437)) (lf 16846282987) (lf 900827137522073616)))) (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (node (lf 3020251149) (lf 1008922876978135124) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644899552838074382) (lf 6567806583544469602324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980222125)) (node (node (lf 1138699) (lf 1135043458626453624) (lf 1138699) (lf 1138699)) (node (lf 7852236851) (lf 1071972720797663268) (lf 7852236851) (lf 7852236851)) (node (lf 1827033) (lf 15973220462) (lf 1827033) (lf 1827033)) (lf 17114800375)) (node (node (lf 87970662170764) (lf 954873077803057176) (lf 87970662170764) (lf 87970662170764)) (node (lf 16845889707) (lf 765686708812726280) (lf 16845889707) (lf 16845889707)) (node (lf 15101305045) (lf 8560090984400371990570) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 131954818023496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 9002812825677532119052) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 12617121852) (lf 15638257863) (lf 15638257863)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 16912449603) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 9298077857433082495048) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192783) (lf 7231970434992514236436) (lf 62128917192783) (lf 62128917192783)) (lf 132507192058063)) (node (node (lf 9887797105876965343236) (lf 136349106503696) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 14161477688) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 801730898994544676) (lf 5973385289) (lf 5973385289)) (lf 13872496542763149099064)) (node (node (lf 14228299908) (lf 138549069316126) (lf 14228299908) (lf 14228299908)) (node (lf 138551351550124) (lf 882780299124572168) (lf 138551351550124) (lf 138551351550124)) (node (lf 12986944728738600517712) (lf 8560172049193664806954) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 139651802185806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 9395896332) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487591464) (lf 130855037943876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3252619))) (node (node (node (lf 1105927) (lf 900827139132686376) (lf 1105927) (lf 1105927)) (node (lf 368681) (lf 1044957718224109576) (lf 368681) (lf 368681)) (node (lf 696403) (lf 90170691551268) (lf 696403) (lf 696403)) (lf 16175194345)) (node (node (lf 2080514063) (lf 9298275985030361579536) (lf 2080514063) (lf 2080514063)) (node (lf 1515577) (lf 5460866824533992112136) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 8560172045895129923620) (lf 778333) (lf 778333)) (lf 17114833147)) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656606) (lf 7231790286609372577804) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 103366038880306) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 3825541159) (lf 819747501761691678) (lf 3825541159) (lf 3825541159)) (node (lf 1044953874296258756) (lf 6936741461720796839950) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 136904835670185) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 927851487487967304) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362412049) (lf 1098994317488193556) (lf 4362412049) (lf 4362412049)) (node (lf 134704470204565) (lf 101165807829048) (lf 134704470204565) (lf 134704470204565)) (lf 139104664576213)) (node (node (lf 927828394254614662) (lf 900806791724777496) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1116998273120780456) (lf 1098966279136378888) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056415) (lf 9002839861568947552294) (lf 2056415) (lf 2056415)) (lf 16980598973)) (node (node (lf 88521357582479) (lf 16644489336) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 9002749775282748817420) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 107764488110136) (lf 6778560549) (lf 6778560549)) (lf 3440975)) (node (node (lf 101716168319113) (lf 8265042159511796252716) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458500) (lf 738678309751390228) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 15772246187) (lf 1135014318145765392)))) (node (node (node (node (lf 1597575) (lf 13825761358) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 7822347334334842257472) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770998051014) (lf 8560054943508725055508) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135039063197843628)) (node (node (lf 9597722763) (lf 954842291477086224) (lf 9597722763) (lf 9597722763)) (node (lf 4094107685) (lf 1004403883113906214) (lf 4094107685) (lf 4094107685)) (node (lf 1728711) (lf 6936723459416915230756) (lf 1728711) (lf 1728711)) (lf 16577880247)) (node (node (lf 10403094675) (lf 1135023662652096536) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065121946) (lf 7231925392399170682888) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980353237) (lf 9002839863767970807850) (lf 16980353237) (lf 16980353237)) (lf 3211529)) (node (node (lf 319523) (lf 113263388508236) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9002839847275296391180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 130854501072956) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 100066498166814) (lf 4630814725) (lf 4630814725)) (node (lf 352271) (lf 8265069198701746569292) (lf 352271) (lf 352271)) (node (lf 62127843418185) (lf 104463537258516) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762366017742)) (node (node (lf 9887797121270329483268) (lf 7600833256674315042832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015777091735) (lf 12617244732) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 6936804524210208047140) (lf 8120967257) (lf 8120967257)) (lf 136905641238745)) (node (node (lf 12282159251) (lf 105564391079976) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 9003056017858387312648) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 9003056036550084984874) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079)) (node (node (lf 100616656707719) (lf 138552693194836) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 6051198666989325418510) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 16375513168) (lf 132506789404841) (lf 132506789404841)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 112163273752652) (lf 10134560903) (lf 10134560903)) (node (lf 532521) (lf 950349690724188172) (lf 532521) (lf 532521)) (node (lf 1728659) (lf 91270203179046) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 87420906365067) (lf 1490968) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825541145) (lf 76974940848136) (lf 3825541145) (lf 3825541145)) (node (lf 1007699) (lf 11006509092) (lf 1007699) (lf 1007699)) (lf 17114816755)) (node (node (lf 10671579275) (lf 123156845821996) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047702584) (lf 738678309214519308) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1044932977064804402) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 2751766537) (lf 7822284265248361283614) (lf 2751766537) (lf 2751766537)) (node (lf 1044953874296242312) (lf 8560090969007209201678) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 9150634525732254580904) (lf 3539327))) (node (node (node (lf 79791760605869320014209028) (lf 927853686511222860) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11216124835160998084624) (lf 116011094507580) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9002984002601856041108) (lf 882808891795603516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461525)) (node (node (lf 1140973577) (lf 1116985074618007576) (lf 1140973577) (lf 1140973577)) (node (lf 12819341491) (lf 6789140484234552836104) (lf 12819341491) (lf 12819341491)) (node (lf 1728667) (lf 104464745218086) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 112163071557696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 7231871351402665394188) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 3211601)) (node (node (lf 828755251310133384) (lf 8855355984270085161004) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980293) (lf 882793497827508244) (lf 13758980293) (lf 13758980293)) (lf 16980467917) (lf 107213658325016)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 9298167925027583557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 6936777493816350752788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69826572574827)) (node (node (lf 11476787339) (lf 12214992912) (lf 11476787339) (lf 11476787339)) (node (lf 7852204069) (lf 14161362986) (lf 7852204069) (lf 7852204069)) (node (lf 2023647) (lf 6789167521225479897124) (lf 2023647) (lf 2023647)) (lf 9372063017957968363702)) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 9002839845076273135624) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 8560136020396645777450) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 1466531) (lf 136353133035596) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 846753701128798220) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 107764890763326) (lf 1908841) (lf 1908841)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 918841536971112478) (lf 13221568645) (lf 13221568645)) (node (lf 909351) (lf 8855446074954330406990) (lf 909351) (lf 909351)) (node (lf 62127843418129) (lf 9932767252) (lf 62127843418129) (lf 62127843418129)) (lf 1144046262788341966)) (node (node (lf 112709673787525) (lf 8265060158517142978576) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642841255) (lf 1728592) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 101166076067876) (lf 8120901657) (lf 8120901657)) (lf 1121531563521933528)) (node (node (lf 819742003734659206) (lf 116559507521576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 720654015100207116) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764448) (lf 134151828045866) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309861)) (node (node (lf 819747502366670982) (lf 138553498501216) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877768) (lf 87970460336142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905372803301) (lf 3219847))) (node (node (node (lf 11208351879) (lf 136352529563768) (lf 11208351879) (lf 11208351879)) (node (lf 925761) (lf 1098994316951322636) (lf 925761) (lf 925761)) (node (lf 102762089264516544363790356) (lf 828755800662409258) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 113810124972175) (lf 13825064984) (lf 113810124972175) (lf 113810124972175)) (node (lf 66524816023593) (lf 6051198663690790535176) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 6936741474914936373286) (lf 1007643) (lf 1007643)) (lf 2056427)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 1044923083876270092) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 130853829984306) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 7046897705) (lf 864791195288076328) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 103363622961166) (lf 13758980235) (lf 13758980235)) (lf 1958123) (lf 878288798419763216))) (node (node (node (lf 110510650499205) (lf 1135019269370642508) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308920467) (lf 1728672) (lf 16308920467) (lf 16308920467)) (node (lf 974937) (lf 12617777212) (lf 974937) (lf 974937)) (lf 1117027414004498644)) (node (node (lf 5435957261) (lf 1116987273641295896) (lf 5435957261) (lf 5435957261)) (node (lf 12685041835) (lf 6789149491433807593480) (lf 12685041835) (lf 12685041835)) (node (lf 9224371956932425629850) (lf 11140726822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 8191210140077751713934) (lf 131954281152576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 6936741460621285212172) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 855787288662622268) (lf 16443547845) (lf 16443547845)) (lf 3473749)) (node (node (lf 1044936279962452104) (lf 900825490804768832) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832738445) (lf 6936714443421567451156) (lf 14832738445) (lf 14832738445)) (lf 16175112397) (lf 11275624488))))))
set_option maxRecDepth 524288 in
private def p31947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3e75887b08f0b1f343c2848a9e1b1a5434c85628eaf1494263853a8eab1d5c3aa4f0b8fa61dc63d587709e131b3c3824f0780da052a782c5131de13c0e33286a89e030ca41b24eff8df63acc2994b1396260c5a77ec52b0696133a77dc4bb1df316843564ef78a420ce474e452f896a11042974ef581be379a779c45509fd3bc61948eda9ddf01b40a24eed892a3ae2775c57703593ae62958eb89dd312d422185309d730cf426744758a2e11d2397c74d0ea61f343cc872f0f2e3ae40b24e5188a23942773cea302661e6c0b287398eae1ce2772c5110a793b8e1528cb49dc31e4c76fc7b70e513b76348868d0ac539ce73981649db71b5437a4ed98e9a1d4c3e687990e5e1e5c0b284d50a653b5e31884169dab14a41a2817909fa1c12769c6d90dae158a768c041024a00640644ecf88aa1b5c32f4e0388a2380a766c5290db60d2c3854ecb88a211d2764c37f08e13b1e1ed84009d8b15c43094ec388a211c2760c7990f2d3afe1ce84b50852147c283853319fe1e3c11e87cd0eda103272cc5df0c9e39626eccdd9028d3af609c808d874612a2045c08b0012023275dc523019e05a275cc4810a653a3e314862d0ac53a061908e8e8f971484299878f0f9a1cbc3e58e809d33148474c472785a61c9a742c4b3089e3a1275bcdc906ae1dee3cb87990ea51c9e22784b30266048c0a387250e4e1f343e2872f0ef6059426a84609d5f140c7574eb5899617243634e879d0e1dea759c78f1d631f343e54eaf82463a32756c1590a56133c18a813502760a02755c78f1b913aa61a3813b099d3a9e26a86e69d4b17243284ea3897214ca750c6fb0f961f3474fc74d06ad3a7631186fc9d370cdc2918e998a0e39bc74587c308fe1f143c885328a7f149429f4e97873e0f5274ac7730dcd3a4e3e287c29d231e043cc87c90dcd1d8e3bd87c50ec53a3e37387731b911df63db877c9d1b113c25684611bd63722745c5210d9a39bc37d8e898f863a1e3e287ce9d0b11840a38e838ef61f143934e8182ca122437d4e7f8db61a3c73ec529067e1c1229fc4c90a7d39ee2c587028ee71dcc3e146718cd619c42b147378f321cda73cc6930d8514fe289853e9cef1aa473ac7970f321ee2739c3570e5e1f343a64e718a521a3c3824e6f8d9a1b9a30dc5250c3539b626286c2834b00dc0d24e6b8a2a0dfc2394e6985c212fc0a54e6781362c2a732c59b0b3212a2731c5eb0c71393636d8e338d361c126f6c19b0b3638ca177c19b05de0af4254859b1c990bbe0cd81c105de1a446f64e618082032272fc7b90e571e643954e5d8afe11bc3414e5b8ae2174a72cc5710c2938961178e248e8b1d1439d4e2d8b2238b272bc6f10af21862065c5970c71031e063800b01953956072805d09511d9e24884930ecd394e2c586389ca3143c23a4e4f8d26132c2e786c49c9b01940e14e4b813e081a712c041019238941974e49833e1964140475d8f1a1d72723c3f907fe13fa722c3a107a9390e378832e9c83046471fc041024938f62c685629c77024407a80ac9c73130c2544e37809211bc0964e359bea1752719c065038937b62cd84a88d9301246f646c18d82124c36447a38f5e1e8a718c5df0c2538be0ae815b004538b602f81c68e3f1efc38f4e2b8ab218e2714c57d0c25389e2c386470b55389637986ef01310e661b683fd073137160cc8dc49c470fec1fb84fe8e5b052c389c7130e5938861b683989c3f01942544e1d8b16174a70dc199008608a40d54e1980be070a3dec71f0e8b1efc3a247438f7a1d0a3cfc1990096160c0d8470f8a8e1c3c3cf4e1786de018420a8595075138563088e138bc2178c27f4e118bbe18e2707c563004606f42b180230d3a383609e82ca9c1706642c08659036600341404e098cb219ea703c5e5040d38161b6804b0b060e52701c4c508ed30c624a82ca8e471e343914c058e421d6e3d7875a965706640258583035d1cf63d7873c9627027c585c5eb040d186e28784c10a79185e30b854b0c3503b63e6872e81d703ac00980ec919f196433f48c9919219a44674a13942630141538cc694270a941548c309223284c169891096032c0411c823516552c06589824316152bf65808afd04762c2a580c233046a2c02700c6590ae619e26ffc5630c5e18526fec5971bf7177c3204df98f6a1edc3a847678a4a1c0c27c84168bb71eac3b345d98bb615242ec4af983a6072c57c4df78a4a132429f4de58a4a37926f0c5271bc137d61e483c3095137ce2f5863a8bdb17b41034df1863237be36f86dd0ac50f5e6e8817f02ae008a1e9c3d709220f4a6f6c36d08de15fc1cc45e78bd2179c27f4deb8f2216c63e2877a8b5f16c42a285ae9bd3055c05347738f8a1e42388c7110ee5120e24484830df5379e293839f1bcb0f6c20c4de38a4a37861cf841c9bbf0e7c29284189bbb1b6c383463f8a4a144429d463d8c7e154c31e4ddb8a4612fc09982e102d2052c6ecc72f0f9a1c926ebc6fb1bab1cdc3cc87d49ba717bc27f43138eb21efc3bb4311862613f41884dd1826a05540bf4dcf8ae617426e6c5f70c12158a6e5c5f90c16158a267c15902f111ee227847b099e11826e4c51d095a140c2994a0582f20554092490992120b4c502409d897214ba04cc099013a13fa6e3c55d0a96371602381b29b8704641404dc1832a06926dfc0410189) (ReplayFast.packedGroup 6 0x104c1f24f379e6e1b4c37a4eff8d0e3bfa7eac39d08113f4e01f83929fa315e43094fcf87ba13fa7e6c4a508311ed604185cd022604441e98045012e032209ec13d0f693f2e3ea8fc98e6e05a27e3c6871e4d3f160ac817e9bd737ac22e4fc38dde13fa7e0c0830996173c74b476b8ed61dfa7dfc5030cce3e9a7dec40d1e161bf23d6c45f0b621e442984711880e193438887ac9e5b0e747964fbb826a008a7dcc6871f6f1b3437d4fb582b205da7d9c4b90a6d2fde1ba8bf69f6315fc1ca4f199e3211727d7c3db082d1a0e1ce840c8cfb1a0c2a6867c9e2312cc331850b08c23a142d884891e213eb626485428e8b37043a282769f570f642044fa989ba10227d3c5311bd611827d2c135023d3e8e2cb81c68a8f179c31d4007800e151a7d0c6230dfd3e7e34d87049f3b17341e941459d060512706c1b71c193e6e04d80c887770eec3524f998a1e130429d4f8f8f0e3e3c7c983730cc211e27cbc04b0b0606ca7cace750a6d0eee24283ba9f2716843574f918f1e14da7c7c7650f0e16841dd84850d593e3636787029f170f642034f8980920e527c3c0df07b610627c2ce8308bd3de6264863e9ec7173c1e94ee98d9a3bda76cc57507213af639f8723016d3a363d786509d030e7406a851e9bff172457cc39f079d281601d803f08e51f3609e87c580b612a21c4c3891d851efe1cf83d08f6f143c29d47b5826e008a28fc51f1ef10e1622883848f5f177c6ff47ab8a0e3a0228ec51d1db11cbe28e872e87af14ac1eb47a78a5628123cec5031d191c9e29187268f330a9c7b1478d8a3a3ba20d2c56f03491e2e2958ebc8f13074457c41678a46059a29bc51d0a6d0de61b5837886f70dac1bd437d86d60df2231c44f08c5102628f840888c3113c230445d889e117229ac51d0a691bee29086fa82c7148c0b141698a4605a237ec5210df91be629086f88e031484380440f8a3e103a206c51f0819101e28f84068817147c20541b58f3206d238cc7af0e311d663df87588e771efc39d476b8f561daa245c7b709151e1e3db87b48e931edc3a447698f8a1da2270c7cd09c11d2e3a587a68ebf1d2c3af471b8f1a1c6a2a3c79d0a8d13863c584e089171e1c24541b58f12122a0cbc197036914be28e852e82cb148c0b245318a3a14c208dc65902360ac41404ec98986145476446ff8a421bfa73dc5291cf53e0e0c38f1a9c5b066c7164e4b833a392a727c2e91c9d38660cd8e189ccf067473348cf8b02233a6f9c5971be517b60ce85ec9bbb14a46ee41b3833206ca0d8c19903610e461b68390872f0db41cb465f88aa197a08fc457023d06b60cc81ac835f06640d741ab833206aa0e2c19b0389071e0cd81c68a7b149429e41c38336070a0e0c19b038106fe0cd81be88f3114423c447388a211ca23bc45108ed0f961b883e487270db41c9439586da0e5220cc5270831150e292854287530dbc1d44207833a081a20dc5270835105e2938416883b149c20e441f8a4e107a385c5290e151c0e29487028e0f14a43834281833e0a026e1c19f1b8505f6295817c82ef14ac0bb44cf8a56133a0bcc52b02f105ee295817a8e0b14a438247098a521c227c0c4c71dc93cbe1a38f2e9eff1b3c7384f2186863c82767c6951d9d3df6263863e9ba314ac6e8417f8a5605fa7bdc3a109513de60b184dd08113dde1ec83ee9eeb0054095409d897214740a58ee101393dce25c8dc90e5b1cb43cd4f7189963dbe2e486be9edb3c3c3544f6b807202127b4c5550ba51f0e28386cd0d0e1f0a73dc6991cf53d9e3678e329e93048c7a44f658a4e0e7c2544f6385420aa465b4f6180d20dcc1e84f5f868e04ec1634ee58a4a3b927a3c44f0cd21182751c7810f911e5e2bb85d48e53147475187970f261e643db87b90e5212fc17180710b4e3d1a299c51d0a651f0e25b87c29ebb0b1437347c38f861b9a7adc52302660592775c1991dd51b4e36986d10ac53d662d186870d591d963db87649eaf3b840a14f4f8bfa3d3a7aac31d0de93d4e289853a9ea3144c2a04f479e8e052a7a7c5f10ac53d36289875693eb10844fa4f4b9cea1ab274ec5211d391f2e3e5848108fe375a2a0c52503061502719c52b069a38ca3b0c76d0ec111c605f802288bf113c22f438588e23b241c286149e93199c7424f4789121ab27a2c5df1e1911d626284749e87193c35f470d8d1e1b0a003c0070f1a1c32773c5231dcd2c2e0ce8b0a9e8304cc0a34f3f80d6052a76bc39f1dad1e063cc87809e7b144c79dc4c90a77149429d476d8f9a1db2703c5131e3505360ce8e068287053424081429e73051c76f875088eb114423a4ec988a23b22735c4511cd5393629583471c991ea63d587a89e6f1a442d986be96271a6c5898ecc88eb19cc23a4e738a4639ca3e1c6a9058b0b143e14b138db60d240ac8b131e5d375e2908dd69cbf12fc72f4f3585b61aa2799cf190d513a862908ea09e630d0c2948e4c9e5f14ac09d815902fd3cb62d083be9e570f6c27f4f1d8a523c72794c6a9054e051a793c4b71b92199c73b4eff8a3a141c3668efe9cbf051c72f86a89e4b0cec2928e4c858b1f143d942c38586129c1624f2382663a126ebcdd702c93c8634d8f098a523c2278fc4e909d60c5278ec3491c993aa62958ea89e3714942a04f198b621eca78bc2d51e2b199c3544f138d0e3a2a788c7b30d51)) (q (ReplayFast.packedGroup 6 0x43b619e817aa1d704d475c50e9a1ae0b944b550e78b5a01cc872c71b0f49438e0aa84fea1c3026c01c80c4a1bf108c86dc3d90815397e3308e5ea1af0b3c17282eb21ae25bc0c290db123a148c4b488d712e612c4333812321aa1a1c74281490a12258c7be8964a1b70b3c17282eb21ae0d7c1ae896f030a436c4b8866512d2235c86a90c182464302826c4c72099437631086fea1b7144c836cf090d9e1a5483686f48cbb19741404fbb82723eea86bd0d721b30b9446b50d785ca25a4094812317f14356099891ca1a71a1c4b94ed58926125476a501589d613a41a2901521a30d1438250cf82522fe2866c6631e65432e2888f1aa193020c26383d49e673ccc22e50c78ab21852862c3e509fd0fd6284837507e9430e5fa828b17dd3c8e2858f22a183142c742507d8cfa32427bace9108c1376636c870a979b36dc6ac829319ad2dfe39e872096d30904121823b17992d8e5b1820b042e08545bf4b6396d22d8c10c8ca096d3083c1068b68922b00247ba47bb808e1e162c081b28d57140c79143af896e24520a4c44f075e1de43c185b10f0a1c4c3d9814907621aaa23dc1331bb23d6a231c0491c410ebe227847b08c60ebc0a487250e261e143dd907c875f0ebc1db87850f621aaa85fc4d30a65245625884bf122942f62c7858d0951429628184609dc7429485e8ee31a9d42f614782931995429666e90a51b3142ee2be822d036542e633385092039117e1ba845e9d473a8c73750b78cca3db63668f6d0df542d635490b39cea14c2858c4bf0f0e3b7c3568489028d42be32c8dc2a15b002c10350ab844e0532854ca9515720a2c55350a789aa134c6eb50a585163582851c2050ac5245e3338665122d428659f80fb15b1427e2238534a13b14741ab509ba1060f3a097c2e70d263ad2094c12f001a04a284cc2e72109425e19e8360a12b132c6ff50938cc61aa2848c4cb0b920f3a847c591038d3d6613e86809cf31324714c2e71cf127f602180c291f3027c01143c18bca38a20a2c94d11f227f40c38185113a246c46a895912aa04cc25983c10a263d344a7806d1de2180c3308951024614240a243c1923604cc44e895d0782256c4a58f251eb2257a1e0c95d0a1612cc264863f12a2252c17386931d6a1b0c363894f0cc2167c036837508720f02845c4e70a7527f64a689fd11aa25544ab894b1e42257c845895b211b1a1c16d8f26a117252c844c2e7210f0ca4842c33b06c13cfe1718f3ea10700fc710508186e213fa79ac6651e6941fe1728360a0fb0eb4355507b86620d8275dc3391d7541d6281853091f718c420b48f9929a23e40c2891b11aa255409988fb1e7a256c4a58f2120ea257a47dc94d11f223544aa81851236061c44e895d129623ec4ad905f1e4a257a82fc1331eb31b343438fe491f7257428584c905ce1a4c36186c70cc2167c7ac88fb129d3d66259844500da0f041ba863f12a123ee3218f7d0c2d23e64ab88d5129a27f447d894b1e4223e44aa894f0a0611042988f590f2216c483d84cd20bd41ee47c869312aa417c24a833b058e09ec0918129187d41a6253817e9fdf3b4c38148fb929a41a424984cb13fa23544aa895712b641ec4af8fef11f6111c7df4fef8d0e04cc7f7507b867e3c2283cc5ef040d41de2f780a5040d41a68348956a0eb1a1c7f75069929a27f483488f912aa140c6e487910b62417e4aa88d51296417c0918460a0bf2554330866720bd41ce02181b2a0e31a1c354506f8b7a171c2b1506991f241a47ac8956a0db15e433f4f5992aa37243c98787059e252c17282e71266257c7ac895aa0d715e42ef8562a0d33c844a549fd92aa27f44ae50678db60c52832c72b0295418e7588ee8a0c330141bc505f9cf2256a82ec2e30b461aba813c0d1204e102a82dc5cf0d8d27f647c89571b921e442d88f4711a923ee44e8181123523e647d88f9097227f247dc4b3095a23ea82cc75f0e81415e31a86330ac541562bd83948ed70ea425443f588ba1dac1fa41b5836a1ee2829c48b0fa140ae8158162a0a3155433d504f8afe0e42826c5cd07a9412e32b867aa093025c0615047873e105a808d01107dd4116346865e872701141c95043873a3e2a3d6c503095a10d41ba87aca0830374011503f8af60e5a81ec05f038d40ee34786c6a0730ecc1db8b34a06f1b3c81ac68f0e0540ce13e865ea06317142b1502f8b063882816c7710f2940ae2438408a053108c7c5502789ba058a812c5df0c29408e02c81f8a043131c2a1501f8b961b0257cc37f15f140767998460a03701141ca50199d461b8a80bcedf1fbd40562538178877f0e7406883bf1fbd05160a28460877f1d941df5013824605147a343f187e2404626d86e29e8f142c0918f46a01f1a4c363500d8b9e17141ca500b80aa021a804c34b2005401e0439005802a0492801c6db0e0940063b88734811b01740464fff82463a127dfc4b902463efa7fec6cd0df13fee16d81471ff312243544ff78082030a741ce8302853fd63b68eb1080e3fce26d86f89fe3137c37d408181020e1c1e84fef85b6199c0918e5e9fdb0f8431584169fd71a1c366848b0f8e1b8a7f4c6cd1fcf1a1c37c4fe5819e0ce40b48dd50df53f8e01d80868ec7006409243c187821d8c22e4fe1813e2c2a7efc7330ede147a7eecf0d0e053f6e34386fa9fb3189c37f4fd78bce) (ReplayFast.packedGroup 6 0xf8c20c51eda32218442f08702a033142c80c8460a063143c23946eb8b7640c2372c6e509a61baa8f5c5250a56062a7ecc7390fae3f628f4c4d309be3b9a8f3c78f23cb3ac48ca51e38e721f5c37e4399808a15ec1cc51e1952a085455c51df8012002c07751dd833e067418c50ab813642aa8edc65f0ac5476602c8084953b43642d54a5192662a740e581d103a62a5452891c71589475e00780c8a3ab010c0d551d38aee010c0d751d1952a082c55051cf856a0d3a545c591038129761a7831494b32a2c52e821514b12a2e10b8219151547360ec82171265472e2c882b503814726532820f1541471e2bb81f3237700f40d74aab83da2aaa546c71b0e7d293e2a986149493292452781d7151929260ec8a48a2fb0f64366917c9557164402c81c4949307845244a978b2e0702543c05f037d2a0e2c891ba949b2aac5268aab03922a1c0e781dd150647045244a4d8392072c0ea81d7152e470452651c580b2070a8e1c059037d470602c89e18b22070a4e7c9e10672273a8dfd1790df946f66f981fa942312d45084b7f96fe02b28ddc1c3002e158a8dcc72301591f2e36687caa36f165c0e1419780a6065a7fac6871fe946d607880eaa367149c294863ca363191c2c385aca35f11bc2314a919bfa08e454851ad8c8646428d5c5fb0ac546a629385290bd646a283ac4ad20e946a62cb8640a34b165c70c4aaba34a2aac0ec8a86a34f0a6414e8cc8a34b07540ef8a8c9b4f32f40ec8d749a5346946d382391a51469611a82431a75468e2658088980b00c41bc8c05015d46860158dc0a33f019402f8418a1d3161c2b490e9233b00bc6e0519b9c0a0e5401f81fea333165c1b6819d16161b4c00580a3014a45c427f51978ebe1c7260ed197183a0a8c6555197851a0a2c5fe51958c4e1bf28c9c39d0852102289bc4a70e061c142cb82c1038d28ce01c8103226d28b65198a2d085228e2514c43b145128ae212842b145528a62178441145128ce2118435146546462ef8610a31f2fe4629829d18e9463661f8cd7053a35ca8c5c05722c9462626285170ce63b0a8c3c62f074a105a070c0e11bd146161e58575007e0e5a1fac4af07e9460e2b885790d7d460625a84290a6145fe25a85369feb12d41ce84290c4e14dc7fa878e8e17017c385517d885e18848bc86f908fe1214298917ba05a101a8bcc7d30faa1dc4760840708fa14c28bbc5c50d8945d601f857507960e528b6c5e50afa088430a5163843e010c0645145904a1684408506d844245327bfc2d905b623c2787c4d30a0a268c68fc6871e1d213683685190a2e45b468f80110ab600742a7832906a23c0442680c9028a458c10381af16c52136836851722da347c289850106523c243428f7f1e4218141b082cf075e213442c506da2da347c2ad83291efe451483651738f521e528b8c5170a3238828b7c3ab0ba145b60ce8329033e0c428b5c98f0b4624e27a2c9430b4224e2579c1d903a607845794d1f9e8a347a8b4d1671996085c5d25167842a08645b84d1f86520d841d78f7f1e420bca653cca71a3e082c6634ca7841a08546534ba1a2ce331c10b8ba0a2cf086410a8b6c9e8b145c7a25165807602228a4c00b2291217e25b843b2169216e00e801101912136426885b1e96217a7d3c4ad1f4d458e1949161875e0d828a2d1451e11457e2c081ac973f331410b8b9ea2a30ebc1794f4586523c2424986cf0e0e3dfc83691511e892dd664a90bb16e945766738cef052a302a8a2c4930a2e45448a2515b8416083c65590bb1711454628b86770af63b0a8a2d151003a45128acc2931889455e1428c52a2ab34ac105820f199a42ec5d350b3a1661ab28a8c5171e1a19dc8a84f4b896e168c7a58532a29300640965145892645248a78f0d002e45128a9d15322aa32cc1508bfaa2ab0a7c14e8c20a2a7351460e82a91955454624991171d8615ec8a7c01f00423c328a6c57d0359452e020812ca293003c0088f0ca07b165c81e514796fe37028a2c12500460db42395143896e14ca8a0c40b227f1344298513d824239aa89dc5cd1d2d44e6282853081c7038c0708022a26f025c0625135833606640fd5133808e11e2898c047009611ca897c5570ab618ea896c551001e1584092867b1d9544ae2c585d11f2b152c31d470b838e1a642cb870a9df312dc2208f951df144a62618e96a24f141c2985125833e06741885123897e051a890c4db080d447e32c911d8af219ea88bcec3222e3b2a88dc159031544667658ec30232445e0248124a22b13a427583169e1f1aa478786f8a22739940e343d79ba204e40bf83d709f60e9c20c4139894a04e420c911187c6008a887c41d08361294886c4fb02fd39ae2618e6aa217178c1f2510989860f5262dc23d18b5441e020804508e544162d08db8a20715c40fd51019e1a1c2287fc07d00f2008a85dc043217543f604b80e8a1f718c432850f9897214ca73ec6db1cf943de0418110a1d316b486cc74b0e811c4e0c08712a1af18143da50c382b205ea3c1c3a701ba1062389c33d06c90ebe87990e921ae0ebc87b90d90cce140c09184610b621ecc3c187131ff53e760418f9c98cf319c8618291051a3132633cbf118ce0a8c62450f785ca25a2794c5330f261e1c76f8f28a1eb055409a8178a1e70bac172896ea1e319a43ce50efa0b20de27d2c1551f49))) (q (q (ReplayFast.packedGroup 6 0x13fa982d2f925dd37e66fc8356a607135429953018af2412a97fc5070a654bf626d917b873a10a48bd50b5896e42d297dc66706661c9a939d2730d4d4be619992489e23048c78852f782664302924c3210cca0b541ab87510f0e3fe492484d51ce53fe62408ff8a5c74b8c73952f581aa464a979caf125e3075c62952e38ea2120497152ef9e3a25c21ddc43707753eae2118faaa5db18c43bf52e985b24b9a964d2c925d14bae1ba92e8877714241ba85a107754ba6258850908b9290e34e8f7a8eff1a6c1a48708877712ec1dd45db8cca199c52143bb88ba1dfc2d885db0f660eea973c5a30d4d17be2f783e4a5cb37bc27f52e38f0e3fe2970c663250d39462608e50a5bf12147c547bf898e1efa1f9c6e309b60fca395c3b109150fc63b48e9307e106d622784bf0e561aa41cd81b4a5bb1a1c78152cd8da64b3284dc68724793d861cf84c7213648fa395c4bf0d521ecc3dc85b10e5611747b0814aa5b71c7c38b5247a48e1eca96cc4df02c51d9e31887670a753dd60918f74a5af082c66552d58ae21742969c6630dcd4b4619c8fb8a47303b47589238a487109406a9242a59f0e9c03352cd8dea19bc6e552cb81060f52964c7710efd41462a49050a58f358c1518cbc983b307465b8d4105223092962c54f0abe19ea20fc1c7074a165c20f529b8a924a6a961c54f0aae1742960c1f71c5a07fa902c55706de156c1b89204a03b12c480e52bf812e23d602a80e4912f23d40378896a57b3ac437f502f809640ba95dc57b07214ae602381b0a56f011c82052b5812e0392959c69d0d2e372a7f2c1331fc91a7e32d869ea56306fc0e080631cc94abe2608e511f6240c2956c13d09514aae1d18e38a18f1534863407980f206dc0fb52a9833206741184e0f833e09ec70752a7851a351a952c493092a0b22951d2a10af613fc36f8610a4e749cc3dc52a18af6178c308529f8afa06c294ec5e50c214a6e2a98610a533124c24a82c6a52f152c2ac867aa52b03442045293a4fe4472948c05501094a1e36692869f3f0d0c7cf528f83f249540ff528d991e191c646528b8d361c22944cd790c8e35da943d20f1f714a1624784fea507196492b52818af215ec23c527f8a9a1564308527d87b2108c31391790dfd49ee2119138a08315f40d940d981b2410237dc68706721bea93cc203062d49de19c90b6a4eb16040d850b78d0e42da939c72b1e8149c62bc86789daf18c476b526f9a4a08546544f3f8e663b7c79f526d86ba31fa935c527073e38e285cc2db217143ee6bd835f192120e62d3850906ea20e27eec4fb08313b5e76b90fb09f20f842e08fdca4d30cfc6ee52678546335a932c0d317d539de3328e76a047408c0ff4e778d0e39da931c67d185549861058c52a4bf17d42b14c31892630c2811d023010d49761068c62a4b70cfc1b04ffb896e14cc3c987871dbe3fea231c57b08c549661cf91ee9bd710d41ba8deb0a61495e2c0867a9bb315e48c88dd90c21491616d9244a4ab01640e352538346314a1c2c4c307091bee8f486faa4a3141487c524f9e82493677090f8a497137c0b3524986420d5c739874f09be491e74983210cca1b9a922d0b909123d22921c62521b54906004800b01c948fe2638e96a24704cc3438337224648ee0768eb1247548f619b8e7309be3a82891c2e10e9a448c1ab4f498a123d22891c2e1097e1ec439286a9054e448a91dc33724733f6c26f8f5aa46f03b4758816709be3f6a91ac4bf05c21ab2919c2c50dc548c63328667143948be1b78453095145ae915842313113d168b585a71e8948b605c80bd004548ae2108435134d20e62588838a453396c2b88a4ea44f2ed41498b90a39b32fc6bb91cd173148962a585530bad488e5968da503b6333278ac6871e6523166bd8c2d08b635ba357c4b11e290fbe21f843b084a231203bc81b103a008a03ac809100e008a000c075000201da1bbc43706ee0fba353c6a708fe1aba910c6ff1e333c2c86d48399e321aba41bc8371072008a422c845108e008a799c4bb0a120dd43338f329d171a1c19b8e8aa43f1a6c34a8280a43b14341ba90cca17312fc09190b8a43714f424884950832486627d817688bf142422f4a8383362a0a860c6692181404e25990129e7f12fc79f505d897e41727ebc4e71fad3e4e25a8f928f5719a43d5520185d64802516ca29145928ae2178a2a9f4f140c7d351a78542469a040c4c3010144de031913681c30f8c07051638136458a7a3c4b31e8d3b5e2948ed6834b06540d25031898240c2888c41d08360e9c88852178d321a547698e8f0e0d38e62288e38880f10a41ce8406a42b13fc7ebc0a11fad484e0ac852b0daa146427f519387b2464a908c6670cca22127bac6691ee9483e3e78e930dc54836260850f1d8548261b8855b06de155c904520b86da0dbc2ab854f098e0f3c1e880830ba50fd63ee881d102a204405583f4a41318e420b5207a2a630ac1428c06a40b18e420f4af38c4a189c446485f8a0a217a3c4caf30f12326c0eb8b02a4071bec0b2c48902c948062e581fca3ff0cb41b451fd8022007430180c8a3f70c3427f4877824630aa437c877084610d4437487790ee10a443651f986e20dbc47d509186da0dbc84851f7898a11ca8fac123103947ce09d82caa3e304fc2544887910221d41ba8886a2470b8489151ef81b2) (ReplayFast.packedGroup 6 0x1e3c9d3c0ed1d621bf437f84df02c942fe2c086808a3b0cdc3a687530a3a3ac476090bf09054e9694f8230a7473ac4076833909063aea4f2c78f0a6922d645a806d13c94e862dc86c6a73f15e4340539d8daa0c5a9cdc6e305361ba2707c27d1c1d4e6636686e8968703ec5a1539386724e4a9cbc45708aa0a02933d2671b1d1c36347870d0d7e172c176539581da4de606a9378a7271b348ca8fc90faa12049c8cec125fd3f268ca87d501aa3f229c7c6cd0df94e163928edf01da1e4c9c2538da05a10229c5c3a508314e2619c862323d21bf43ea93879d821cdc9c2d0f909aa3d6a9c1c4b9249d4e0619c9194a6ff005c00e836f01ca10627d4c76d01da03440b48167090e3ea29bec13302d14dee25c92fea5bf108c96f530385b624023bdc77b0a6d151625b85448b8347a409984b70d0e48e498143df8b820f7a9bcc33302d14dde09987c287bf16d42b140a787be029a840c45321013ca679487d4a6eb0c84372537385aa0d5a9b8c5a10c994dbe2838e6e8ee71dcc3744f0385aa3c0a794cec10a6d1f0e16d8687096e141c3328f290f854db62e683cea6d7033498ec3db08354b96228852707b6461c9724f2b8a4e3caa1c5c38b08e5397e7358ec90242397a7c7c4b70b424d442208793263a3e3a9b4c3f9082d232e1b988caa6cf1d643d0502781a2409a7a5c2e31e95409e8138487081918d61ed86351de544fe39a80ed0ee21e3c89f8408a6cb149c8c38ef2a6c71c0c382861d066245040b384d509ba14c4816840aa05710c428285310f1e03b43b6902aa5cb17fc9724ef38ac637bc779536189aa14c2815c3d901a240aa8a0c73501da1dc43c79140a6bf0f6c47d535d8b9a2caa9adc6f50bfa19fa9acc3a508394d5e26d84068d57048c3554f4982660b6c7a45355874a12a293ec50524f94ba673a92e8a6634cc43c7534fa05a14c295ececf1d1d49ce2cf864ca47718844bc50d78bee081a395c00f003e049237dc099019106d686b90cb0e5648ec4bf90d711b220344059273036a25f495e89850d0e1bec4bd933b12ea0b6c77c533b81063b241bf866f07a616f46e6523b836a180c86b46fb8df6372286bc72b257a26144bb88d921ae48ea95ec72b1439485e90b87049ff7140c09186671ff549ce39586a105ea31d4479c2db05b223ca91dc97d24a21bee3c78eb10df5435e70381b4a163314c0e58c5c9f7f0464023812c9cf7414c63a4e699cf64b52033c1b700cd1cae16a933b269e435c0da8e6911ca23ac34383371df61ec439592bc9cd312ec73489c70b423efc4e0861b13724c5433392729f7f168425d844126a23efc3c989b92162145c0908f8e9cd304cc25d85230d0e0cdc91d84d70f621c9426c84df1cd21ab299dc6a105aa4cea9a9c6670e4d23f612f825111f94d462208536a69f0b549a7532389221062829c35518fd15163d893230f71065e2a281969cd339a47ed83b120a54d3e9a781b51c0e4d444e0912311c54d461999351261e4d241ab831f0c0a2352926c47b1e821354926535184a218144af534f8d424cea7d8c4731f623b2a9a6c39d22fe1e3c3b690289baf011c0d5472b8c46239226bc2e1026612ec291868724760cdc6eb87b10e4a3d6c26b86ad1cd21cac399534b8492318a9a4c4b70e9a1d4c991ceb11d824c8a9a3c19f03360b3286bc1b51c0e435a99dcf1d05e231d287bc6611ca1435e87b88e321ee435c99d5237a246270286bc2e1036a1a8486b825f137544f63379032a1ef4cec89e93450666094412b88d3096e020c87b80cd246e1e3c29988d50a0a4c2446e53459e3a235a9a1c23d18b948de91b88eaa27b44f499d5315824626e289ec1b505c21a8486b931521f249446e484d5227a4d0612f89b2a27b0b8425b833304be11ec89e899ca62b0b8425b87931dbe3d0498a825f024626ca98ac4b705c204cc3c98edf029601a47a081210f0e145c2618ecb0cc21a9c2cf8e970f1e03b4199825f262a05a299fc57b1c41435e63a82f50c06435a99ecf1d12c54cee46d91232673258c78e8994a66f149c1ed85ff230e37bc27f87831c5d287e19c8166877b0e7421083bc943b3c744b04a158af615e476141b5836a4c1446c41b5a60a06d499b8a1f219628523bac7750e72058a50ac1b5260a4cdc50f8a150c36491450e53318eda490a965c5cd259506d60da930512c106d699b933921964c1499882db036948763bc845c836b4c1499b93390d0e186c4bb84bf0266148c286897b0cc648740da8974a6734c144be5337a60a260c9828961097e4bfc3c78eb1260a1bec99853358846035486d533392c21a1c998cf1d13094cbe2a98612a6574cac3dc532d8fa21e1c352532b9d824c32994c38b08014c9e19286e49eeb142c7ba532586fe1002773c5071dcd493e283924ea12712c484950118cc60eea465c50d2021230e4db899306ea268245dc8cb11760dd44615323a17e3f6a81fd03f08014c861a78c82a63f095c4a352e3a5c60d5a98ec12121614c6e4d98271127d4c6678e8964836b131c0da531780be0392964c3752592410a98ac0d513510e1e1c38a05220e44c4026531384ae250a3b3c7670c62139c274841709461c0a988c2070635410e2109042a61f12dc19b8687026648ec8f493038f1e4c0c6eb530d896e4bfa982d30525f24c2e474912313994c2606081129c3707bc70d53079c5e)) (q (ReplayFast.packedGroup 6 0xe74216840c9f7b189c7de54238c4e1cbe3979074a58f136ca11519388464b1c8c94f6d8962198c3438f6ca8cb114423a91890092388c82a5463831a06d2a30c68f2005517e0c3861aa8bb06041b4545b82b213faa2cc4c10c7d515e01c808728ab004c06254538a221002a28c4c9030a150a8f2c35723ca1d3296fc6cd25bd513e28b84fea89b189c647544b81a6102aa24c0cf143d511e19a927c8bd317a41f2544589024bfaa21c5750d7d46fe2828423237d510627d84eb070602fc200543f87b6379c1cf840102060f42a1ec4cb07a950ee2c092b8a7b3067c0cd82c2a167159c9ec4d2d82b21b6c1a5831696772cec6dc83b71b5d2c3e34386fe8b4f34b41db8b0e85bf0b7c2d38687216550e62148db4a86f15c430854359b2e34941258cf49e27142c3318f129eaf3d5c299501d8cce0b6c80e534f8a2e3bc2997c19f033a0c6a908d211269d48c605080e8944b152499748c99192199c4544a1ba46228943348a1aa69f220c334888e8d5f1a1c35752c78a0a4d3a612cd990d4636523cccc250f324b1a6a0c2a5195532de1478a7a995b32dc144829f195932de65b82931a81213619f884ca563008c717927885df0bbc95850ed830a43b2a19c76d1d623e2c24286f88d4b1a1c352543185ce1a4c163542f9d8243e2a16c3391dfd50ae19c85c0a85310ec29a54278d021b1274ec6cd1d3946fe31383d9237d3bfe25b8efea84b0cd428393cd897214cc3cd87552799508e242840ea84303540c78bc2a83f0cdc9244fcf9f9e158a940c06503853fc634790089a9b1a3c9ee472f88161e3a28ec74d0a3a1cbc758847f1fe132ce31193a68ef70b4c25c877b06ad31ce2ff856298b7143c50292ae984315c43604c1f8d1e1c225ded28108f23b2c1fe84c3203522e61198239046e315463991a5177922d62c88e18912f225c45a807100d622e244bc897121d174e2ec8573023619642e990bd098619fa5fdc2090c290bbe15d82ee97772eec62d8bc09777091411f8bba851b08848e3428b851a353460f82a505163082146cbfb051a332414a8cac851b0a341538cb297f72fec5ff828f180d307e6a68c1f052630ca6a6c2a905460a446a6541d978603d45b0541b8026002c0424c2f8396303201ac035006600dc617403597fe00d466143cd879a022a546c02d151a01caa0cc4fd02fd3fbe3188f0d1fdd3c1e25e8f06a1fb0d144264e8380aa43f20aac15502ed117e741845ea82f048c7418f46a82b505414e82911a8d505661682851845504e5fc829118d55046a08941318120a3465a541385460a2c6115411999630d41488d4ea81f2c8c1db8d868d6315cc358867aa81b005400c80e8a813002ca04540b8a0614144cc5409813e4e92546ca8d0349501e343885ea16712dc85953e7864e0da2628d3e718a1465e1a58159200637742538fe102fd39d62b383b70002465c1bc46a5896e16842978e750d49501667b81d303a2072c6d28b2d199a500e01e94018aee06c27e1c6f31f8534e611c8d38a7ff19243238db2a7fb014401380f300e54f6e2b7875927b54fee21893c6a0d348548344d45830640821c3c4c3070d29ee53d8cb31a9a0a5c6a24a7b94f633241428d6294f70a0c1458cbc94f329e453d84fea7f312dc29b440b8eda3ac420553f785a6430287bc12121ed4fd63189036a5bf3ac43b6862725be1be29f9c5e50bc20c5a9f8c41708360e9c07253ef9616004c0e153ed8d0247dc33d53eb83b246729f4ccb903a63252628cc4b03be314247fc2d705b223fa5fecbfd052a32f29f3c1d903aa31c23b5ce650ed54f961a882d512114f8e282843d0a694f866228d7b053a33729efc11702494ede22884550d013fce1a881b48817103420584851fe5486e13d82af0046069c0fd502781be486c0c184e709d6106425281768eeb15c42eb47018862409c3c793b70ee9059e0b48167090e122426e84df081e3c2c38053b588624ed48a0878f26c14f7636d8702a7ab0ad49ea53db82460dea9ecc3b706f14f5e1109040a7ab078c0df53d385d60da2612cc2518560a945fe53d18a2e19cc77853cf86420cdc9e6c2d306ad4f2e2f28e4a919710ec46553c98a0e4a1a241c3371d6203b4241536182d2059c2409360a04f1db40769026a2831cd48a0877108fa10323bac5350a6e13443ba53c78a0e14d2950c43120033ea43c79000871319d42628388a2a34544178521b8306486a7ebc4fb1fad429625690a4a0671a5c81951a987ee4a8222fc4af08bd3fae2908fea9e1f12dc7874149897a0522896c01f225946668d49198827304d409c4eada24a3ab29e2c4850e014f0e3398ec8a77b13149de53c18cb21a029dfc78f24970ce492553bd8ce638a29ddc50709721e4c76f87911d261b8c374939b054e3d029dcc0eb17d54ea619c862327514ec619b8621274d4e8e19b8dc90c4e4ea231ac5290c694a562cb8e62a14f111c84f90a70a6d492e076924b274540060688431276214dc26a84d108fa059c8009294a62f027c98b477589021dd2925c0cf24954ede26a85348eeb03443ba840aa14f120423f90a6a76b10c47d4448382ce05a426f8482a767110c8bf536b8c3a4daa9d8c4310a6a3ea43c753af8b720e841e7513f81aa4d8a7d3c1231f4d1e3681e81fa8a3f10c406884b50f1a0e743c7913f0eda147a9d6ce4906294eae2e586c6a753) (q (ReplayFast.packedGroup 6 0x218a8bec5cf0109454e40c87dd1fe253c442b88650862141c29a92df0f1d450606a8627067245040b3502983263aa23f8c50522f91fbe8148485288d1dce41491530ee60db4a7787ef231222a4a2687df103203549d187e51cfe180c3f894e128454e8e3b9944d0fbe20641b694ef0fde462445494f727461fc2a7bc7731e3a1f8aa77c0170ee60074a2680e70fbe14b440c80d527261fc4a778bc2a89b1dcc1b8845324261fbc3ec84b925fe1e442d88f47289a22a2a77ce7f031d454e4148773002e454c00e94ef00e953d6a608074a2a71dcc2968819003a005c073818b0ffa3afe0688bc2943f035450f47739d7e14b43b994cf1032454c41a85350f1e189c19c93a68ee71dcc3fe544d86da004401081251dcf14548fb4ebf8aae156c36d90350c7600743b9801701de206430190910db640d430e94610662005c2ab8f1d038e39fc294852d08a606340878e47029e1fd477388471d7e20f2773cee710611dce40c855b0aae1dcc7f886411d52513443247738ab6155c3b994f50d1e18ec76654f58ee620642ad85570c6e20d48a9882529e718846da4773830220347f8860706e2114c90988190a5a533c4189153100a20d49e386cd06461dcaa29c36d06e2514aa71c63b29c543b60ac90eca9e3007400b94ef81d23cbaa76c187219553ae7be92c3102245142158db2a9d303545f654e786da0dc4a72c5150801499626191bf8a2e0db40088021024a11ca444c42724c921fe444887f237e224a652cd1d042a3292a71c62517815386218842f0fd9537e1b68f991b5a0dd440e54dd8306432a3fbc84f0fed536e0c1861aa9b340c43dd920ca9af14b40c6536d86da0dbc263936ca07f00441b8801d0a2218fc7be84c1207e181c061484f80da01ac427505b89960bac82d4deb895a37aaa6ac8190ab6155c32186210c6e36d2903c3452969454e214842f102242444124bfda40e454c144829317f9534e3c7927a9a83189c40c4c6594f631946a08cac98cb29ec14d8cac908b0a74632484186da0044010801d002e21048c48844995732ac1058d0aa99f208428394cea9a3219c0c387e8a99f140ca6640758022008400e801700e953361b680110042007400b8077231220c2a65c5132101531634994c4a1031b5484054c989660c847ba54c7866a3f6a917c4c50d2648baa58cf1d201252c2840c52b02b24202903d153240e0a1c1488cbca98b1494264922ea80707cca0154c18d265302a61c36d002200840929030a98314ac09d922ea97f13d427784a8a97b138c27290bca9770b6c7ff43bf82660efaa51c329064e185a92fc60124bd52862c093c096fb07bc93a4ad181ea2b423b0d2750d7d10265b3820b16f90ef61ce837507b20ef43b084089e6f3cdc1b69188a8cb4bfc23f8fb69e6f131479b508f83ee423c0ff54498a323caa9d5c3290e251cbe21786210e5d4c1606f8952a5933aa44a5528b8fa61dc482151318daa5192890c6d50ce61bd2050c94b014243de78e895e9cd31b3c73450cf873a10ac31091211fcd117e036845e8143028446a50798a263e0a4f7cdd5289102864ae80a113de41e419a8f9912aa4d4c48d507992ba3cf44ad4abb85c62c824f7c95d129a27bc0a294a1277a0ce44ad868724721ec439282db097e3d0487b86a893df186c4f790ce814302842f3c9f51299028619a86f70a26149436a83471e5e056455d84ff014241e46958257046608e44998cf71b5206e420985e70c81420e26490178d26172c17486c69d571a5c13e82c693e351bc75549e989924eaa4ead021202e25347d689f11c0e4c144ea8ea913d104b6020812ca02f253c1a894a29ddb3bb42a144d983063eb2245c4d90915117e169845e9d6b0b4c0918f408aff13243ab85c91d6a143c36084a30afd3bbe25e8eee9a4f0d349454be181a210b41ce8133202e3c1a5e8cbd1046e09046934bd197c208d45e84e1f8cc64b2268ad1310f090efe25e806d077d2f6e6768bdb049234522bfc3cf287a15fc841476b9c3e1daa957c0210022049495750e388ae438a6e9cdd3063547060f691c099cf32541488ce6a9731a442d986c6a96f1a44346906ba0d6194257bcaff03962bdaa5ac18106cd401e01d9006a96711644f750b3805a42caa58c017004204fc91754af898a1b1aa56c1d919d952ae35e8788a9533d942ea54a7856a2a5aa52c03b0255117e091845ea94740843ab850f02894b9628a92e49e6f462433985170af63cda0bec17d02f6129c27e90d09e7f3cfc75d54a1830a246a4fac1851d5127be091895493d727ac21489f493d727bc21189eaa93f0ebc1ae861aa93b15c43278612a93701441db807321ca16ba9b3c2fb05fa391a2d4c567076619141bc93670b514fc69f880ea8aeb15d480d54999d9204a2a4bc2091f2d525628a9132825b04b400c8e60a92708240d5c03d0355524600980c2a91f1ae417a548d88b63212a45c03f20a952263468280a90f1bc494b8618a90b22bc055899ea90732343518c74a90319944584b59a9022d641058b56a903085c1078c46a8ff51d4a3ecb61041e318aa3dd3670b5d51e62ac8618a8ef37143c2868127da119489854758412031aa39c89501562372595cb2b08ed51c60c18ea8a8df0cdc9d3546d898e422c823546b89961a4c174905aa8d315bc1bd9059a0b20692899c04b2265519e7dd84a8881b) (ReplayFast.packedGroup 6 0x62478d4853903220dc4298f4d0c062054408842129bd214e00e807502be005c077835102c22064a31835102be508241bc82510a6213403a815f106e05842ad81b5002e007407388190aae1f7406894e290a720dc2ad85570c6e01d40af8819003a005c0778af310c920de42188251032058403a8853106e21ec2ad85570c6e21d4310883490eb21fc445815f0d4221e435092c3220a21d243fc687066e43743ea873701aa059a43dc853101921e69058188906f20dc4218834906f01d441b881890a701d440c885310f220de41b882490f3213441a48538ab6155c4268637104a20d403a815f1032007400b862110a6061c0738bed01a21f72429c8190c420db46d783291b2e01d40af801d002e53a40738105176636d41f5821910f2183c4294837885e450203ac075106e208241ec0d317bd01d63fe801d002e01d4754883d1e5d213e6de884f1b5d21ae2539008907b060c074476f8ede1f4486748378ffa20dc4358181107921ce962886f824a11e2435c33d003a005c86180e91d520584350886b22a20cf4a5a486b9d721254436885090c7116c5aa485186da00440108125258a11da41ed4f1101120de3fe880d108620d4428886d02c2206443584c3106e1e3c9868830906f0db41b78eb125be20dc754883d1e5d20de41b886290d72144436816110d62164439486d8a2e4202435c8191fea058242cc3351dfd214642181610d422064008855b0abe008400e85570a9e005c4288679106a20c442c807690cf189c19a86fe90b3198c32086271b792146406837108a6484c4218835102a058434394471031213e22d8c429093064c86148439e3a202241ec10707a120de3138fe88ff30cd478947f78a223e0c81f47d9898e0db4008836f002e40849b683d1030e02120b0c1610ffa20a441b84c90a4a1fe43ec87f710d61a3ca5847f78fb220a473f88348fb31fe441b8161105220642ad801d0aae005c37b883d0a22210c424885901ce1fdc3ec86370c4e03545f447f78a1e144c2af854f0d0239e23ecc829107a210c42888590022005c41b8087003a1444062816101ce20643fc88490aae071c9008b350fc21fdc3ec80d116851fde42780710fcd1f863fb87e090cb03545e04859906e20a44218857830e3eb2428c8371086214442ac1872041214641b882909920db4008836f002e2142424c4c906da00441b780171f5a061c4248851879e45f41e84849908e5344216886c908f109c21087e690871fe4406483d90523cec41b47f9908620a441b880910321fe4321883d10691fe61b68011002e3c743fc888d1ef24244841888110ea2144044842100e23e644438b2e908720a441b88431e7a20c2421c8371052202440c86cd066e53140988fc8907b20a42ad85570d1e1fbe31d93dc82c305843f78843107a0d448148858908720a4420c4c929e920f63f78829106e20f426494c110a920f600e801701d243b23f7c82909b220f40b087ee907b060c41bc16110411fbe75488588ee714440c18df682c320a440c836d002200843b981610fde20dc211883d108242447f888432982131409287f9110e47d461c48439fe22192420c8371fe2206444684230c4a4d3443a84cb2982219241ec8290ee605843f788371032108c28286271076511c93e8331107a033441fc40b13c920f679790c30302215241dc4230a0a11fc2428531205a3e2a41bc837103210bc437909110f520de41b8ff1110120de40c883b10f64244436883d106e219a41ed17f0f1e1db47588627066a4d5c8ca483b903220dc43386210dee0cd441d853510ae1e3c79780cd081520ee296850109a6141c840887e906f060475488568fdf1dcc414883d0fde20dc40c887b085e450489788810efe215a41bc8290ee620f441b883b225e1dfc4b6483b9032108c3f788372282223241bc819084614143f793310a691fc621191408fdf00840088017003a20dc2ad85571086206441f8847107618ec211877f10921fc4310884120ea1e3c3b687ee908f156c2ab88431032108c73f863729e6212241ec77310522064848886f108e20f44498d4d0c4e2122449c81910521dcc848886f108e35348488be5096a224c93d878f0eda4bd2449d141110120f641e8d41096a4d348a088929a8342446a68be5a28221d241ed0911079211e848886f10321874423883d907e4d3441e4847a122211c43684b510de20642ad855711261bdc320489391021a3c36d913e908f424443788190c3a42449a688108a3f12d4821876d29a505863b9882910321f746a093a317ca034c0b0861d103210c428f868f20060cc49da883f108e436c81693fa8a3f187440c84310e0220fc42388490d9a45e20b0c43102c2211c6a6914111250586a1181611a9a21220b0c50708623534440944b200221940978875096a147c0b0902aa89710c443583332001508e21891410d9a10c441f862722f314141ec917928661be43c7847f0a612f969d18017003a039c3ee881906da10c484887fd01a22f945df836d231214b40c78e7f2282221a9d1c8190fba508c9d180d1108609d441d53a3802e0074073881927461f72a11c017003a039c40c87dd086239fc9d180d11086535442453a388622faa96fc52d22a740a403a4d4190523fc441a882922a61dcc1b6918928161f7440c84310a6a1e3c6a0944aa2a720a43b9915329e2))))) (q (q (q (ReplayFast.packedGroup 6 0x306601e91c70f0a1b02608c51708f1303e6078c111a2e0a546854c0f981e30641438d10981f0a841448c0ea963345476154af8416085c5c34e538bbe193c7295415846a333293ed41524fa3022a56d0bd0bad030e00c800d0185529e5b8820f1951529601d8124a7c34f84a4ed49d053e0a84604549d985a0aa465f54698b0241caa26cd190416083c65f90bb1731512e0f38eea9687040407b8b42a18b1d8c9ef90c4a8870cfc1b2541b855e0c424e8c06d13a138ae02a941b01d131be0ac831698d31554715465d8622197418b49e793ce312c1518bf293cf0a5c14c8bee93a7274c19c89e6989f313c637828518d1508e78e8e7f05e5508628a84c51d8532e60ee81d719713ef60698fbca42f1b6c90b464d88761932a0fc687096e42d4a04c4d31a3d4fee0c1853e9ebb142c36682e10d0e198c7ae9092a7d73ac47609464a7d32e4465a82131a254f6e142828919b94ed6103907702ba13fa834c49920d14e8e90a817ea6ff132c3478f6ea6db407ca5b86c68dd70bac37586c09ca348347c48e509ed30d2c7b44bbf813e03a256ccad9166a03dc5df4ad981f2040456c53578ad2076c6e0535191c610ec472534d91ca189446f4a4f8a92293a335c66b0cbd4cc69db86bea64b13141cb51db833a0c248ed52f58a2a3caa975c4c509514b7e5788c8518a60ed444352c58bbe50da961c4cb07a137162be822b1b894afe5198b22a55f445c09451018472318a36cc6d70db23a3c880529197be4a1611e8cf4a00b0024802527d997e0a1c65a476380161d8a927c24718b943ee87d8d989eeb12cc7ba524d824625ea7e8c2db0246199c6154aff95fe3b240608fd09f9b3f340bf5243831a31fa904c3211b0148161438c34a3f7048c47151f98e5650428ecd03d19e9440e2be9102a3ab15f42bc879882cb05947db51cb8de23f428d3c1e3294d45f60fc8845126545e62288497091a4cfc95d803f07a945ae15f8fa2a2b305cc0c64a8f84722a3a8a0c107252144fe0f89400a27b125c24683d4a25f07a48ec5109807e4cfa882c569039a16242d650ef89ca123429d50dd8bbe18ea867c05101ee01ca833c6f120cd4336228845729494206228845722951126246928486270de41898448a03312cc80c4e9986423a62833c579276d152e2a4854b0c71410e00b801d01c940ce69f824b1a1140ae3318db6995b1a6434a925e98cb139c20b4c078a4e125c20884fe97ff027c07247998f32301c8d38bff053e30ca53dcc65195a29ea65bc875031d319665b8c64980f1e648d382970536301a800c3ab20a93fd6288851323213f7e349868f069d3f5e18791fa9f93009c07e80729c7b1a5c71e4f8b8766221a204c409042e083c64f4f6982b2419a7a0c391209e510a79aceb31fd13c4e33192ea90d33c4c43482610fc93c4e12f825d0fd90dee1db837a8a3b0cdc28e4e75805a39d2785c03327b53afe04b94089783142c5e04887806e221a74ec15f29ad05f61a2817c9d0300dca344c5b8982316a73cc21727d537ae2828dea86fb15bc1be43c184420f026fbc5df2939350608192be879b07d41e64c9b83d6472a358c6550d612d261b88b4896071b745814c99a40a01d264ad20900e92fb62798fd696fb00f45be45ef845a4752052c0a50bdd0e2628a838897d347e403a4be584ba094c4a646359c32154c72546338c6618d25e0c4b121992ece25f8f3496a712e49264b4b8a5a45aa5a4d37f00e92d1625a9350965712e47a04b038d2e44f2479c2d511e52bfe28a932495e7011c092437d806e0df2206c6f91e1610324f2c1ed2389231e2a485550d2216ec449d4af0d01223636e90329117457c59548878ade43bc0d24881808a0e641fe910920a921fe148829519b90e2e28a838a90f721ec0e581d319a521ee67e81d91931214e429887b03be0774581487b90a62bfc0f08cec90a7073c0e881d31639211642281cb039e4fa2422c84503aa52b2422cc9503be326a41bc5e51cad20668ac8c088fef108c46347f196962d4c1448b488fb30a44422477d98ba08fc64743f58a9a3da2171cefd094e3b320b0c33d01be430a073c3351d39027619c8fc880eb0fd40b0836d1062027441080750cc2198c906881c80eb039c40c816100ea1fdc04e882101aa20544088421073a1fd40998fdf0efa4bac957881c81cf1fc404e88210fee0fd42ad854f0fb2184204ec7f502c212dc40c87f7102a0fd4418927b0f261e1c211850d00ea0db4008802106de007400b813301ce20dc40888531f3a2004171809d00d20f441e984c310f5214e40a84b724f61e3c3b69243104920de211883681cf14b403a815f1032007400b80e68fef01d40af8819003a005c3fb885301cf039c3ee818b1d7d214e1fa88310fee20840b08075261a1e4c76f87870fea04cc25b881906da0044010801d002e214c2178429104a20447ce880105c6493c0a5812100d239ac1e9887b80ee167c33186a690a701d40af8819003a005c07780d517d520de418930d0f1e1db407687f502663a023fbc7f102c21fdc41286a129d620623f8c80d07ea01d40b088311086507c41a43f580ea206441b885307ea21ec406884d10421fc441a487b8c06205243ccb4d042a2d121fac8530a260fd4423cf8310190fd637088370c0a02847a686030a26214c40c880d102a3bc442394c30cc20fd243ac51310cb) (ReplayFast.packedGroup 6 0xbb45e2862b0c06395c73093e0978b037c5b98bc488130cac06f8f2f02c232945b9810d21fe470c0d58409178b443c20e82f709460e94377440985da18bc3158d47178a102449991fd22f9351e338864f0d8123de47982d305a223da695c6310696443a664c2ed24f9329606f8f2f100d324e25c8f56988f037c7da4bcf81be008c09c92190f0505860c08160978b23cc4844b838daa092477849ed93da085410b8ba293db332410c8b6e842332944f6821125ad27b6a028cc487cb0f946a38cb5053e358208ec605023923fe47f8283240923fe6a7829918450476194811c8d5732441548bf887cb4f6c65f82931af506b62fe860323123b740248f7120a904fe54391c30215047608e813f0086410209fcbcf13da04745c1813f047a2f140828c46827f06b44f686ab027e0f945c188fe979f27b40d686ab027e0f945c1823311ff23fc6494b8393da1aac0d6811d027e0f942fe8ca70c0608541058b830756406c68d83b319492e0e35581ad023a04fc1f2820b042a27b465386430ca22f3c5c14cdf91020f4a5e7c1d90ad203c411e8bcf02062c2401587b497072a5c66f4b398012004c06447b580a6162487343e592660f940ec81d703962ce43da8d0287cb33640f081d315f61ed464e413f8d5606b47d883af0f5e04743018ed128223c04140411d835a27b43558b8316c60474a5a87af1b863b8c376813e82eb43fc0fd413f970627b45b1811d0d5606b4a5a87af1b8634ac8548ee308ce46fc33b87631e92145c22886030be23a347a783e5218a13fc004800d00fa07ec732813f030205d41b24d2b8d5606b45c189ed16c64734a5a8d2b05e547368be8fb111ff2a5c328430ba98a33640f08afa823b4f4c4f68b8316c606b435594b50f5e0c2c08e8fb1239a23fc4994fb183f207fc3dac05919c904761ae9411050204749ce430b970627b45b186ab035a180ca5a8f490f5e145c9e985f10bfa0da41b282f328221ed4140830b0032003401086d51f623a341f28448a96b0d440a28369075e52d29e9c9ed17062d8c0d6835108ea05149e994b59266526e62981d919192e0e5c18581036600f408981ad170616040d9803d229a00243558e0b13da0c441ae8ce503f9296618c84fb14b238ba5c1cf97256e2e0aa25c6d5063147e6016949a970745340d68c11075e2e0c8fc8009208147e63558ce59f4619425c1d14d035a07f403e904096e70dc452c424989d60c620d6c249035a15c44f6944b20e6193c5b943df9706349410c8b86835b09241ef81990ae20d440a287af100a06b42db8f4e87bf471c1b491f9022509264f686ab07be2d8c6728933296a339412489ed0d560d745454d2b9e923cda545ca8b1795339612489ed07be07ac0fa811306ba2f2e5e58cf7046a33925e5c233047634aa124c9ed07be2d8c355835106d2051440287af23fa24cca5b81071556534ca6a8ca91796092464e54d5a9aa08dc14b8d24a9ab0a5c5ef54d39a322f765ee824919e147f68fe94c5155607540e58cf0a3fb32fc0ee81cf15f62aac64e43df93da0d441ef836923fa042493781450f5e52dc49994d1a98a32fc0ee8afaa98b075c0ea8b20a96f16dc0fb819b1e9d50161068ca4a5af082c68e43df93da0f7c937d26f041a4b5a1efc64f0be2180c3558351280a24cc1ef87af028a52d68588aab25e50f7e30186e1014217c432794051a4624cc9de857113da158c2c785912162041420e83dea80b4ef42b883af0b6e1ebc6918562a77b0dbc1b8841700e947e60f891d293db0ca44f64ca38bd619024f6c6051946145c1a889ed028a17f485591f9036645a28fcc5f10c0a42b2651c6d513da18142f886ab040e028c00c800b0bfa1bd43b181b31c920c541ae927c992f105c5b4cfe120ee1062581d109079d294685681ae93f3155432049f38f5e158a4f6c6050be242ac103809f021d27ae167927c8d571aac84347af8a2e1b4433786f48d571aac9de94b51a22061c194835d05ca181430185fd0be21b548928b0314a20c5c18884f109f60acc15882af0f5e041c0828b6312661e2432783df24d6461c2eb43df80ea0f7c4f58d351b6a092c67f47af94b2158c3d78b690c9e165471c8c970f1221ec0848b6313d727ac4fc89f3086a27b264bc93323f2324c665820d0476328a649cc93041a325a66fc2150416337a8fcd155042a09045ef4b69a3f250d4a5b821112662da4a0254b796d234aa8fcccdb195209345e547af94b21ebc20d4a518d56145c688832906ba1b542f8860505ca1144a5a8a51040d29661b7841900e929460ae809b062a4ed41578a5914a1475e3b180190016145c88b8c11098641527a4c19f23f11aae68883510d5618140a246aba11234448eb94b503020ca479081290c061aac7a486610f320b94a5b8fc70cce093c4a24f499396199c4dc46ab9e421aac16790868d573d24a5b86ab1f8f26d4a1588e08d571aac7e388e69e9324c44e589a311d63d244dc54b7925a24c4468908d124d475e6888187296e421c173860323ad52de6888181030e24a28ebc9bd11c6266c7a489b09a47006c8eb4b85970a2e8c1078d22970b08641068b84a96b18148a68d2185ca421a5b9cb731707083c1068ba496e7348410c8b83047e2dca690cd21047e337aa27cc63046e2f0a780c019001a0322688c33b1e01342e228944e8ddf1bc4377865f1e9d)) (q (ReplayFast.packedGroup 6 0x2c2619c8efc90930d2c424476f8daa144c1a58f091d1a2c223b2c42521b5039e75880e6888b11143b78765194132ee0e284a8996751047174ca1897e01b479649f5864e0d8240ed3bf27c5206e83187c08813102440d89f512d1206e40d881d023a22a43028cb2903b26cc783840920f2206e4708927026626dc40e8cbb115232844dc8ebb0e661ce476f87d725a226d440d812f12d1206e4708133103532ee20488e1030e215c65d89b513721a1c75992d0903b26cc40e8f0784c222a2650c4091e4a25a240ec9270812061c4db881d2042262a40ec9b30812061c65d89b91942266421b86231dd21f4c3d493711f5a26d240dc409099222a4470881b103a32844cc898b00da10e478382cf176e022c59a4fc79a8e423a7a5c3a10c81351e004945499930cec1b24cbb867e0d9c1d794228dd31a3c8c191ec88131ba42048329213225a2374c96908121b5419486e9067a056418b89b5136223847548f2f0302027c09488a9197618142f88206997732844cc8505087a21344dc868705b642d4330832913663d2c49f83af22da1e62374c409109a3322204c8e113621ba44b484b919423aa40c08409115232ec6a346e992d223844d884b9194210243c88e93136e2664282833b1e3a26e43668fc705ce0d8418e86e8999326e466489b09a8f1e4c3c389b71a8e26d27e3c92713623c747e389b88e270c9c389506989f213ec18a505989ce13e437a4fb18d821a343404eb38fa21e1c5d94ca19d66432c7598ca11ef226d2650cca11d6614442fb860f0c1214944b486a106521b5437a833b0cfe115413e93b506213286759851119423cec4da4f71867e1b6c3828e8d892618fa650c9691d66061c45483e719423c9447089b91d1a417c4db4f578f823d2675892d09e43162c3634efd93de3e82759c3e7194226c2507cf1d141d3a364d88185124d39863828e19283137b627484f908011b661a686d91c65339e75993c686870d0ca304c738be631ca672d169194b42ac9374ca1933225a4652897b194226d4673825f066a26cc77f8603136d3286652897b11c233944db8ca1064250947f889b89943238467289b7124e32846734ce5994a25ec3019340994b238425c8ca5136a33944db92ff0f261e1c6a3cce71a3b1a1c5d94ce79e3a26e2672c33b0daa0ca467281591e5e0c5c04f860f21ad33966528f21137233267e38926994b32947548181115232ee84c83271967094c4aa4ca59cfe26e484489b711c2249c650c4b925fe1e3c076833927264e9c9be936b1349327e313842f081511c605d847098670c9c8cb4c0b867232ca435c86b1df9301e36d8b08980306147764bb78b964db2584c1590a560d2c80490691bb92b7e9e7874f1d264e6254bc4810e6e3aea478c3350df90df60528fd68447144479541c580c2125c27f8c072461058682c837c8273190c078902701be2dcc0b088f1030204e40e48c0b038a3d2487f810d152e193c85581ff03f6327c10486050c0e48b402781b70f060e9c17884e709f213eca1e88810d4247dc18c8e4916122f141118c4514260a9456f8c0123f22eda111c22318652c2658482231b312c2619089bf1326230c4d084351b59088e111823717920aa45dc42239a36328458482231a39327e06f8b7321fe07ec0ff810d178e351c0e382af28212a5e06f810d178e2dcc98e910f0836444427384f907c202f454b85630c321bd432c9410952f153488191d50af20ad4140828a838b066485d90ff021904e606f88f1030205845b981c517b60bb46058ca50c9e2a5c64f81391975329606f8c0b03020bb45b9910f083a05c46f68139194a327c65dc2ed0f320f5c7248c1c994b037c5b9841d1bda04e42518491083613cc6f082ed0a5615c4a5686c31c92307416883d698170494a52804102192f6e06f8f2e8273066409c929e978f18bc9ac4139a29a00f409c41c582c223c40c080df16e614ac5ed8c0b129a1804652910f0836378420e865102da05c427984f90922128c1d383a5295a1b0c79781c51c92477418c8139044252945e38c1c994b037c797864f19ca24dc64fc84510a6311e01e929e98170584104914d029a49ba5edc0df11e206045ed4bdd808650025edcf2f05d92f3e16982d111a52f1e48083d6978b493446c49df886a45fa478c0df11e2058406f8b73179e311c252841909f213ec8ee416181be05845b98ca5179e23c60888039021d18ae5b990ff02211026a05853284470ed4546416184460584204832f01be3cbc6528b73126a43fc117810c87af277c16988f0849b0bdc93e422397ba0b4406f8b7302c23294204832f1e5e07246728139294a0bb411183d7178a18ac17b8bdb03962f1c65d824d193d2f6e6738c0a87af500c01e81c907ae0bdc93a8bdb03a6457209cc0df021a02f49168139259d2f7606f8f2f039233940b082ed044610241978ca516e633245798229021a00f41eb927505ee24045ee8c0e92030b5c4804cc981be3cbc0e48ce502c23322672ca971bda1072664c1c905da21140e482ed23f92f160e480df221e2a5c315c64f1089088e0b08409065e037c7978ca516e6088c10e82ff021a529487f8cc88813037c1958409040e41dc315841a88130cac0b08ca501be2dcc20481091a8e008c021832b1a8e037c7978bc5211e0bc42e58ce503f5351e3c183db16712f1619580df1e5e) (ReplayFast.packedGroup 6 0x8b46928ccb03ae08dc5468bdf009e014c0828e2f047233d478d8d970b2e44548b58df0872339846c78f99227653844c383b9076a36546c385c3072139862e38e6124d21d5c81080830a1e061c0848d8f174a3fd44ce897704e224ea934ce610b8e49a45d294d3821231fa934cd8f29c2541c4ce4e618b8e541426390211ea6185c730810524d1398673094d3040a08c2730c611286e3982a82cb232a0a2e947cc8d8f0726361c1da898f2a0f192c3248d951b2e15c42c592d50bbe3cf430855058152171c08994e1030e267412f8976a5af265c06a8922a27753844c388dd00e224ea2e3c5c7227622aa518d4b71a49171e2e38a31018e44ec44e83df22d200f49eb4a318b8e44ec4528a310eae143c6c78ff5174a28cc934c22725ad3fd61f591091b0d28c62e38ff5146244ee95f8d8e9feb515c5d245c79646171c0638ba501f6229444e83df22d215f42f286191e9a53822e3c5c7174a3fd43ab84e909d6089c826cd25222a0c648ec8233057e33d27facf991b1e0e4c95f8d87114a20f645183751151171e59180fb114a171c51884c70eae143c6c783eb1b0e17d48178ccb03ae226c82685cd2276128c1d08651107a40243204a31a9c222922e3cb2301f622b47d4825b24d2226c51887570a26143ca6983af03fe171c7fa4a3181f628c445652699b2e49a4a6b55039136234c0368938aa033e64817406f80de264aa70cf9929c2363aa7fc8ad131e01b44724a319462363aa7ec09101e602b2518ca3101fa2292483c2d3120d53ee2598eb4a9c30faca7054f986ae51bc3a654efa9de2382a7bc23f19e948ee91d8984a9eb034c4bc540fa81e36527d4c26104be2282518c43f086e228a312c6230c4928ae5158a31086e28da74fc1b511cd27462138fa91d3d23be11c8d2491db2744477806f11d9274603589d0a57f03fc07c8101257d53ce4a28f6d128d53c64d08f6d133d53be47388eb1eda23a241ed4ef10792f8644d88d3127a2f8449c54ef81d62f7c06780d5114d20f6492889901d620f2a75c92312420dd449354e9925624b42d089208c4b271c31289aea3b308cc11b823923b1538e4c0866312f5538695d8d86a9b314349cc52bf97be4afc5d254d78c4622caa6ac62311d5534e8b6857d1a4a4644a5bc2391b2d52d62a685590c2550ce2129432989b085c62654ad88da384a90cca152431521e3668f74a8f3074464e4cbb899204eca388cbaa8ef3e6409454558a9a51e27ecc3391fb2287a8a5c1192295511e0948c44a883446488b8137286149b66b2926d1b0149e671780231bde49e2a12c18723fd1d9617d8301058d18863108764a1d708dc5ef4eb99d7243ac24a811b222d4f4e6f793d2a8470604754515d8012069c8ae5419864e4212a06c115222d501634b827d1ebd4886313842701a64882967cf99081143fe09e926a93bb0ccc19a89dc80cf43fc03392cea74714ac9d150d78352435a8eccd9723b22f7a9edd11f24f93f6e2bd8476920b01d406f8b729207240c1ba890493df27bc7ed53d58962198c230486b830621aa9b5d36b0e694f4e8518316a77f143c3ab539da8e225b29b8c5a11aed316e8038c5aa2234ef488848f786a223da1bdc56706f5222e6eb888aa1131b6c844535780564d5a335c68d0cd520de11288368aff3de42bf536d80be4f5273cc5691cf125ee204897a97db13b45f6521b8c5a18a431880750ac540de81b86290c5a4fd403a8670a26b44d490d45d38d72174a712d0811c4942862c09476a03b15e4a434ad1824640721dfc42d077d03de85080f715a14dae3b88fd4a6c703d456d47ef8d2a1fba9accf9729b14a2e313928b10cd4d56293869d26a920fe2188627107d4d063138534995b18c465693dc9fab0f647ea52d797be3a3e11b8d24835b19cc0d646758d1e19d43368e8f1a994b3e916810c8be34624339836d035b17c40d6847496570b4c5954675898a19d42df86bea45f01d4293922ea35746ac24152c782660b4c7394fd588423f52940c6311a99345628a90db1a29498ea068dd0965b0cd45964cbb82b214ac65d524d8cc21afa86fc631206932ee3498cba9f9f11441c485151bde3f3a29ac4230a6a437a816c693098a114481682c69e731a4c1748e6c89133a841ab848908fe3ce2918c6272516465241dc6271076511a8f2c2d3066a4792898c451142a38521c2c4750ce6145c228852b02b21b5489886f50656384c0d68384a05b0b3417482ee8a6b40b429a51318a56056489852199c26184a1dec4af08420ef2902c3351d6d47e617c82ff058d47ce16493b7221d4756348868d24bd43962d790e500014736174901ea2fb0cd4313917d10cd32ee65d8f2ea3570914a37517da58e1bf28aec07d211d3b1e28c8ec6a21f12a47329280a2071b34a6450e7833606640fb44619d461182621cc3f0c92310a522c6691489436e30691aaa1af15242e1928e848f091c5bd50c588b21b8433492629cc315ec1e94d279a4e04ec1a6869b218a165c73050c58d360d348f94c7d97ea31dc22d8c7ca133064c4354ecda1323b3285ac34b1bb942a680490998696129c7e250898696418e0ac831a8b53161c2d44f2d81aa10a49b14e959d2a4bfa77ec5551df93c66769903482ef13ac0bb4f0783123eb277ec5590c753aee06f931c9d671b8430280a09d1b18c406f910e9943189c2138f191fd1))) (q (q (ReplayFast.packedGroup 6 0x190463f86d903190fa65918391012e2e94409810d11820fa46c788c11cb2365c3248b230722025c5d284e1156625649ae8d8691832c8c1c88097174a363c270857d033208845598d251b0e0db481782391b2e193c2c591910f5e372a409cd8f09c203ec02788a507d610ec6c388ad0096173494f44e19c0a361c1f583b5130d0f262be819913e618621e1c9510846254a04bc09707232c8c55a8ab91996075c66f80f109c20eac6c78391174a45a4518844b1b0e1cfc1b6857b1cf246746ca856d07920f0c6cc86c9186a504414e819f0cb2359435c811b0cfe12a485e84690566158c140815b1c250e465918cdf09c20eac66588131b2a0f4c022839104123e6c937439183ae00ac1c893569027013c65283ab1996075c0158ab51572388446088131b0e0db41c891a10ada36643648c3528220a740cf86591aca174c35c85bd1b964a4a1c8c73f0e360e42409c0f11519138666f80f11646332c0eb8d8f09c22e948b4810d102636541dc8e7908961cfa409d169174a03c466581d7009e204c4c389390896253c21d8b4b0e8e263c06f82770c0a172c490899325f22642409c57101e2075c015804f086a10a422083b51026205449d80b712a2265c4ce8d870e4617d430280df0b6e172c7c487471fde2684491899f186a0aa413b89a30a0e3a2a270cd8f1646332c0eb84e1127237f40fd81ff215639826fecd8f1646138402789870876263c3278d97194a37f44a74cdf9646332c0eb804f19be2e948b480fb114a226c77183ab1b1e112c21d873f115a39e42e68d949dc7013c45288a3086a363a66fcccb1646013c06382091dc6363c95f88a5084610ec45388ad073e388466f4ee39646363c95f84e111450fb611e8bde812f458c0218d2507da025c0624391a19e0e4204bc09721d53b5e2ef8650918315c46c78e210c2a40942f18d97208e19244604a8d83ae2a3402883909cc334948ec8235056a3602710c1d70c9e17346cb89331bfb089c47749fba7962f7a4fbc2bd095123064fb842313f51fde3fb88c0995b08e46cb8237846e08cc5ef8cf503ca469205ac0ad087a02d2225c0270e461c6c22580ac980b009ca7e92db219d0016002807281272e946c780ff180a08241ef91c722da365432880931fc202445ef4c05956e159c6ca828d14b329646924ab7806203fc1f59061016d2ace1b983d314b234948b685cd20d929661198cf5046e16440f38e1917bd28c65d280fb0062332c8b481d7034a2a3439f8005237103f607e83eb18091dde01883930eee1c843ad8a311b2a159c1d983789463193c1468a308f2f332c0d28e79039207540e58d951aca33d42b88aab0b22175c15786b91dc5171e04a80ff012636542e394b68eef03fc1c980b68b8f162c0f987968aeb2e9401380fb199645a40eb856f228e02da225c0051f91024e1d983eb0ace3012027c5c7009e024c22585750eee020c4a085ef199607640e58d9519ea16d48e247778896171c2ba8093009e207c4108b230eee17347ce8651073215ec02288810bbe0e841d185631bde38bc3d78619044e48b413f83188eef25042f781d7199515d62258093009e207c4cd88210b8e26342ba81030072363c9158bc720aa361c1d98d950ae2193c6f7841d2222016c780822724be09fc52c471f8af6406a2bacb230126013c4c68d8f09c30ee41da8d950aea361a225cd8f009e26ec04985c70c9619246ca8d970ae240941138d2507db08dc1c8cbdf020a31fa049c04f1336171c5d283910126020c4a08d8f07d6361c8ba8d9503b21e7c665409387222e94027899b0b8e03c4656810d0126255c1f4d3cb07bd024e6c78b23004e2acc55b82090c0a26fc04983e90442349411c91d90466365c78e8dfd19e90fa65918ccb03ae25042e6865103f640f478e8dfc81270fb41f486430756207c41084031dae112c4e087770d9a536438f87c1015a024c2704cad809e26ec5d2899b1b1e0fac32586491b0e36546cb857b2322394c426844d84be25f21c8cba5009e266c1c88d8f07270faca458d868723013c4c68b230722255c8b48e051b0e0ed46c74391809e0e444cd85c7131a207c4108d8f021a044c91580df195a24a44e083391b0225ac19d818c8723013c4c6899b137610dc6c7404f8b8e0e448108393020a2f7c74785c7072240841c98109164639847cc804f025a30d4014810517be0eac04d91630192332c02281d71b0e3e7486788d31e161c5a027c3910b8e40841c981051cc22dcc0848b230eae13a427591dd1f32180405e8e21009e361a1c9c5c7072240840c383ab1cc2363c7cc864301e22e941c98083020e3fd45ef844d12ee24ec048877704c61c7c05943938b8e0e443ab84eb09d20e4c08693cb209944ee2b8861887272e9459180270b8e0e443ab84e71a8a0eac7308d8f1f32190c07882090c0204341c98d8707d6113405b871f0eed0e4e2638e2123be1d9c8238e531d2d0e462e383911646534c7cc839116463f4c6c38d8f174a53844c383b31b2a0e4c4a891c722d10e4e2e38e611f320e445918fd31b0e363c5d294e1130e0ecc6ca803101e2082405b87210e7a0e4c69282390c9e365a1c9c2090c9e08846cb8ccb048a08fc0d28bdf19ea072445a43918b8e39846c78f9907222e941c98d87076a203c40888db1316013c09681231869013e6c783b501e2082405e8601044e) (ReplayFast.packedGroup 6 0x4a44728fd113651a2e4e192f912551a264e1899d11ca49144d9461f8052247226ec8e5091300a4495437784d609d444e415382a214341bb827502a50dde13a889882a72b7c4594151934600a449140519e8e22a2014c33715be13549634007866e04cc417882b247a39cc1ab847f0d121a2c26a84dd09be05440a9874d0e9e1d4424480ed276251bc3b48edf26fa26b430e861f0296033402880291bc64c74003899306ee268255bc9c7224624aa4fec9830d9a27f43e08f49123d2ace19b82d302462a7696384df09112a363668687248e3c0a52dcea911ad29664688f5d124d2946643810115dd28d6286899888c3142c2304a2d85c22734516892e946303e407f8acc945b04cc84d4a2b92ee3c4c4ba4a299d1227f628592d293f70ccc6ed49f79396189c4d549f3932201c447349e5812a0e42065c5df01950dee2a4837a921b0aec4fb48ef8afa08b430c48cd8fee23321bdc5530c3100b6016837a91db040c74148c1945a28d451d8421147d22ee2948fd6916f1b4c32f8dca916b28a45154893807a06c202dc05b079d0556262866d0d7d04d609a81548f6b17943da48138b9641b23e2ca89042e296a3dac6d527691cf601e873c8f4b2d345ce845b17451e8e1da8e808f2f172c17581f88eef15e46104759820a1d623b0c33b1f451d7e2c88e5a8eb3017c0b992b48e8f3c7481e47438b2e4fba39ed1a30ec11c7600494908e33082410347178136087c4fe4715876e51ec859405780ae1f1236cc03d24e91b5e08c94a48c77132ca1e8e971e95171e0cb8e5480df01bc45d45ad91e623dc16b890c8aef16242b485ab21b246720edc56903b62a749ab457588a24baa2b6c0cf11d91386475806d1329112e989897e80573ea401543ed97ba0fb2202c013001602221f6d40302190fa63368e6c872b2f8448c43938726097412b889a872724dc12c88a0846f231c36041ed82664fda0cbc52b28cd02de7dd817e816b048c5fa40b397922f541488bb8815f0ba48074097827a0b22047cfaf092218fa001c0b3000602da039c6bf0d260bb2029c6c1206a1a3c36b8892809f0eac1ca402b915a09744bf4001809e00ac00080530afa00f41108fe1015d014e11b8d24809f339466580731b2a07646c7804f07ce014a039cccb0056177c027858b0c9e01cc104916924de37dc7f083f907fe067436a863b0dea379c20c8dcf06de19c2039c0010056025c67a808f0056363c000804f07ce42ac5d2802f01fe02dc390873d00e62f7c94280978b162792039c19d156a2ae402a80971ca633d436d81cb034a361c1b6803f1c5e388a015c0011b2e00ac1048ce5007a15f4225402b9b2e23bc6cb802b00e619446c7864904422562015cd8f009e0f9c665802b1b2a0764029c053174a0ff47c58d86805702d45ef802b250902d66cb94f7012e0002057c1af17be0794942409783da22d2039d4030001014e07f802f1d7a39e2015d1c10003013c1f38b23005600041048d8f0202014c5d283df0bca01cc6ca81e10772024c7258bde8127009c04893fd25b602ba039cb23009e00ac00082091b1e014c1ef807319ea08fc6cb8fe107d901ce2f2857d03ce2942029c10107ce0ff42f78d87039200b41da80531b2a192c85985671cea1ed43ae8cf50f4a078c2d78d65184a05043dd8c3480a700b40e481e719ea014c03987150e2e1d0c3ac819706f100060158b23009e0f9c6c7810101262e9401380b70e421c8c3d187190e8e02d404b8d9503c20ee432585af04ee3f24602800105c2014c5ef8d6519ea078c8d2409780562964027802b012602d432782211fc2025a05acd9711de365c5918d8f020208849e58bdf021a4c7420288b681272c8c6c7804f07fa08b42f78d87076a024c1e9894e8127079c67a823f0126365a04bcbdf250a162c2bb8df303ce379c2ea40939cce023e1198d2480572c8c02783e7156a2ae4665802b03ae023c5d291690aea03ec6c380b706da0fec1fb857b0e421cf473c91a11b2a15b46cc80970126365c2ef8df70c9e162c37680b51a4a08cc67a91d90336394c71e8671226e37d496a40b5956a3f848cc9290812708e40498d24812f0fdc1fd836d011e332c95482310c1e024c6cb858b21b619646a79411050a397435c8d6481272ad455c82431fae3602047cccb03ae00ac1f383fd1b1e361c2b783b5110e0de4104926f0ebe1c7486789fa809f025c027808f0afa00f405a8d951b1e4afc32583e907260eac0498d87078a13840d78083113a229445683df084619445b488a689c3023c04b8221195a34921c9c3e9174a363c05a8d95011e025c70283931b0e0ecc4c3444b835e0794a7b40b5811e025c14691c722ea3494104822d1b0e2e946c7809307561ddc2e3408f812e013c55a8ab91996363c1f48ba522d200bc2258d8706da45d42bd9109291600fc6ca84c307560f142b4864b1cf20764874873f0e82365c391874b0bbe38ec05a91050b5a2f7c0478cf50b0a066c81e85630d2e4ab2225cccb005e4afc04b856f07d62adc05b83ab0e421cf43cb43e9812e28cc5ef90ab1d1d0f264ce862313450e460158b7f26ad025e591804f0722025c5d28d8f09c20fa46ca83d303c2192c1b6902f09863a5c1ea83a108960f241e185e507bd112e27083ab01f615f40cc804f0a5a0824110844b1a4a1d1c11c82771b2e47641a885df0c76)) (q (ReplayFast.packedGroup 6 0x249a4fcc0290d2613240a485c90c021afc32886811ec217d44fc4a2d936e24bc19b872704de19847b7899282a326840a888dc945700a426c806e89c323ac270806b28d6252244bc12108ea2f123fccf3d005101be0148f3d00de2254037825d11b112c628684b084df12f45154153964e3f4c6cd408da6c62b5a037c0291e0e01bc4c28973116600a452c826f129101be18e806f1306521c345406f8052052418e808d0312186c0a9806f0ff1054e0a98007938a001c497415382a61372037c6930c361324810908301163d045168af1190a01bca438896811b00a40468a3314b7097c4b64a3394b228cc4568271113528ce1378a3294b31a4c26482e91ebe1b1c36183030b8a3d649db850f197528ce13a8942945b251ca43893e811b0c7404688b1290e2aca046c029063a02347cc87f992e2521c4b4408d82b21324a60813b1e5e0d1c841808d01162cb4357c06b2a0502363499347099214943ab85c909ca13a435f8a43011a3d945df831b04fa41aa162c42106ea116495d8c3880530c740a486af005222bc3fc82c49457142409183751f0a3ad23fcc5130eae3e643fc49fd85a60cdca7c47f99322239c4cf89b50252048c1ba92bb18750b164cf89c90a1a272c162885528be26444da84b186ea12bc3348ea308b90b164e4850d139626044738ba315be186c0c1892c805300a419480290d5e052418e84b128be229445994811162225428686871cde0b145d944b1945a00a43578149063a102433e89fd09621fe44e644b190aa102434384b1145528b66008028945728cc4d049fd863a22cc4589487112900a60a4831d145600a428987571f3227f44d189b9248a23aa4fec68713fa25dc4bd90b911b127f634382d513fa28b419b8ea1247a137c09992e30cce2382516c9211e66249a4fec92322462372014c31d1456296c7cc867d13fa00a43fcc665145900a601487f894571abc0a4831d15de51c44b98d450306186c7a88c2112ca2964a718a2a94b3060c30d8a589843260c4c989cd134226dc16a8f1495df22cc3438149114a2b4644a90b915673e6445444b186a225ec33184b1146a39bc3e087c91d621e0422e92d129d527f64c289fd12f5296e568898294b3409c0c18d450d0e296c7ae898b25162692357cf990d5d1b9e5fc948d19211abe0a48a59146a1b9c357831d0812272c47386cd0cd23a447a34a598d5e1b9c19489c88dcf1abc19486af08121b9c33e89cd0cc628b609488eb262a3112373c6af08121a1c516831d0a12296451986cd0cc61b9a52cca2d0a121a1c357831d1466198c9ea907d030a048c4684a33a17223a2516c6af065205244d1814913320c7446e9487134128ae4bb898312f614247518a2a945328cc5b040d181a24ee2357c25d1302097446c825d029225dc922868b9f3225ea134c68b1389052631f84c90292239c0a482692196060c0c38f99063a234446c88e10d5e23ac0a493448d5f0b5419b8df90d5d289e9a288ea829309a431f84c91f320c740a489b50c7e13248658183030e26044968ab313960efe78e896e829309a47cc8129077e18fc24990cb0306061c7be8a2712f6247c4ba81230cce0b6c291813326660522513ca271e3a400c198891d26a625a2513ca2725f6448c4dc4a27924e048c33386f118890efe134863f0992432c0c181871f320efc4da89c9130207b449643bf84d2432c0c3863f0992124c24681831f32144418e8a2700523c7436d900306620bec7958a2880530efc4bd8927005226e21dfc50b0cc60efc48f8a591261289e33e8129136e289c78e82f115dd28a64b090d505c20d5c3a680ed12ce4de448e4a27945a27f4513444585b6505a134c5111e7614447be82690c7e3c6c7cc8493030a0ca4514844511ce102449689c9132222bc0998ae380da404a514c35b2005111622282690a223c6c7cc84090652023c30e831d15c623a451488ea95c70ca45714a298d9a28a47f44ae388120d7c094867d1fa111162228269112a2b8c46f4bf5892639f2571c3291efa236c21688e711d218fc26084090cc619f46db4445888a22bc5fa82688b4b16945714bf59efa264403690cb0c7e061419484c1125a27242048133202511161348f7d219618fc0c2835b0926130422290030812113c19484bf17ea226445888a7116604cc2858663073a3faa5fac40906520c745fa89ad290e26ba5fac40906520d7c216867d025240ac577444588120ca40c289931242142c33183bf826652ea134c5110a4a2fd413483db0c7e3c6c65b848d092237940b58fc284d330845fa8f7d04d225e44ba88d9114226044bf83bf088a26147b38960984b09d444a426998422fd4370860f014209a41bb88ac9843180c5fa43bf92ea2364450898112f225fc1df891e980b48ec4bf4bf597c200aa5d1cba313692f86303832e946b142c51a4ad1945a23a2415c4bf0d0e2b4433394088ff31fe44704773923e1dcc4154a2186560282003c9cd05a6001a373cf570dcd242e510890a97ab02744bc4ba3974627225e4d3031211288616d8a20877f16841df4bb995de27225d2c2db11d52e8e473948713952bae57580fb16b52d362289218905f20bc4bb4b23943619f40948c2a95df3f444744acd9392239c09190c49573496487f481b90364e62417c81b29b120ae48f8977130a409ca6c86cd12f248eca1987c08ea3) (q (ReplayFast.packedGroup 6 0x25ac0b182e502ea434c4b888d7068b4cac5d94175867a0b941d783270db63da46968203040a0d1428a817508e6060486884930d2a487c8a78dc303520e3c641847682eb1b6c0ba4473875e0c9c7b486db068a145419e927f1d590d1636d833d02b214ac1d7845105d613fc1a2818121a21c1c60390a908262c9a0b1c2e505d625bc0b182e512d611cc42682e511ae50ac4b9416385ca0bac0b1896f123a232e4b588d7026625c43e1897282c70cfc650816308e70b9448e4163a1e60b941d782cf12d6235c09984730a0243e43c7897101da4eec26f91e90482058a239c4b712e225b49c192ff0cca3e3c090879112c61da474984c31cd611cc4658964868b3ae41d7417582ea0d12650c327224a2fa43009216990f4d3c1d74c838a2a3c7c88a8e4904060034062857918710e3e641838f008a30e2641c0c50af630e2625d0431931312689292b0987712e4099872d21f130e611882050c212ae6855840081030e7c0408ab88c9b10ec3269173278d30ce6248287189530a633086ae98431314a204c1986fe3b2452c866d21b52fd625c86ae97931e74616829b18692ede33092730d892e8e173833b023a405c8e692990af23d6241fc0d3107d2e0e8ab8c6a965f1a447bd4b2d95e203ec5b04ae38a5a40a21a2c34521a21c1c3189263243e2b8a593d2630d2a124c28a911d222d2c8e1528c0890db21b46e54aefa03e172c94785810366306400481c724011976101865c95c742246198f6895bf114497a470b898a0fa4a5c8fce82fb04ec1a0852b098a0b9c34990170bd20b2a0bac34528c2060487a90fd0db62fa490390151f3e43440be8ed505e6454434a80d70e16445c89692570d6205d256bc5191f0e125c7954acd8cc2145c7aa4879820e064a415c87913da085422d8b6a8d472ec45cc86a3176916b616d8f108aef0b6c41541cd839a15da079c1c90b59024e079809281fb0ed407e42378b7608da4fcc49913f123069f28bc8916b22d44604ab384122f9252cc4cb275d1c7e003836882ab1a340aa43e98d1a0fa2368c3fd0e3d19ae368866a8aa7154c68a4a3386422b7a516c5eb23b528ae2a48dcc944350c48164a118a0a4d0236fc6df1ba527e624693308a6b141429a438590da0e124e8c0d31941071624e81c4922f0ca45c148c7918e4142484c4ad0972238228ec3370a3921ae003896a90ab52bca5348398f824fac3e4482f800e270228ec74d0a3a03b475884d509a6480a3fcc18d19051d469a888dc8e4f12b450846ef833e067484446af8a0e3a522f4c451098a443a270c4c50d7d12c612e88aa8777057ca3141cf83be073c62c42c5907224ca134cbf50a8505263bc8f128037199ca5d400784d2006c83c82690036061c00381491f5a517c33e840910aa1b6c7cf812922a20b1425888dd11ce239448b83bb11b512c67e8896e858b1b6c7cf885528be10248a881290cfa061c3b3854309261c0c30e82c509622372162cfd1133e264416289aa8037052427085e9000e1b6c81a801b0d1e13248c1832b204917a6003801b09c2144c3ab8e691e3a0bc42f48981260625fc4ba8f990b4204a45e28c288bd3138428987570036001c7348f1d05e201bc4b6896326e225ba00dc0070ece1384289853b09263c2436d81491f1a18b45f482fb05ee11242f4801b0ddd1386003826909c23c7452d896089c33c744358f9909c21324a30870d066219844b0891d11ae1c9c4b444e182523c7417884e112122b344da44e19e3a1abc4b892f9123909a600384e104d21d4419387739cfe256a3a8c0071e3a227c0038f1d04ba258230fcf1d1fe225ba134c0070db609a47cf84e1064e252a134c4e1000e3c7430f8269113d187e3708a2084d3001c78e81490c3e4c643a889610d4209d413447519e3a1a8460382f10a1e19f43a8843f0d5e0b546b946af8d420bc49818bc51645187e19780071e3a052418e87672632187c48e896105aa0ccc4e892491359187e00386db20120d2c0ac90b50d2a4cbc300921a89c3001c78e8253113d12c647388e911c2237c70f88da8053318c1198c5c800f00a47d684b10052001c3fc89cd0c3e24c40c388eb116604cc96788eb202613844b944b1905e12c4014800710ae225401480070962187c42b88990266132419488b1259e430416b889f202e226a258c0291f5a3e6400386af029223743b988db13f20c7425884088d5f20bc4fc800706be1dcc0148a2b02663e642048ae301e21324408880f20262edc3574a2b9456001c1af80f10ee6187c01484c902921ff43fd892100da10e47cc92bb176e53ac0458b2e858b3e64204812902460b12515c9f90ee6187c0038149130e248c036813320264b3a4fcc773000e0ca40a489a1132610e44fc8f99257610244618129024630e2417c82f000d27e6003832911d11dce0038773105f0524a514773800e00a4810835f0afd187e0039451005113768278ed90d81001e0148f3d000d01be16988d6800f00a40378007139a261426c8f9903db23ac498815183da26e2003c007005201bc18e898302a225fc3b98149105d054626c8f9911b2247c4bd813312c2420c49b82d72181001e18e8a2b000e235c30f8970800f0c745158151000e097c4724007800e097c26e4151805213241978693063a052451581510a763e6428089f9145a236c47484b111c128b6516948715be) (ReplayFast.packedGroup 6 0x132c9d0438783160e1a179c07f210a0bca36cc8ab112a0d1445746b5a78e4bfc22384b911c91a26986878f0f263ac43c38fe90c463474472467f85b24b722e9c07f212d133645588af096e13322bbc8e705b232ea266c8b1115622b445792ff29024ba2232c07f06d111164a089471dfe25221e4cc5d26962f0a1c3c07f27cd0d763438663265a3ee20e2c123192505d625c84bf1379051e22884c50a2e19cc8c484750f5e46fc0a34163865a1b8420494cd08a2131428b8673231211d43d781478dea445c39580491b9613bc3079055022a2cba09fc1c918ba42c40e886d915e1023627d84eb045a100203fc2cf02c6051c173808d064e111419d82b100fe04744268945027e19840e2894112921a1c0ba42b1830e0d9203fc32702c61114426808d023a04fc0a3942306760b9c0e282cf0cc20ac41b2866100fe26f449488e3138226ec82e8c0b0f6101fe28b8661059e0d7403f927528760e1c2bb84cd00e2096c4c7407fa24a3254959866f1b96114436a8707059e01fc1e48577099a01a45248789055e166c0de890d062a119c232804d1c5d15de12d892a899b12e40998c3b02961414392899d1816268a1e4c109044e506c3c4407fa24a1d7c03f85d886bb239c47288eb0ea25354a0f42b1881215dc75782b0838b183c2224147811a111416783c9028e061c29f4147a7a210249d588d712d643540a38dc8827f11140468163038a0cec1ae8ef10a2e102409f893521621e7c1c7c1290dcd04fe09f8713044e245a158c5d311c5071619384450daa1c1c892860f011a04744268163071e061c64a8ef109ca145c78f9115044219fc173888d25660ac41578dcb099a07144a244cd85ce061c03f85d9099a4d5443d407f80fe06c2259c41908360e94731414789661e4c76f8123028d19fe1938445071e3bc404685170252445411084090a02060416788d721aa048c7ff8b231869197649689c31816272a2e9c8e511ce23ac46e8667280d15de47189c1137a11cc2bb45c784b623922cec04920a90bce12c889e838b0bcc204408d838a3e6404641b1960a075ca3c408d888a0c9c046833b0c1606c417381290cfe09f4188822128210716046833b064e0d94222860f0362449417386d502c6062c88d852b1e5e04ec18a865905660abc2e384510a2e21b430293a3038a174c2ce45c78cb2182c33f41b1811a0b9c222884d02c6183c3028ef10a26145c20481b1128a0bce4698949211a25020d8c25b0d1102362228605011a058c49a408d888a1b540b18327011a2a1c32e852b02b20cf41798317062a4f449cb8365025205bc42781b1001a0a042a685550cb6088411387891c6a01320d8c163011a197419e82f3088a1b541938159062a0d940b7884f272e477418b8ebf150e06c430582210f121ae435e86b51de252f4a5441b1a72e14ac543807524c62efc14080610a9a196c0d894ab0b8d213e9cb808b228238ac2658f65001a522232ec32702c6023475f84452482183c06293a505e64f440948f3d031630041b2408d888a1b544268163064e0b3c64c8a9702b20cf48768fc51ba20bcc18b865d23ba0c540988fbb27a20a047248409025231a482c841b044e227c42788d700d60232427c069007e25ac4278f7326992a5e0b18a9706ba2eec0e091c3037e152400481b125e52eee1e48445152e0d749e881290c1e213464c8163064e2eec31e8c690a9630046038199036200346e582810b2a3f74a254c078462351c7298f6b0f113006184822118cd2a5e222832707920d9479e818a88e7188c4dd4445888a3004239444588e611140c38fad064e11cc2228187199211cc2228327030e510c167897112e62474a2f840912de0ce47b6444588e6058c6928f2505ce11144698949113624644a3905f1289111654b8d2505ce11cc79282cf180e01ac6a7892f125a11149674d4f8266353c4e68f3f1391353e16792f7259d301e45788b31132301c4584a979a4a0b9c2398f25059e225447388e911a223ac96883390faa2a5c85b4d2588e60b3c46b8f990812435486089709a2b2cf4598845b15c92c1657d81cb160933d6a79894898933c34801465d80321972389c1c1037e155400a828088e731242398163128225aca118259115511ce2398c4905ce058c49a82e704b21c4c44f4cdf85ce25ca239cc4902c611cc179942319be251c12c88b099bf0b3c65d84b925fe1e4c3c38d1d128a09644574cbb8a0e239c25b8e77228511ce624847302c62524179942304b222ca643c6870d9a198c91990929893321c2398c4905ce25aa643c47302c60b3c64382e7196f24d4656c91d12e225cc283833911ae4e1c61d90d521821f549c9806900e21024774896712c625b42e49128990f11cc0b18c8711a625244a2942b1231321e23988b5059e321c650c92d12620d144684c87990e141c47589cb187643e433287930f0e07843534c49859e31244de48b59392273445a892e990f141c641c6cd285a239c9dd90f89893238c49489bf1382301e25f9276868b1a1c1a248b5a85623a203fc07f00f604f4011827b059921ee45a887a8e0f00743834b2783a62b9a383c0130016006462444739e3a39fc1e4c16305e50e3e193836482c70ebc7cc82e505d60b3c0b1884d0c0a321c307866112d625bc8698175896e1aa43dc8ec10a6614141e48f0e82c70b94175896f05ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7432e939917491196132826c888b0a7c6484343864a0002136c94304da226a0bec5070dc214b40be84cd0ebe1e44749932682fb250c4a489450d4a24e20b1c16302fa1a4c17381631cda198426290171e6204bc19d82370a0e0d8418e86af0d9a23ac4988949132a0b5c0388c3a846f12e425a88da82c701fc1a1816312b223944e384b9064a1b34614846482c7058c1a08343098a1a4c173807f046e257c31184450d8a30842cf85150c9a2542222c07f068608dc4af86cd088908de0b184650cc24c9ca118236888b058ca1185070cc21b8c11bc7c91d82051e283814682c70d0c03f84650cc208dc193844511ca058c4e345a38d9a1aba222c507064a4c9c22287c9285e23aa232c4c51c511116283881a867f1714475432791aa25649c4895e846f246c49888d102c70c943668bf4828f1ad487c889480ff01fc222870712d501fe03f8707028e08dc08e897080ff01fc0a38163067e407c4fa866106620c9c28386cd10721b8a193c70700fe0c9c92d8972867f0c9c2e9807f24b632842838c83064e01fc11b814724b60474222850702c6272c4758ba5106620d4465866521f230ec19d879300d21e1c5d986a70d0a167c70681ff03fa069c0d481b9109e00643d741638e0e058c222896a82c71c94383893508ca08dc0a3811d02c60cfc65b446585ae235a0b1c163088b08dc03f82d9830e1c7a0b1c163046e051c08e89bf128226f416c84451e62270423290b706721c944944465937a12fc471444582c625aa196ccef039607440e98cbd163e500c6ba4163846e051c08e833f064e174c0b18945088a246419c894882c708dc0a3811d064e174c45a850702c6239c49689cb21f21b349dd4163a61a1e4c76f8787096e19fc16c866511d63fe435381e10295051e232807f210e051c232896b046e01fca12414788ca0cb42d18163028e04a403f832d1792048c84388d68b471194520896f12da1e5434385a311ae0b6c77c89628b471e543438465065a08dc03f85a30106439c3d4840924ca4cec46b82db0f62198442f89648f63145c76d47a99ff6235a2d1c465096e1e54343832d00fe24d47bf85a30d5a41ec2a2479588ca2904232884d12e5119619384648ea312e48934465846e01fca2e84648bb724ec21d89428b8319b444644658bb608dc23281870b822a5c73f89bf13821b344cd850d1252238c4dd807f0d8610244b584c50d260cec239833918161f04371939b0cc235a496286c48bb72a5c2e08e7f0bb624bc47489cd134227149d492508bb7141c11b8465030e170473f8a9700fe2c1434985db09724bfc3c887951d261ea42e286cd0f6213143a8892b1246188c21d88c48ea312e497f878f01da0ce49d3824526f9171625c92ff0f1e03b449885c502664eec12092d88bb7234447588e50ea2176a582cb0912e52aee4978bbb11d12a5e55d823701824aa423281870b822a5c41089c11376238c4df89290d9a04cc58284090a2a0e247748339013a1f544d387370a4e0f6c9be8f5b0bf603340a7938b1de52c167a38c0b0ef12a5e55d8237152e17045db8b05125e2eee4e6938913892c16383891d0a0e2c144b94bb791a223ac47288e91816141c9c9878f11be14bc7e088da957739fc2e04a978b8239fc5db8515046e11940c38abb067630843308a970b8e250412d89ba952f251c12d89c48b8f141c54b86cd0dc61f2476092ff0972171a55dc96b157624d25dbc23708ca061c2e08e7f08121ec46e4894111c626fc494866905ae048c79147b188121e3c3d8892f139a302c4e247b18f2216c43c78eb116461b345db8ef70f612ede7a388d096473d1c4754097801a008408c8096961324742838b0511ad171628388eb1262171487c4b05a1f24ea44b645c78b8e234a55dc8d705ae32b254bc9c704b625222e0c5c10e0e25ba2e0c33f046e01fc1b0833106d2061c54b89cd125e26fc2e088e8952f08dc03f836106620da40c38665152e1c1c4654a9792624f244944a498d223c82492c0cf01a6249248bc51725990e1e27a84ef217a1b4a11bc237122e3cf41c34a4580d62aea48bc23700fe421c48b4a4180fe421a48bc917070e29040c2891c922f25bc11b884d0c0a25b446b889f12e61a1c48b4a4180fe47fc11b49179fca137c584486d897e21b247fc4c5202d23165db86e290db0b6c85b46c38cd2048c80c45db8d9a339c77b45c5a3d24eea2ddc5db148a290211bc707046e25c2179c5550b761a44a1342378e0e0e1c436807f05e6132411b8a490b8a172c7bc90d723362a1c8188c5b200a071c0fe45c5870e3e64179807f070e001c4368237152e132438f8a4924b6061462586c30b8a1374094840906c20cc433488c5294223fc93692a71859171694785c518711b0e11b9457122e351c87381a9034e087c7178def018a0c6400c94a105021a343614a97870e3de44364a879f621b1a524c38710da0bcc03f82370b9e416c94786c10d1a06a49df868090db0e1c7cc886c918b23146cc82991889245ea2b8fc690f70dbc1b683ce90db102403f886c909f37bc717884f004521b6094867d12de3f4446b484f862a09fc9e947b19e8e23923d7d1250352069c93c43878e4a0e1a3afd3b3278e111c4c742f38e0e0bca392c07f067a27d219fc33f00fe27d2179c2f312691c1e03f941885e70c9c17946d991621b6445946e78d22) (ReplayFast.packedGroup 6 0x12a22f6c1450bb310144ab45d788ca256c349894a8b8b11944ad814512ae027444e93e31b9217144a88955088e0dfc6ff895888cb0514232894b21ee05144ab92c91236252c097894d261e23520a2c5d70c9a256c7cc814513aa17b44af868706c6028400385d9129a0dd45e082cf06d119362eb8fad1f3205122f6c5d7129a1dcc04e876712b2175c0508f9906c605144ea85e7a0221766865895086ef0ddc4ac45d784ba22722e9c6cd0f55171683a93c727664fe49f1895512ba253c4ad93c312a115de4018576813b02742d1c95f085b3c744a5409d92a6227404e88d4881b4e04205cdd502cd027606986270816255c04e891b081a10b42e9440d81a6189c2058957013a246c2d185c5081a174e4ea818517c9171606986270816255c04e891b0b4612147de894b066a179a205c4310972102c7c845a389a61b34050883f12ad027631387010266255c04e86cd014115de589894a88cb255c0c98405825e252a1b1cf9912a90d162608ee486870c844e24341905a209c92487fa85670ae41598310864f019448642cb833a428a164c317055a512a163d3ff1b72192c6da427395960a7c54a426d8d3a0b2c17b82c881eb09b407a80f9172509b65ec80ff168107de4c28339123d06c61068b4708b62e02097cf3100e20b940fb4071810201fc13681b1284601c408e812e84db01c41948ce483ef421c038412f864e246a038c1b1025e01c4a1181f7116a099e80b84c5174507de0d8807128462aea097c07f229a01c4097894700fe2574929835f24de45a404d814c825f01fc8a6833b06c20d9c1338071036201fc4ae812f128e07dca6882c7021221541b185e522761942097c26700e206c44a3812f06760d9c03f895d29a20424202814d10a9099e038807f12ba251c13389c483ef1024094867d177106c619d81f7065206c4301907f065201fc8a680c7210e45a4167889d11aa24cc4a8806b0a0a10f49338c92836306c41728340836301fc0d8889d12b209cc49941b180fe453403f81f70daa0ca419d852d0686446c18b818b1e5e18d48b4871d1ed606c413643439a2207da1a0d08703ef01c4458807100fe094c4ae417da8d6264a0b1cb5d042a2d5a038c16300fe01c420488d5296643c20b1cf3100e210246e487910b623a4c5918669064a4dba038c1631e6201c403f895b12be0d1446a407182c61b8403881f700fe0cec79881630a0e1b8418e85c509564bfc3c88e930681020603f914c80e301c41a14079813e41dc2f684fe80e301c4754942306763cc40b1807f06be501418e86e1223a01e423280c710a901e628386e1223a0d0476487c9046e4e42038c0811e62058c28386e100fe14b403880791f2e05f40c58f9d046e4bfc3c88e9303ee0c741a0d3990dca19944e54079867601c4172808102c601fc296817d031641fc3708079203a0d04232c2ff0bca053494c86190ec63f6a0fbc07f1f2e0cec820800b001a053418891150bb101e603c94e710aa0c1417f82c30372119203cc07927b2042408280bf03fe07dc5b98e2f0b221192266c4510a2a02fc9834465a7b2114428a85ff0be631cc6f786a483570cfc42a417d8676174c038cf3102c605f4038835f068501c6357857709724bfc3c9878700fe119444581ab09862bc403889f31a3a2652232d2530d5d05f619d8f3102c601fc0be83670d5e15dc16b914d29a232fc084821717310d0642a8ed127c10b1e22882c7091e124c24a92990eca47e41818706858f17cc2ff851527b221441a080bb017e0ff4707813d1d863aac16390510d6241aa1a0c5f30bfe14549ec885505fe0d8c16186510c6a164471e810d0bae0b1c5028e6b026e04920becf3102c605f219fc2ff07c905f6296818b0d5e15dc16b8c74828f12dc33285a28103020403f814712b2508c130889c828f0d0c370808102c604ec0a382e506823aac0ac852b00fe05f4249929923f209ec18186b482fb1b8404081630682051c172833e828f020472680811d523cbca11816300fe11941af84cd098605f43328146899b222c9379169013e031c8248ff70715119637080810a5a508c0b186d908ca130c136808b028e29142bb446586820cfe9ec84cc828f251413389c28103051c0b1807f067e2564401880512b6246c46a930d0cca0b6c9c181330f1e1e4c09087c30eda1e1c4af92e71f261a6c3bf8933129e18740408e6b12a64cd44a8433f82c60cfc1728f310dc2141c3578577064a068c23282670986270c394898e88cb01fc4458ccb06be119219fcf31067d1766941867e867f1b840b185d90c9a12ac97f878f0cba1a2419f46b588a2185c88e8e231c8e145433f88548bb3058c35a84c31e62176428386af0aee0b5c6bb8f4529d227cc61d45778aee23aa383d14d1c8e215235ac33b27b2058c37084cd80fe1332357c9491232234c9bb89448d4b09f4755831b09424ed233fd13310dd17167cb85c509d213ac33f84770ec62bcc6e38119262119fe94b92830f0a42b418d464d80fe0cec17293d90999174e17283668b8b3e5ca5844cd8c2e145442894b5144a447450a9119222e158c6f7815b0bca0c6a232ca8100fe222c629821704162d8463194a307fe0c145a6436385fe1d0c16141479e62058c03f814712b6246c4af937711a9051e0b186e10a5a062c28381470db21e3c3c8833b1d2611941728c7506c6)) (q (ReplayFast.packedGroup 6 0x742ad8011040e1814010401180421814008801d0042180c06283df0139008601080511691008602880770042454a028c831010e01445b980cd277a18741b7807506e223ec4828577106a1ff47f483370faa1cdc9be87f480a3153c028855b0c21021e010880c80a3005ca2c8051004220842bb87f5097e01d41b793690c3a203441892ff0f1e3ac47f4883526be021a028d4e7002d008603f801700a20db4008802104aa216c28a887284ab005c1b6837129ca01fc2ad854f0c31049e00b851700ea149c1b6801106e2114c3788fc327be11e203bcf99002f005c2af80510a9e049c33c855705ba20a403b85d1228a36ea03bc01700a211949058254802f11942168815095a01d423293bd0c3a10b43b382c500a20044010801d002e20a44088815106a168c03b442da8a6432c216903e8b473fa47438f12895b01d423293bd07ce153c3278f6088cb1014406812710624ef404380750c6212b4410846505ba20d419a9286895b168c093855b0a9e18444108051110612b42d1887d024e223c03a837125fe1e3c75885a5208e21c49088dea8b4b014403a861d0c62224436688f08b4715dc03a85a306de4d7c4108405024e203441888591069168e2ad8557277a210c31c457780a220a2232c1270a06141c44242dd824e014490842c59062049e23282c50aee0044010801d002e20d403b87fd1042049c40682dd13e111962bb8c950a260b1423284838c0a094404e42c5858a01fc00e855b06521b5424142c5858a532c41042c58aee0044010801d002e20d403b8051105212dc4068dc90f261e1c1624577909a20345f480868907081c19e8c6e88cb211c5a4442d820a2dca028c42d00a2156c2ab93bd1cfe18e2216c051028b2034043c25f104901460288be9277a2dcc482861d019a021c42b8f3d101a1fd43fe883510620cdc3668144810f021c40684059042049e0978808810f1fd4043882100a2241423287fc810f2fa441a405180a220843ee812721223de440888150872537a028c7f5085a12e4043840509061f9423292ff0fbe1e442d887e3298213140284483885a09744064405906a049c9408074810f049c04386031061021e04384592999021e296812721221fd404388a902461012043c8150022005c010801d00ee1fd40088017024e4244043836d090601b41ba8b308907049c848881088cb0cdc9c391e90faa1bf416ec61d2779049e09387f482870ecc59441278fba049c090882523ea10b43ee880d06da116426294c308ee533424186610f223a4c9ba4127885a01d41b680110042155c2a7801708ca0214406882510020b7403581431dbe1e4c24194c30f7e049c40885d50b49120e41094cf0972111c29844658022005c23280870996173c43d4465885a11940c988410311119603a836d0022008400e801708ca530c2648ee50f7e049c03b881517ee2042232c82506da0dbc41094cf213e1e4c76f880908ca4b0c4084465802200840368eef15ba04c49178126885b10b42ad807f0a9e184c73f842d1896156c03f837108a6153c9098614885b2d2419e855b00fe00741038e7f0022155c2a781b3085a0bac2e58aef28d6408a216c0110aae005c04281c315fa005c2ab81c3002202149de90911ca61e243f0425590d201fc04e825304aa1fb2202c7e911521fac3d687e68787147419b93728703147419b835686c7504c62942c58d0e3c5a0a2d1e326f902861908d64813b252c04e894d01420cd487b409d813a051448d8181259105160a2894a835b061c1344145828a3cc44af4145867202860a285d901420b147d640a1858a06b44ac895b0702255c05089d50bce0d8a1c0c40502890b160a2809d030e17620d6c1450bb2027408e895d000e517c0c38857219625544ea895b06d20d944a88663059e527c1624145828a255c050894d085a257c3668f9911aa53244aa41458aee256c0a2894d035a25741c0895f0786254c2e286cd23ce4bfa1e1c38112be25340a2857712b602744a588d507862f6c48d43c3835a25742e292ff0f361d543c98edf08c90e064a681450aee256c0d6832f013a201440186db0702254c86f8959087611044a8894f07b6411c6f387831fc232cc18b834912950e060d6895d100a200c214842f129e256426585c926fe40ec33a82cf12aa0c8475b41ad870225640d693f5078506b64028803070225640d68955078637243c7895f013a120c48d80df1e5e252a241c9f1090618740668de1263a253c21a8950870302744028803085e10ec22085a312a625444a7891b0a320f6c265904727861e0ca1f861d12aa32cc1c089f10c66257a2bbc1450a5a02742bb85d70776246a2ebc95d013a168c4ac894b1e5e037c1e1c603078515de4a686e1065e3bfc4af85772492246a2d1c09d085e10ec220895312a23bd44a741458b4605144a64465a9f62cac9e78955024211d44ae41459296051448d84650b8b12e446a44658a6e0dde8d5878e828b02740a2847f0a6e1e3c3b68eb11e5e033406f917d12a5051604e88d5097214dc3c78eb11e5e219c982409d929605144ab812f013a40a448d409d88ca253c44e814512ae04bc4a693b30f1e0274925837712bd1196232895b013a227426585ed129a17143c785d71236492c4af894b06ef4bb41bb45d788ca256c26581450bda02741cf85d70a4e064c4a5813b14fe) (ReplayFast.packedGroup 6 0x1c2fd86dd0692155428a80fd044a18dc12a86610cb211bc20084fb06360cc422282fd27fe08041428d5e85fb26ec4e289c30a0e0b549438a2284ab1554020832f0bf608ac306851507ce03f4104801f111a0f94180811908ca09548d4848f024a35dc6b782fd007640e212ac0110dba155477982551561118617d8548869314541ed8adf0602056c1f28e37080103f600880fd0b16177c1a4801f0ae231a42b14349802203f42c5801f0ae2177c2b18def23221a541a487051dfa0bec17b8adf0cfa3b3a1a4c01101fa162c00f85710bbe158c34a8349002203f42c5801f0ae2177c2b183f58cda04a207ec49b0d624f7407e849b0cb20104197822b044a152423083470056153c35884550aaa0fd46e7867d0106130c3c5908e88c30104197822b01fa49fc24d80070aa6196433083e70aaa048410484a108c2373c72e83ab05fa12b4041818d26111186003831d07d2173c2ab89bf138226c44c684af08c1155e2ab855b0f3a26da2adc6e50f921e0485289b91d36249a2abc97b0e4e261423089828943010425045538aaa072472d854f87d204a22a4c5491ad608d468c4549827e0a146af82391a2512b60c78b82893703f493f855500820cbc11583e50cb60d24a4c92d485fb32fc4438d6e827f32a411c8cda81fb0104197822b01fa370c09f83e500220104197801f21b616341158225223a4e7c46393dd0dce47f454582fd05f62b7c24d44a1800e0c7448c89371292251c74d89408937250c0038941127a24e43129438827f004407e8dc30ae20104197822b044a007c94d8def027e0c6c275815907ca44749cf86b706db0104003818d06d9123e76184c5118104fe07e8dc300820cbc11582fb027d09ce83394ad273d04fe1f2911d273e1adc236827281fb0104197822b01fa0bec17b834707ca44749cf86b708da04fc139d13104db2ac454a8285154d04fe008832f04560f949cf846f223a082400f800707ce436c2c888c70dce09b48c594d1031a4b7c62740fd80220104197801f000e04fc07e90db0b2209b409d818c81fb0044020813f000e15c4197822b003e4a6c3088def0bc603f428d939f07ca0c0412a8aaf1562385212ac27309fe2b2414f8a9281fb00442b886110bc6010400f929b1bde001c197822b044a08bc228825507ca09eca5294d101fa0632222cd19047235e207ec3e504f65294180845108b20cbc104852b09fe11ac07e84451ade35cc3d18b2081fb32a466e8b7119a2335c57d80950ad603f2222c29f1b622ed459e8db71a7e15bc04a80fc84ab00442b886110bc6007c94d8def000e0954222852b28b511160038041031904fe020832f045604fc222848f273d111663a844518a5123e00392930d6e09541b6c041065e08ac5408c7518a644c4142830118d504fe008822b0412007c1f390db0b2209b41618c310936128418083031c4604a422c851522323214629813f02c10d36607836d069911fe00385ba88f3270419c892888cb07240e08844835706ac5cb8293171106ae142829f171d0106008807f296a528c04e801f0082419c2bc911d23964e7c26285e50a2a154c42a83fd220e4fb48e893df1c250106a518465008206ac1f293e106020c0c17f90811542391a0d5c46500fe06ac04e420199b2192c66b4071952a085c5324041a946119403f809d040221541fe83ff144a001c23c8041210204a47648ec328420494247849325aa030c9b38e7d06ce45540c0810903fe5344038447980fe02741008855177a10241058cdd19a2116c604446580fe52d4a51809d1f2e0f0485d8dc507de1024229c42d041e10c65da8863175510b669f8c1b08b634c2202ca9f041e298a1f7c5151dce447423c43718082049408c83e486df2d6404e436d85420a548ad434d841e1fc21a4ce6d02510d0687a82f71f490b3600894b924bd0b1609789bc80e3273c03889d284ab11b428d421384aa084c1628427086228ea162c8cd04ab0fbc12a842f086622fa12ac3ef117a111c51b4213947e1fdc21e8a38824f084c65f40778c0a0272028c2cf1cd9007e03b880b0e56007c0288335106501460938255059a0c740cc819f058a11fc1a086cd1d3201447504341803e20ca162c507063a06640cf85330f361d544f58356803f007c37787fa803f0ccc0cf8199024e0954166831d058a007c41942c58a3a3a6c1ab80518cc20b3c5fe401f82be0954166831d003e0b140938199033e0d04940881724fa0354167805106ad0b3600f8127224a20b416688330692201a166c321224a0cc416642dd9b923b84a7d42cd9072141c9cc42c584be208a12ac01f1059081e6298c6b0526324200fc207024e14b403b8199003e003c0cf8125031a0d8a103c19d033e056436a831b068e201a093c127103d051634d819b033e0d3409d82cc824f06640cf800f003e04940039410818b21fc40c4087833a06649548b63013901de03b832900fe02740cc819b010e03140a2879710c215842a8867b024e21720a2c07f013a093c42540c5818a01da093c19d0332199469f820b19b90316003812f103d021e03f855d0aa2184a03bc07f013a06740cc926e80eb15247ca40518e9a1d4c0768ec1288a05a2010c011033a23e200ec12f12d9005e1f386168023004403b84048023051400b80210aee3e64008811d0776004448287fc8023004409380208023))) (q (q (ReplayFast.packedGroup 6 0x271416a84b70d0e15149a48f270d520d5c4d986d515990046225896d0f7609944e388230d260ba400889c51d32174c3308e6d136500461748693041223943df84510a2e131423a91890ce6445c09087631c9e1b148bb8097026e045c5a98f89002224ac56f852b0ed51efe47289b302520b74091892b068e309a3ddc0f10055082616988e48133082404c47b9841238c2166c20928a90276166809c80f3082403c47b5a2ba0272326c64d01390b2e165809c8c6f18dc04e46338c660272046c08d013901fe03f809c86f708241bd45e78bce02723d8c2090f691ebe10491ba8f570824a5a47a984123fda3d1c20926b117662ec809c80cf019c04e45c78b8e02722e2c5c501391bee10486fa825b0824096479784123c023cac2091a451e2e1048b388f0b08245b447818412325a3bbc209149d1dce10494688ecb08249da40c38412030a3afc2091d891d4e10491ca8c6b082431a456b8ad602723a1c2091bad1cae1048eea8e5308249e5472784124282392c2091c851c7e104901c8e3b082472b470b8412457a383c20920e51c0610491968abf157c04e46ef841241da375c2090f091b9e10488fc8db3082482046d384124ada35bc209218d15262a4809c8d6b082491446b18412471a357c20923a51a961048fe08d3b08245854689841245320a6c209029919fe10487ba8cf30824589461984123b4230bc2091c150f5e1eb809c8bf717ec04e45f98bf20272115c22b013908b6116809c834f069c04e41b3841206ca117c22f013908a6114809c86570cac04e421f843e0272113c22701390896112809c8443088404e421d843a0272102c205013906be10481ae8beb17d404e46078c0e0272309c2090c2d183e104861881930824064460d8c1a0272305c60b013906a60d4809c8c03180404e423184620272244c2090c250cbe104832e817302e404e40bd817a0272101c20301390d16307809c868704ec52143258ce646242bd8e5084cb09944dd88ad11ca0c944e38345138a0d0c9ce8488868b1324003851327f61d5c31f892b131e2674137912113650c9600b897e84cb22b400b89bb04ca060c4e188e5156e25fa132c9bb002e270c0da82648183030404e4265a73a24aa00bc9bb138e099433c88e5030a2714366807f013a0c947ba801713660d144ce46798562271c132892b138a1b3403f809d064a005c4ce88e502663dd44d986791ef2270a33cc8e5097e347434382db1cbe1ee4a7f906484cb0ac445682651a4225b2132c07f013a09944a140999fee42048a48515013119d62139221090a3ef2338c5a50d89197654f820d04162a2232dc07f013a0ca4054845b810245a20d8cb8503621e941078c1308b6346a0d8c2190361031e03f94a3023a031a1c3d00522c900460088386899b0044266464d8022245a165c011059518de0088c188c670044427461580223732071c01101c518160088c488bdb004438545e7802222da0cbc011032d02de00880b68bb7004478c45d980224f4a033c01100cd175e00886748bab004451545c7802247522e2c01121b511c600884708b77004495e45a580223b722d1c0110dd516360088a2c8aef004490b456b8022497a2b1c0111e9d036600880d88abf004489a455b80223bca2abc01126c9154e00892e48a9f004499d454980224aca09ec0110279138e0088e2e895f004483744ad8022415a250c0110da5126e0088670891f0044786446980223b4a232c0111bdd11860088df087af00446e543a98022158a011c01100450b66008851508a24cda158c2d928be0ea48a8800706760ac21d4c2d919be215ca2f82d9075e0ea416789450812061c70383d7128d11164c88f6d13250f5e2858c86875301fc127809c86df142c970436da1562c421a4c20d15e90bf603f836e85a301fc8b4809c84e70c9418f898284ab0f5c1688900849b0eac2ea40fd84aa03f4262824c81fb09cc07e8041065e08ac9ed424d802209cc2bc8255003e19b412685df1492158a126c0fd00820cbc115824d05f90d062288e2308d24a8a17ecc1f04aa114407e8041065e08ac93e830106060bf47738e2315622a5414e8a7285fb010412a82730cda15e422880fd065e08ac112822f253618442f182fd27da138c1b6927d000e0d240c9834086db001c93e83010cc20d241b686b1088a0ea41a0c3411d5239221d4c107075111166e88f2f1c910ea600f8007009a534422284a502fe037c03083a91ec646342ed8940888b0044254819702de37a21b6c6c7094e1a4c267817f08ca041c960896b0b8e251a1a4c18d231d0bf602080fd065e08ac93e830104e609542288469254614ac1b642fb85f61f6461942fb97e22fcc1428bee84e703f4020832f04564f8212ac0fd00820cbc11593e124fa06f62bc93c081fb03f409441258a52376417d913081fb004409284c501fa0104197822b044a007c36081550eee1b1c24f86931dba370c2ef846104e5049607e8041065e08ac0de927f25260f946e18f1d024a152c8c84125824a4a246bd89c50cca270a092c3e504f60494079803b03fe080647988f713c506f6008804101fa0cbc1158225003e145410090db223a0f9417b8dc304f609540dc81bd0b2e3b240929165009253444a1844527fe23cc59d891084ab30c488c420180820cbc2fd822b045e155436e83490fde0104197822f0456) (ReplayFast.packedGroup 6 0x144112822b00fe05fc8448011005603142bc86370c920d041818cda8683177c31c863d23220e947c3430398860a446af403380660a446898b911aba02545bf8e7882ff1bc406240fd85ee001c03f877d03260fbc29580fd0d521bc42bc811b037a0c04704817f06063fc435c810701be0d0400883d327fe18f43e146a980a2089411586df046a1aa23ddcb7f1b811aa665486a918351df61f7805101fa08ac2f486aa8d530aa469f45e982360c0417b817887df014407e822b000e01fc0c68a8106c62fe462982a919221bc42bc81bd0cb20c0470483030d720d041f786a8899b0abc389446d85ee2f2a028c0fd044a01fc028823700a211b4349813b01fa0ba4094852b0bd208941a38bca88db014403f822501fa08dc726801104be260403f8051044a03f411b8e4d130a1a1c003897d002214ac0948451059e007c18e81471df2260c4ba86f10de6182c2a484c3068644642f34237800e0634631818d046608d462e82b50ff1055611a8c62824b246400e893680a303f400f807f02520bc417684c500a21bc41a2860b0bf246242d28049201a1afa028c0fd025201fc17884c5024a401400f800700a213ac08b84e302b24abc01d818d02a9049609490af1b86446428a927e80a301fc07e82ed039204a4228845905e20894115801f000e049411b818d032614ac7f8801100a215e4237846d1c2a0f9c26687bb1d7605843128cda80a33fc4112822b045e01440864197832e40cc1498d13049633aa028c0110a56001c0b980df06362f3427484f90bc206bc57f8050846f08ac0aa8206832f357c1498dbc82ab01fc07e82f1044a08ac11786b90f810496094807f01fa0bc4262845105da1d8c802822b003e001c01d81f50046055408a81250326401c5408207165e15e423685c51c29049607e807f05da0bc4003831d010604940c68ff1046d0496115820701fa01fc17680830ec6401400f803b004604540f481f502520bc42628451000e15e4359846f08da1df40928ff11f6a065c00880df1c2e4ffc3e1c1af1b69049603f80fd05e21acc17681c9098a1164115834f18a6321409283e702c11df6112801f06361194a5f85950ef91f066318af116c2314c64680fb13c903f619580fc8f7f195488e47bb9a6208e46d74783954e2a541498aca8ed70a146b9474f8cb24fb23a6c00703191c060c7870080a7007c247870300a6412a397c46506351c068808c8e8dcf0ad417645d19a5e46bc69b40c5818a32d42e88d608dbf36ac66682a9186d1aae3558c528d530bdc2bc91911bba4a34008463799ae30fc1488d588c57335c6db82a9187d17461548c228a9f10ec21789968a63344c1498d3e88e729d410b8a5482cb1d343a780ed1d623a4c7538164803b0074239852f84a20caa239c4730a6214bc470453188e6372416e879111d2235c2d885d31e3a2c8a239c00712d6057c003831d1e3a277441788e313620b4c8fd8a9c803b0ccc2988473003a153c003801d11c5153e2a78007137a3c7491b454f803e001c2f88f1d137e0c7496384d5000e28cc4e04531803a21aa239c01d000e25ac003801d11c63c74003831d138211cc4fe401d803a14be199852e803b289c00e831d0786239c474801f065617c4373401da5f2239c46b8f1d11ae1a4c18e801d11d514be18e84b902660b4c84e44d19a1232741498cea88e30cac4df444d87363eaa1ebcfad20421742135c7011a59039e4bc825f135101be037896081771b7c3b240a781760044053861d1d761892053c0bb0022029c073825f1309039e05d801129ba029c1eb819901ce25f4135863d12f210bc6da426b81be133498e40e788e202ec0538199089a0044073878f0a0e14bc9bd88db25fe450c13589090c6e239a226d4dd089a0042238c3d70176029c2388982899b18f42a58c691f0e0e943dc85c487af53741eb80bb08e3097c00843d7814e25f405d801107ae029c1f38985099a136c3658159068a2b5ca4b868912f2072421790bb0da61b64006803d09a230444bd84710e5e34541d58093175d13460ac86f128960c5c1a38e48899b029c05d8199068a525c34490bb00223b1c4bc84cd085e26048c48897025230fa266c4b7130a004460289791fce10bc3e987d50ee23b0483a853112f613442a7840712e912ce55a83dd8432298a1ebc3450a321bbca4b8ab8814f029c05d863d030200443128c8e82ef10042be83dd0911029e0c080bb01be0f6c7c38783096604d405383d7094a05da238c97b12fa25e44ba8c0522f641d20d7c1af134e10ac4c641af888210bc4c440bb8176181a0abc5a50ae902ee354818108e218ac0cc84cd035d029e05d8157014d1aa62388f2f04a2258211bc96b046e25c497f85070d231e44749939912e5133608780bb099918ae021803d0219133609a862a835f15f40d7860688e3181c2be8471007a06ca238c0db099a035c30385f30e32180c354847107f21a42354c0d70c0e17cc38c860307fe1a460898181065e0f7a238c52b21c60f5e0cc802308e20f5a266c6070afa06cc27c84e900860f5e025840085b3497463f426597222d5414a8bb484130dec6fd4137942a183a04bc5150bfe0f6c3c191870a4e119416c84cd265101462629130803b3a6c28e83370cc201441ab40178d1a1a441eb40118022007400b401192fe271c19a87bb04ca271c00889c310b2)) (q (ReplayFast.packedGroup 6 0x33645b88cd719a203fc1d980310ace05c2058c5290a4e2a44542402780c6089403f80b10496009a058c063005a0144112822b003e115454f856b0b2e2a3a013c063006608bc11580510bea181c300802d0162009c112813e804f007c32785970b7619045b88bcd19ba336407f8565004e07a48e24027880633643218afb004e0ee40b88cd108c644a47c4417187d60c4a058c2cf00c600b4019812100a2181c03b822b045e0c7403f86610d9205c415580ad05de1d240f587c707a62dc466c8afb19a21b9466b83b907d628ba04ec02d044a08ac09f4095891e4f72031c02d044a08ac64e8233195100b6115809d0b3e025403181fb00fe02c417a86a1005a0144321822f09a207349134063812a02c4016809d00660144321822f003e01fc0cb8063032a0bc415e81b901f906560e485690d420ba40e3858503b616ac3d0873b233a0652031c6010bea007c03f806500c624540dd81b70ad60bc482284ef02ad065e019900500a201fc05882f50dce1a8404a809d0c8608948db81c30b0a076c5804095812a02c4019803b225e065c0168225046614c20cbc02d0456134204ac095032d06962958342832f00b41179226832b2b541498ad2815b07a41774095813a0764078802d0ad20894017919d0e7e1c8c05680950a6102c611583e5005b072c058803300a2181c364809d0ad201dc3218225045e00b40ca858520a2165c35085ab0f421cec8ce8b8104722ea20cac051005a072c05880330c0e1b24833809d0b3e17d4112822b045e06540e081bf032e34c45d58dad03d2025407f83911661065611c8d30805b072c0588051013a15a40ca8077044a0dac0d287410e9600b42c38e2723621a841db9051223a194c38785dd162a344c8e2828503d23462016c0b1034a1cfc3ae81cb00a200cc30386c920ce02742cf85f500ee08ac11781d70d42414433e81c108b206fc740802d076607520ebc0b1034a1d043a581cb00a200cc30386c920ce02742b4859f0bea190c115822f0b5616bc2c283b7076607040df81d5832e07a459a41c18a52149c3208ac6837f070c0e081bf064e08da0e5c051039602c401986070d9208bc0cb41cb80a2072c03b8601209601fc17882250605072e019809d045e089402886070d9202c40ea8569039507562b487a10e7606948ce8b7704662e020e5c6a100a2190c00f85ab0b0a0fd42b5411799ee07345d340b183b20276019805100ee0894115807f0162072c08b81c903ae419c1bc8a4d046e027465c81d51639027603b801f007647142aa9051234602721bcc24b02e20bba0ebc1c906f20fbc1498d43154a2a8c17781d7074a2c621f7c1c91582369c56181d705de2cdc1d2c03b00b2468c17a41178162072c08b83a5052636ea1d2c0b1039635721bcc285053e356a08bc0b1039600cc0288607045e1b2408b83a5050a0de21d2cd6d172a0d046b843799aae2e341a08d52857701dc00f85c70f7d08de00f806300b207fc0df8e65221e19542b541bf802a0024233812a822f419c05881cb0066014403b8225003e01fc0df824b022e019403181bb0ad6195425481718d76119c33e411780fe0894058824b20ce045c24984a7057a444a08bc0b100a2180403b811702e2071c82885971a9905c600f82b50aed045e03f82250162072c125906700a201dc11b8117239e0ad40e390510b361aec2548171191908de0288601044a007c23285971a7236e208bc22520c601fc11280b1049600cc028906700ee0c6c08b8237038e41442cd86bb23e1092e295852909de13c48e7831a837f419c028807700fe0e9412581c3037e1554828859b05760de49cf43a58926127c177424b80c60194028860100ee092c9cf867b06f32b142ba424b80be15540e082b5044a2f420e5c051003e16442b5807f039607240e091c5111a523ca6241cb80a2007c2c8856b08aa08ac03f81cb07ca1e0c0f582ef0d7a0bd20e5c07f00a200cc303822f0d92065c35c81eb05e9065e1d2876b1ab102c601980510c0e0894117824b0162193c0e581970d920de41d2c3a5050a2e441a08d54874b35bc1a08b9886f3014403b807f0c02089435c904b05e20c0e11b8159068e0c6a0e5c22b00fe072c0ea84d10392523c67840b1849600cc0288607044a08ac117801f00fe0c0c54c8a9b19d22de46708293050a00bc07f80951a0233b43648cf90ade0fac1a080b103921e24390875b05ea0bb41bc85c70d761f341d591648607092c01980510c02181c11281cb06060d041198d0f052617421a0c0ff07d6069439f872300050c0e1178bb084970c0c67f80510c9e08946da824b1a690c0e6818225046634ca070c5691b821d043a585ab0b5e16241d98b7680670e940198ff1068100ce181805100ee0fbc9cf86570aaa0e9435083411f4a17d43218225045608bc03f815906360d1c93e86b90c6e197c0788033195208e466d864101c204e231bcc0918362d546208095005e073473c8c0d0e7e49543918ae501f602b21f7c051074a007c181866d0ad616cc03f822b0c0e0d0426283ef013a0bb431b86508cbf001c0c983628c6f1654317863712ca001c4b58b4b087a108c96588a687df14ac09d834714410e961a0830300a2180403b8225045601fc825815906360d1c178927c868308ac1b1800700fe0632181c22b018903f6300856b08ca197a028c0fd07de) (q (ReplayFast.packedGroup 6 0x28cc4734151826612fc2458f5a8067024c30e8f3b09ce019c1cf8f991ef24aec35083a702a602ec1a887670a4a190c0a890830b960d3c20f8221215600ca0a8c1cd126223ac0a889cc839b129424884a3092e443c98f86cd0dfa1f5439b825711a624ec49f891912720dd49be823d19f5072e49892f91395019e20c84e700ce14ea0dfce9f11a103b6076892c80cf130426384ab092a124c20c84e71e76107431783e31bca054c05d8767000e3c6c27d84f906a206240e181bf016e019a0e1c333066a24c2033c33100cd052647588d111d2239c46d88e111ba51bc0a4406786a20d3c95d94ef00ce2f9c6b7823d239e33ea033d4eb118628d40338257038333d449f406782660c2430e819d0c02019c2c6811f0cc2048423d8e8509be26e468f89b4837f0d446c08be306aa08f46b58cf705ea07a40ddd0ab0219054e7a9809309221e1475940bb817601e67a98e07091a124403c84190dde01da03cc5130a4a05ac03c8eb2817702ec7cc90270ece097444a88b3220622a205dc0bb1e76139c7cc8f79204e1d9c4e688b111d226dc4d0833502a6377c22f899282a73de44d08fad11d2409c4588f9902e606ec4c988c300da10e40a941bb9e76139c7cc8f79208e17247b086a50c0102ee05d9027032f097445740bb832e1d9c813825d112a02ec4594197a04e097445840e181c223420cad4f11345058e22289948283058c10c8c4c824b2e6c6be8cc1068235fa08bc8b1115e22cc1b788a88127107420d8491211500962718318801319fc2c086eb0ee600f437893b7004a050485f86570012045c52380930375045e3788141217e15643a986f1028242fc08b83e70599045e0ca870b0b96190c00486f1028242fc32b80250b024edc35081c9292e1dcc33f81170e2a29ac5a7820f0126305208bc0090de2050485f8657004a16049db87730cfe065c536809280131bc40a090bf0ab21d4c3788141217e0b343858125059e06542e58643292e1bc40a094a1217e0a1c08b8657004a1a840e487730b020f9c0e1820f03820c140048449150d045e08b8141832a525c33f91f709d6002208bc0250b021bc49db86eb007a1dcca5090bf14962b4c32b820f160e024e182800909fd009637881950d42049438581c90dd600f4012800b292e1dcc33f858109ce1d3c3938117059a172c1f381bf050e024c59a8b19162e2b4c2d4820f16361a745834093850e050432183e70386083c07d81c10e52072c6a98d5717ae0ed404941cb8e2a43941dc8d5083872e3438a8b8a8383343c38a8d0c837f1c2c375803d032a19fca4b81170b961bc42738727059a0f9c32186a10392002c3b986510d3a065c0dd8715182a083c5a741bb95c2083c5674197982e083c5a8417b82f62d0c59a4195824a0b3c375867f0de24a0c33e832f0e3e0e2c0b8833b253105c64b7815585b6235a09fc96d1e3a0042098cb91050e2d52004c67f292e045c375803d00121c2c0aa813e824b1bc4098812502aa1c9c166865720ce525c0b88f2b0b0219fc3a786eb007a002c0048773029a0c6c003835b032a0d1c178944c82e3419c09886f1024a05543938657059a3cac2ac85550cfe525c08b86eb007a002c00487730e16001c2e581710ca219047f88195832203bc086417b968628c20b8c5cb06be194434e944c82ab19fca4b81170de21c2c00384e9065e0d6c0aa871f106e146c18d88ff0c2d055633f9497022e13a437886eb00161c2c28a94a10cfa0c6c2e5869d0ca1049633f9497022e1bac01e80090e1604fc09241178de2045c30987ab1dce4e7a09fc6f1027e145433e832f0b960bac90086510ec20d9a09fc6f10e3e1c94166837b24024e7c47f81c6824b1bc4098867f065e1bac39386570b02525c3a7800b029a049418d4131a92e1dcc27584fb0de21c9c20082cc824b0d64a2641178de24a5c3a940f383de524a076c6f701c324bc49880bb866a21b204cc09928e902de16a82d311cd0276079820080bb0c1405d40538356014a028c0ed0f1e1cd43b8927b08fa3eaa016cb8318e9009e120823517a5004e03f800700260634016822502aa1fe2009c09d005a004c01380510c0201dc115801f000e01fc2bb805d016e09f4797856b037221e40fd40b790d60c744b8850711ae1a449bd405d80fe014403b8027005a001c180809d002608ac75484cf02f643d4037813100ba0a042aa81c703f601a44b5897111ae12e4396937a813b004c013822b00fe027438982ed108a24d204ec07f00a2181c013801f0c0200b42bb809d002608ac0038ea91e5e033405880df020e02dc3c482af29a102de49d89411292284449e40b1800e064a04ec07f024a095c03f8051003e18040168577130a01fc0288077003e180401685770c0e001c18e81f7130625f44bb883929b1018e0e680e08067333408b8da48063338c11f8d3a805b0bdc013401380a2009c00f802d0ad601fc11782250c9e007c00382f7060209f45e58aab038e38b408687010012004c05b402d804e08942c8846c804f014430085f5003e018c018848f004e193c2c884690e05009e018822b00a201dc01386010bea00b4019405396ca0a245b7403380a60f92016c03104560894028802d00c6009c05880330c02007c2dd9067046e3c747d1403180a2018c04e85970c9e08bc1158643005a17d432084030066181c01383e50d92) (ReplayFast.packedGroup 6 0x4d84243938c847f0cdc8534237a5fe51942408fca84631414a1440d19f320342117c4291e524652115cf2f10f23aa20edc1db1311089600f8670840b1b5416441f7838607da100d29f02c5003e2a6800e828b051433c41ad835a0ac20ebc71d0025075638c807e833f067c32c83a8839b1b3c81b90350d1e3d0a0e5c60b0bcd065689285d882cb1894008400f801e17520b1c3df0461034e12e806681a3058c06980d10d9a2694a6488de81a7001c072806701a20d44078902103120cd49048173068e22244b240d1a0423d3403380e51342058c4d6842701a2034c19a8da281a705cc0698bea81a326b407880d1125d058e810806701e20d440c4875709ce377c01984eb09d240840038173062d019e0b180671e7a22c43668f991152532444a416380ce059479e8f99136e0d4426c892f11d203944d081630066132429d86f7000e4454092834f055a15fc137899282cb019c26c8f990d9a059446894c9124d05961a880670992136429d84e702c6461c01986f7000e05943f98251222a04941a7827d0ad5059603384c90a76140451941638dee13640e18f3d099203940b18165032a1b340df8967202e095c49e41bf81aa189c2064195934223a44d6899301aa06fa0b2c1630dee13640e184c91e7a3e6407280070b9215fc167819502ca23a44d689b701aa189c0b387331dbe53ea0b2c3510d9a0c8c6c083571fbe49340b241958b9219442fa86410b2a2c0c31d416389b23cf47cc88d1124e440c49740678dee039400381cb039a3e640ea80670a82060c81384eb0a8612546a2817906624aec0eb905311861b3437b819502c648c40edc3751349075e0c18c84832b06544cc406780ce23420eacf9901ca3d444688923125a249c34390b8839b039445288af0d0e2b420e5c1cb22461a1c19b86f701ca3e6446e88e1016e3ccca778f4d11b5072e072899f1f32239c4da8509039626447a68a331391072e4738f99136a0394137899e837f4dac9be412589d2092208fc5510aba183a072c1251ef2047c457811f01ca06fc09281cb114216b496741cb823e049430188b0823f039428886031f06260c0e681cb037e07542888f8301ca075c4bd811f03b63df44ba41db8266198c285844f02be12fc0fb8feb06ba48e41d6921c83af072c0ea81bf026614447c186cd01ca202c04b8bd483ab14447c180e503aa25eca6d891e83ab14447c180e50c0607544ec9471140d07560e685111f06072c072891f03063b9424a84cf06620dba0e6cf7901ca14447c189808397049408f88b301ca047c2888f83130906fe30381bf04a223620dfc12529da2252069c0d3135904963038125037e2aca0e0c27b05e106fe0c290ca82a70ce4313840b0dfd04960788253219601fc0c4411f823e18fc24985111ee24024432411f8a223e0c50e80e584a2181a03ccf1d12690186076807901ca3e64019811f1ef204a40928bc5073e30fc450806112ed04960768079023e3eb479d84e709ca1324292819d0f0210640b785c70951047e07680e51f3200cc08f40e580fe0614072411f825219f450d8bc5188903b6076851110ca0f6c03f863f09221e02076c03301c206247d6861b10ea03b445040fd89ce4c8a076c0ed013e23d433e8a1b14a103b656c90e12839039637787810922150a070c00700fe1bbc3c08491074e3d4c5ff841b0bd651d430780bb8afa45a2030c43912e900ce019809f017603f407080e500c23fb438c931706a223d411080ed27e2139c43240ed86a21d9c72980ec81fb00cc04f814d0c0d038609280e102a63e6476c90ab0ece02ec0e18033019a06740df810700ee03f479d85b309ce13ac1108e530ad6105c2528129009a036413f811e81fb3b6485580bb0ece070429d84e7230e1dd42e1822103860d440ce81cb05960d3c184888d0caa03f20e0c767017642ac0e1819d092608840e5830901fb070c12b81c10b6e03f20e5cda3174e367c6668257068106fe3b380071f5a381c0df41258e5200ca070cf990066027c0a6822101c2054c85580bb0066027c0ce81cd024a150a07ec67d01f906fe1a881cb037e12fc25e8990824b001c03b83510ece149408381251e76171c32884e509d213ac35f8415095251dc0de804d027a2972092c077020e070c066835104ae07040ff81fb059e473ca77812500ce04cc9be873302c63b7c25e814b03aa36741dc8d9a82c7058c4c541d58642230a0e0c94511a60b840e041cd800e42ac019807701c2054c3b380bb03860334292848d095613240e581070a7219442098fd7199a368c5d392230682367a0e5c351022606fc03480670266376c0b4899f132226d439983751dbe31dc1aa814a81c3054c019872901c2130495d40e182a6381401987670176070c0ce859d20aa01dc102803f0c024aec8bc850f1ca23cec070841109f613e41a880070a4a0aec88f84a920d2297416082b703f623dc60e40e18c02155c0a780e1139207344e540e181c249244e6899309ae23a20a9c03302a6041c81041538ece48fc729946c81db07ec1c9406781da24c2019c25102a602ec3b381c30066019c0a4c1cb1399019e3b380bb038600cc033839f0736054c290860703aa1a1c7cc80930c3a2c3c3e787d10faa16c439b8149125e248c4938f13124105267cc8151029107563b380bb038600cc0a989c90c0e07364cf850d125a))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa444c801d1141045e00388aa817702ec0258117092e12343cf913f03de0f5208bc0bb0f3e02ec0a08147022e1b8405d804b08a240bc2c1819908aa115c24681810c0e17ec2e28681095e0bcc095813114362b045568abd0c96242a0c0c0bb08a20e6425941478176525c03f41178176045c0a0d4970025045e22880bb0b06115408b81410d0202ec2288345205d045e05d804b022e44fc05d8117227a07bc3cf41178176525c24b848d030202ec228902f09321b1403f83450442061408b81471392520c53e41858f3e02ea0c0c0bb08a240bc0cc8455292e1e7c2fd84ae828f0624864818c8283525c05d4131816e2aa40988a6f05322ab2098c29b054e29a208bc4f709ea115422b831706320d1c14040e184b6112a063d31b12f502ee24b848d07a2125c2469403079d02ae0c587c48147445479d40818876111c452405380fe02ec02980e1000e02ac09781410652028c1ad835f29460c7400f80810afa04742bb9485028e25ca029c053018e01fc42a814101c20d6c02980bb030a01fc1668131223a184c1bd8181003e15f40d986d3292e11942bb9155022e44cc204820f0859045e00684eb06360a040978116830b01fc1948219000104c6029807f02620ca413741318282014c063807f0c260b241af8855023b1a24004901e8157266c05588aa8177050406380e106be2e64040807f017603840d9800d02820d7c0c2811d0012407c19482cd1b8a001c02980c702621a8c0c382c50501061e1a687f1050e2e3a098c08100fe02ec07081b3001a061419482cd1b8a031c0f38187050204c20c3c14101c20d7c0c2811d00fe0204004901f01760ca430794971b8a0d6c00380c7025e30c41618477060211fc28d8a5f14c2384a070c0e100fd061603f86890101047603f94a301c3014c0d840bb8afa020602980c710aa01fa029c141018e01fc2f2811d01020384307857d01760d7c17f805303562d9a05dc0bb00fd038619480e1067a0d84063807f030a0ebc22d4185a69e02062f2807f0af2183c376883701c20cf40a08181030a0d840c3808104120b94006911b2759061e41b8212823b179403f811d0c1e15f40a080c704d2179403f811d0c1e15e42be80c703ad0476070807f06520cf4295865b22c2114428b87b081c317940ce814100fe04740c380e104ce521413c86130d6e1ddc24d85a30cb509e608e80e10282061c03f8267290a179413c83030282061c00380c700fe183c2bc857b241a10244f686690147028c4d04279899217940ce807f0afa204c3078f4d0b4a0c9404083af0d8d099e08e82670a2601fc29280c714c61ec2070c0e100d645b2133c11d000e1794063807f0c1e15f42bc857b241a1024133882b0f49099e08e85e500fe183c2bc857b241a45240a6421595262a5427f418b842a295a08ec14103161794133807f17f6047430742678afa0504063807f04ce09a61af916884cf15e42be807f03af0cfc8b441d58f32046453d414183ae179403f81d50c1e15e42be814105fe081a0a0c1d700fe07542f2860f0afa031c0a041d580fe075c2f281d517f615e42bd82670a2e0e3c204426783ae075403f85e517f615e4778424f842a2daa0eac1d70bca0754194800b0bfa0824109c0c705a1082e105898708862292105c43d086a228a104c1b300fd075e0eb80c705f9075e063807f0db200f4089947e8363031c1ef41ad8a1a26fa063d0bb215601fc063926e834708541a440c7a176004c30c81b1018e0bfc41b8bfc818f06c4009861921764f84a518013018e0b340d886192176075c94b85790bc2177c75286d127da13ac0d1831b06b60bea0d1c013018e0b34a3a86190af2528c3cb81d7252e177c75286d127da13ac9cf84c50cc206c43c590bb04f20bdc140836704ce1a4c08486c7041227840d690bb0152004c0d18af703a22dd20d8c20b106e06c2105c35f0026186485d86aa83630d64a5180c700260b343cb861903ae4a5c2bc85e10bbe0b9c7528e490da20c6c27593ec835b178400381ad06b20c6c14082e5036106b60098007035a32ac88f8e490b9606c2104c2cf000e18643cb824f27c249f472481b1825e25020d6cd17041632f208bc00708f1015e02b808481d7084c53c40e180fe001c8b4807f035a51d2051c0ab116101ae051800706d2028c0358269056101ae03580a30c36001c1b2833101d609a407040eb84123c12070c6a1022d01ae0518eed01ca01fc07894750412028c30d800700d603840d8406b81464084078861b075e022c072807f059e03ac189806b124a03c40758ada80d703c4a3a806b0ada51cc59f431381e20e52104c0a30c360394350807f1c0e0b3493840a3830e039403f94750146001c8b48209075e0202182c5e50afa183a104c7a300fd06c60b1807f06a225ec81783af0e8606c2051c00706c206140c380e500fe0c1407680a50bca0534051925b061e0c4c30782090ae21942189c51308923d4a182c18701ca01fca3a800707bd0c0e289807f0a4a43bc3d842ef8bca0752164c07f04df09bc93742c1829a002c9eb42bd8af20ff43a742bba12a17242658e97007e3cdc301933e856f3e6426480e50b923a5c88490948557487c804424b8672092a13fc4231eed09be85d83de84a749bc38383de8497492c3c7914309aa134c4f7424981ca51d2028c3d908460ccc06a805102d2) (ReplayFast.packedGroup 6 0xec0f682f7174e01745c382ed055e091a01dc05d0111007602e801d007607b417a808980fe03cc42a403b803a0224178825b025638fc08a8129007604d43d3810311da0ae4935900684b70424058412b803a022417a81e900ba35043a683c88113017403f835f01e6015e9308c62803b017402b801d00fe0baca49885504b6186200ec057219a00ec158812b1c7e4014094801d022a131434786bf09520f1c044412b8516015c0f682ed0d261b5c9138b7128061cf400a812a83db01740f7828680af2df402b82eb025200740d0834b0501015e5be803b00ba007c02b807f06b20b9c42a90af0c320a549ef8129070e29641c4872e80af1aec3598b7d219a00ec02e82b103da015c084828683db433435d828b0d6600ec1548b61020638fc094813503d90ac6294801c85532a0402b42a1855e493a14ac46f02510a4688f8181278102d605a927d0302447a145c26301520a2602e828790aa004a131c03d0db2004a11dc1ef112502b6056820f04c9087668a80fb0861017602e8012842b00bc3dd41d78b7e1ae49e091f280e32b2c10a82a914e5017602e80710e49017602e8071a156075c038821d063a0bfc11d82890012098c0d88c4521f60a1c6b04289843a01c417f927c8477010417f811d24f9060600f818080e3087402985e5003e075c02080710bfe04a40c0c3e9098a06020ebc6f30de23bc2038c1d70da601c411d41d78da6087433e81d6843b0874094821d0da60d7c239823b80a6145422883070bca1d9210ec21d075e08ec131c053001252549eb421d85fe1a2410e423b85fe08761af8362811307d4044405d80ba0b0410e40c5831a029c0c9405d80260bfc3c180c5060e0cbc09484510a2e01720d5c5eb0c090686a30801c82472e445b8829116a902d693e93c127c1007605a801d003e0e1414a40b5824602d40d081ab05d225a4003896b21e214bc4b841ab834202d4003812902462fe40c9801d185a01bc169946b11c6238446d879d0f5a527405388dc834302d4091812903422f3c61641a1816a08ec18e8007034227044718941290e098c23841a1859e0c7475b8257066a252205ac1230252001c46c897b12fa3abc33081ab126e0b5c61680b50342078462041ab803a001c46c897d12c23abc5fc819305d251aca4e8975014e1eb44bb4123978a0a24091823b063a0a24091800713622f1498a896928d6262c19a877b279a1104a0581ab13650a260038bc5063a238c47088eb0ba623a414488d3240a238400388e3178a01bc150946b11b637ac12f88dd03560042144c263065508ee12b893e803b001c0c6823b025200745fc423b83da0a0411d828885030a04144c47505290a06003818d098a0ac48c482948477001c0c68af3008e0464635823b0dd6004a11dcc91051231d417481e318ba08ec99041ed800e063414a84c50ce6145c8c491190f3e081a0d5c60317c10686a2381ed025230d40d08c090356004a0d0c00712fa068406282810b96173c4bf8975088218aa140c93705da0abc61741ed851e0a940f681ab196a30248a5916683db25ec334898300ee0d144bb8f3d12fa1eb44ba85cf01c224da0a6c5510aba184204dcf3d013504b606981ec81472734069898281370b0c0039169013604b422c82c301ca001c0b18399059a4e7c051412d8586039400f8007059a0dec096857b075217940b18f99073104b607282cd0586001c0a6816301463e649cf40a385920394906812d000e0a2c3cc8281055a028a164c0e50f2d053607280350bca183c2bc920d12f6034c4dc409b81360532161c0e5058501ce03986c0858715f4344860f0b963b5a0d9c2c300fe001c16481b304a50b4633e84c9150d06ce161807f0366002c17742c980fe001c8b4807f000e3292162c5e509110b0e2be80530af6144403f800724de1bbc55c42b188de11ac88c820685371bcc7094295865e004a13cc5ff0aed050e0a18b351b360edc6d0414382862c941dc8d9c82870ed40a1426983de1eba133c66f0cee0ea212dc1291d920e1a12aca53043229da10dcaeb0cfa225446488771151084e0d381fa841312e425b88e6803b2f1400e88d10246249a0f3c63d1b6900c60188239046634120edc9290876248a05bc0b713020b6c46c41c584be2712095c047227e138409541bf80ce22ca0d8c4090cd2199c4e441ab83e21caa0c5c35f0081061e27f8215055229c202ec2f905fe01720c2c97f12ee10944bc4181a9720ea20a3cddd0e0a177c2474141867206fa042ccd704362eba02dc03d01160214263805a8263123c3814125916204bc45940b58a060712059d04b063502b66898c1b052a34fa055c0ab04321f1201ac4c9006a18fc79e86e880c71dc420740359cfe05040988ff1006a001c44a8f99031204a405a88a8806b3c747f88d4d0c52132400f81cd028203943b386430d1e1a8400385291f5a14ec7cc84e50252051c09281810392172c4f491830c1e42ac1108185016604340569109010600d40c38d8319e6330c0318d84830f4b5ca7580d503b50616083878c83033c747f882ed04aa40ec60e83ed23be50020a3c4c90e1a007c0e681bc828305042648f1d003e07344b841419cfe3c74190896082633fc473f80f11e0d04be1a8812f11320cdc97c88af113e174c74c88a90cc23ce41c9412f913e0d445714117822e227c09780070326)) (q (ReplayFast.packedGroup 6 0x7c02881cd0bae3c7435c94611a9a4a0401a8273037a0bb4094811d06c606a48d389f9023a09cc29486070a360df40144211831e0452028c2c30906014401a89bf006a0b0c1908051098a084433481250d76049c78e8906842300d45074051a5023fc436d82c30996131481a8e710c3a0cc4108829d2816266416493cd06420c7c03b89db00a228f2164c90f0a3e244a14ec2110586131401a8603053a0c844db4211858600d4108829d063e181a14ec07f0571084603f8e71066240d430e82c30996131401a801f042240dc95d80770252063418f829c84233c741088321141a282c28f8a088423140c9e68eb7059e137448182108587132c26284ab0d1e00d478e8ff10db6437c161807f05ae27fc16682c885af01fc50142cd80fe1b6c1668a171e5a275a166c07f11b201fc3348fa708522802164c07f140d0b0e03f868f27ba18b48018ff1006a007c03b818d0ac602fc184866a84e701fc13942c181f6384498e41af835e263c4d4842913750af618f83c284a30af412892f909620aec03b930a857b01fc1dd42bb80fe3a7403f82bb261e00440da8c2485770aec03f81b504ba22ca15dc07f1d39095608b805283670f740d941178582045a0d5d0b5069606ac05a411d80fe0d2c0c6407f823a02cc03f41478db6051a003c00704a90ae600392428567001c73d40ab800e02aa158c00705750096003802484a7001c12942af800e503a135c00704d5021e0038086840b001c10242a9800e0aca150c0070c990a7e0038632853b001c63e4195800e065214dc00707bd08060038200852b001c7b44291800e50d2145c00727e50a26003935a850f001c8924285800e4772140c00723c109be0038ba084db001c6534265800e44520b1c00702c50516003814484c7001c78f425b800e284a123c00708c108d60038cc68453001c6c6421f800e1bd210ec007173908460038d86841f001c63b4207800e362a0f6c0071b2107a60038d9683ab001c66141c1800e352a0dfc0071a9106ce0038ab48363001c18b41a1800e0c520cec0071b11062e0038d92830f001c6b14181800e33120bfc00718d9058600383188273001c1884135800e363a095c0071b29049e0038d64824b001c6cc4123800e2f7a08ec00700fe1b6400582ef04dd045e003826e822b001c63f40fb87b64e2a061c00718f102fe00382d8805b00b41a240b5800e34b2059c00719c902c605680b1076a083458a40b1841a34c2056c20d1a6901ae03581b3015a00d4457406b80d60214056c1bf114100060038000814f351c7d140a1824a22aa04cc6af043d022618280e50781021678e889e80e3001c1a882f1014101760038085173d014e00391688083001c22a865d033a17941d4403b800e0842016c00724dd009e00381c103a900760038c7a803709f48a840138266006a006c43f087a26ea004c6bb05e9001e0098009000e003400e818d004e01743698b58803b0034013801d00120cbc36a802d003e14ac0ac876302520e1468580b700760bc479780df221500ee02e8b991a321b4c093400d801200ec17b8301004e007419786d5005a017400f8405239221548aa829b1f861b642be800b001a051c5fd910b027207da01dc02700120cbc378803a804f00740048007004e3894295818d1501009e004832f0de242ec016805d02fe0bdc36f8041020a009a020c009065e42ec37886aa803b002419786d50a32007485d83f90de201040bf830100e2391c0c38ac880830074004832f0de242ec01680bf0daa420472093df0f06391a00ec289005a002419794971d8e007400f86f10db218242fb86d300760bdc302810d014e477a01dc05d015900261948053001242ec01d85ff0be6010404480b5030204a2020c03b0bfe002401690bb017e017408a835b06be02d404c8e4127be02ca01dc0092176062c08a400980ba215436c8009292e1b4c344949501861024020842d023a083c0d88bb4805b007402e802d007601fc42a86d90012525c3698053292a102410e8116807702c401d40f38b261a7a061c053292a0eba01dc02d003a2d8457880fb022d00b6016803b005a01fc0618e3f28ea0d7c19490bb016b4f8493e83ff057900ee03f90bb022900b60038193005a42ec02e8c63000e1aac8c783630bd20bdc3fc81a105420bc2016c007032600743b181291c821ea46df845904520f9c9798c53040e05842378c84803b007401d80b504c603cc12d8e41005903ce131801d24fa03cc00e805d1a320bdc11a8d6a81e7098c00e927d00ba03cc65482f7282903ce14e805d1836098c00e927d05ee08d461b40b580760074145805d170e2e6405a803d280608cc5bd81e524ea1b0404e40b5851600745cc8b71053a0a145aa86d7172100ee00e828b00ba007c03f803b14ca2e6405a8b71053e0a140298bb527d21bc4180911f037a17b402040b580fe00f436c403ba176007401d809986e24f8201dc05300fe007400f857920ce1bc402085f3016a0a441369367007602643d484fd260217b48a4403b82120d9a00ec03b1c36007403f808986be045200ec03b0112007470d80f302120d8a08ac05d00ad03ce17b803b0112042408181a117860bd40f493428113017404482f703420bd40f48bca811300ec0588e1b003a0d8a01dc01d051607b401d808916fa099417b81a105e90226145801d0246) (q (ReplayFast.packedGroup 6 0x40a00cc57d0165002e2f287190e52002c00c9110806700cc2be80b30c0100ce8138767006600f40e681af01a6018c0a441af8ca218740d741cd8db201da0d7cf990ece06bc26481cc845f039411081038412183a019c07f1f3203947b0910900d21d9c081810701262f1c04381630c3a177c1d4803308aa082430781af0b8e132436382cf0146084ca0b897a842701fc46c42098a4a01dc28987b0835f25ec007807f0282260c34386630a16065e366920f1ff9050603f8984820701d408e40fd8282040c084854301fa3c6a0a0cf9901ca3d84a2b40a180fe0284450412da92e02ca08dc4cb2649046608d8362822b145c339821e804731d408a8023052e314a011c1150532045400f8bf9200a1d8c023802302320a0c63540e390a601e201dc03b012f0f4c08e405385360f040294075991a32241d98c8480c70adc06980351f3226e407289a311d60474031902708be22ca031c0d3006a3e642648f530259003e109800f1356018c1208767035d018e1208213032e018c496800f1356037c797896e80c70efc03a89b5137a084c4e5819700c6082404b4063801e26ac413850500c5025e10983770a6501d64de82131b921e3c1df91ab1395018e04b899e801f003c20183bf13ee272c0a084df00c5003e007892d080627dc30e90b4801f003c4de892d0806209c07189c3085e079c6da80750355038e49680e30426003c4de89cb066a20ec4cf8259045e4e3c12842598a0e094630189c8845f1f5476089bd041214ca068c4b5085208bc97e8536801f084c496824101a2003c0d7c0d31395034610980d1139606bc4b742439f020472120c9c304be084a031c0d50282287c7ec84db0e6a1214031421380fe26020dacf7d023906be007875709d238ca0d1c3db028b411c08e402b908a01e2010c07f0369003e010876f0056003c4b5402b9ece0082007c00f004300ac977400f834609041a5823f0c3e1a8408e800f1d52430c17180df225625b42d08c8106a60072007c0210a5a0d2c143811d035e10d4220800f1339008603f8241047e187c2968295016a1a8408e824314b63cbc0a2829d045609ec06f80db004244ac6f98212848745fc3c987870f1e1db41a5828709761c2476682d50d0a1a5434c80cd01be041c77c86ad13522cd41d88fab0c2a2672120c52d00fe426211fcf1d00e301fc4b0402b9e3a08fc01582410486187c16a803500e1090e804807f1142090c12c8078848701fc1a58287035609ac0d4869b0d3200d412182f1251d090e1a5828703561a6401a85c325a90906804869b12d508fe11b81a386960a1c1358601035500ae0d1802b046f0d2c1438ddd215206ac06f80748057068c03f802a8347068c1a58295216a18c493182aa8347141c08e81a323024d143c7879b0eaa08dc30f832105c20d5c121876d08520904341423780fe1db421482370c3a1a0c0668f2f12c108de03f877f12c1068e1a58e8d1c9a259a0c9c16302fb15f430840e180fe0382071ce4d12dd003e03f834b02b21b6c56b94491092126422b84550e12038c00784ac81c3038403c412f86424f3208ed339025e068c08e817c825f068c09780d3131d04be12f81a2823b120c4c9812f13222634014811d132a0cd428393cd11b504be350812f02be4cf411b412f8326258c4908f67025e264a0c9c6a1032609744514237832626444c689951242092c45141939322064c11b807f0776248211bc0df1e5e258a0c9c98d1322262409789951326180c41d898682a703540a9418f86a6368a0bec25f131d04be097898d267a21644ca412f9f32236c2d6898a819f01fc0c94073819e04bc03986f7115e0af403b82ba80e704bc067815f00e6092c18f8345103a267a097c0cf02be1bdc039832104a22722067c07f02be063c067812f02fa1e3c11b826d1e7208fa136c3370cc23a6211bd24b116105f625a93b325fe22c2097c07f02be063c06784c5066e08dc0be878f025e3ce43308e991162264c95093e30b9e26b457c89a0825f0cdc37b812f04da264c105880f1146141c3e58447029e154c008426d825e13142e7826c825f0cdc09788b1254226b2097c337025e4a844b3426d873e0f3c4b8837f26f604bc9f188dc846f01fc0af818f019e08dc3c7817d82fa08fe925889e82fb01fc0af818f019e0cdc79c86611d3205f211bd3c71f6623a2067c0cf0f1e492c6058236819f01fc339833702be1bdc11f80cf1c9e4c8211fd3b3168a08de3ed85f11159033e37b88a3101e17c411f801080f309b44a082b900f2252419a82c912320b3444d924b103a092c067878f1276251411b8dc927660b0c4a342cd80fe09b44a082b900f2252416489190a3a1ffc166894305ae24fc46983bb128a17c49e7894685af0ae4164891904da01e44a4894106ee3722166c2c9123209b403c894912824e2446942c9926a01fc15c8079129209b44a08ea91e5e064c06680df020a24f4508893b018a058c394860704be250a161c939278624fa14ec07f05390ae603f893684db01fc49b80791292034c136429d85ea349a136c07f1286097c49b421180fe260a0d1c07f12e900ee01d826d0772068c15741cda80608ec54341bd80ce04b609689cc823b01fc4ba8321132501ce03f821080a301fc039402980a23534014864f207500a66a680510d1e3d0c03f803500523fc415c402980fe) (ReplayFast.packedGroup 6 0x1c3d8417981ce06cc0afc7b10535052e000821914a905266d983b71b5904be026842f00710206013843d00710036035800d133602044ce4121888610e44cd40e7816614640bc829b02da45b2056c0ad0269034e02186d88143141c097407392e20614039800f029224bc07380a104220cdc7f9868700d6034c4df800901ca26b491089a081a70524497821100e6003c0508ff3049601aa039c8e901ce3c744e6821101a626fc0a4892f00e60b744db4073842202840738f1d139a034c4df8149125e0cdc474813309724e140af807905d201cc1698b2b0702052c090827300d2279c116811282bf095c108414981423aa2073c1c5042102864b880a101ce060c108825d00d5039e4748089019e052479780df135a03344df80e7139a1dfc30e85351342181c11b40e78422039c41d89c50c0e2682050c92f0422057c044806101e2028403381859e3a27320bcd0bb016505b603b8117822e02ca0b5cc890c9632320adc1ff061601e20a7c58f0b161072015c1f90055008609f802103b50526139800082871ca414d41378a9e266c21289a6805b42ac016411589d2178425081368217043ca0e806a81ef042c07b806a820717bc02b40c38186083c1d9801c81fb0f4c157811c81b34a740b14085873e0472035c0d9010a01ac050c25f027d021604280a101fa021406c87db020604fc2f88603114a22cc455883b114e0ac495d820b107a36b2081c0fd0daa021406c88b31156040c44c94d713e204544544103819e3aa444f40fd801e021406c82d511661a1c45584b70daa0cd42a28f2720e222a43308517043d03d6263811c81e71d5c08e40ed886e0512073c42f193e1e3c7d940c5832e1434013407f80fe031205bc07f016d038e03f818481b301fc45040c980fe08aa055c07f29e9027603f809c814f01fc073406f80fe01ba051c07f03ed027e03f87f8813701fc8ac409380fe538a045c07f1789022603f818c80c701fc176406180fe062202dc07f0321015603f82f0809b01fc4bc403b80fe286201cc07f12f9009e03f8976803701fc17a401980fe247a005c07f069d0026004864f0032024c00d81731f321d9c013800b00ee1b542898f530e52124420b84fb00720a22005c07f0012193c00c801b0ece024c0b980271f3219f41a7888d0016007c2b8803b0b6e094c2b5403b80fe0024327801900361d9c0498173004e3e6433e834f111a51b42b8922505ea0274541800f00f2028c332832c801701fc00f864f0ae21794005830904420ea41f285b705e9009e03f801b0012193c00c809302e61d9c1a78f991e763cf427384e909d6105c14284a50d2613242d985cb0a4a026c0eb888d0ad5006e00f94770036009c004864f09ce105c1d391870a2613ac27280e528da3e6495d80930ae20a2c132860f215608bc04f804d053d009e004864f09ce105c1d38513003251b40498f99020e00ec7f181f303ea009c9f0403b8012193c0498019020e51b404540278b9607d40f98e0124f9006e004864f003251b404985710a7612447f6801b00aa041c04583cd1fc616dc0f993e1033e49f200dc07f0012193c29d8491082e13ec27c8fed091a3cec072946d1f324aec0498571050e06c40d090ab041208bc70080270036409c030401b90ca02ac06c40198a863c6c2488c648013006432880630012139c00d8033233e3e8c8db82b503fd006e004851309d613a427280190112018c328862f0bbe03942be822f11de0ea403f8f990ece00e41239027068e3efc035817b00de05cc7d6801b0435002603f80190112018c19886510bbe48fc08e80e51f324aec15787670a76123424884ab0076153402d822f019221941a786dd014e09f44468039254a053c27d815b059e002420c80d9034e0c7c5e288d908f6247a064c05b1e36018c00c80e5204e05cc035817b28ea08b2053c07f0ca214ec2488f1b01121d9c36e80a710ca00e427d815b083203643ac91a50536069a053c6dd0ece0394813817302da01ac053817a80b70064072923f1f324aec328853b0922022401d848d1e36018c2928033019242ac186830f242a043402d40c98ece03940b18759083213e427d80a780723cbc81380a68113066c0cc8032807718bc2ef803a80c7194431785df01ca006491f8f992576018c044853b09220a1c01dc56b07521e142be803a8113144c27584e900c61944317828504ca15ac04480b280c7006491f86510bbe153422a80630192099413190ab01da08bc13e810d207a00ca064c4eb09d211543b385250192385c07181790a7212a4346869701e60682071c49502de150a064c4eb09ce3f32031c6510bbe3c6c29d8491092a018c064910d083103262b0854d01ca2fb40b5855680c701fc29d84911e763c6c22a85610a9a039400c923f1f324aec08e81430ca218bc3b3852510ca070c4bd846500c613ec0ad841901b2041406481630272233c023827d0036114c81e87b501c5032622a854d0bbe08bc055d4770099018e90a81bb036100e603f8161036209f41a740338f1207ec03c4019803203f401c80e50c0209240848543019212448f740198066006402dc06102c5006600c860101ca3e647b0910900ee00cc0cc86510c5e15ac03f803d1f3201ac02d900b03de03d4168888d00dd0066072801900c600f432885df039a183a031c01901ca19442ef81630156)))) (q (q (ReplayFast.packedGroup 6 0xdc644801d001a01e409f815101de00f407c8075810601aa006c037001a00740b5807700f1017e78e896a806f00347d68c89006e04fc220825f007100de05f8607001a3eb46448121003a02fc03c86010b96040403a400d80be003409f8c89017e007403c860102a203fc629860701f20404642856f076a00dc578874503ea0aca080c04f017a01f207fcc8903e6069c5788101076a01ac64280c1009d017e006805f017e03be303813e8173009c210804c80bf003409f8c89003a01e405f860101f200f4035807d00ea020a01ecc8901f204fc05f8601003a01e43288227017a02e463180ff0466020c62e803d012e220402f903d010a3aa407740ff809e01d207cc10101f203fc5788a29178503ae004804c801b05ac644817f020602c46448e07026e190c007800d0ae2162c70e916f01d6020c06f811081d7111c219843f132e03ac4cd410382d615c4321810b232250dc2f18102821705ac64483e7003a01e405f8649191e162c08581af18a6221c64283fd029204e20d7c0bf03e608b409c41578af6055a0bfc649191d040e00780730206190c64481372536105c085808482732cb4035410b8c8615c48b741039912186c78d854309ce144424880f50b4210ac21b8c8d132e266420b86630b1632442b980ea81ef0ff40b1407d80d6020c03e804e817f02fc8558729021502660a8813e80b301e400ec1c9003a016404c806925e2074462b810117ba01aa04cc1c9013217bc07b4099803a040c04c940302c5040e04c805915d208cc573409981322bc402c81d118b9026604c80f780b242c204cc28d0039016600e8103003a16440e48e19003a03dc02c81c90132513a081c5910392471202cc1c9003a16448e292f2807b2b64088401da93600740e481af007a17bc2be8059020618d413480f680b30724110813926da05fa01ec059007a072494f41af803a07242668c4700b301640f08b2680b331640e88aec803b06bc62881c9003a17bc0d981df03ba2d7c576821900b2088463091b70472322a0d9c1c918a200742f78b5b0432088445c8c5e835f073c63881d318a905fe11680f7007a080200ec17f03be00720a5c14b027d06b628f82451fa9007e0ab801f023903c61ed80f0834b03d429e419f81ca04fa014c029027d066e08c81568227021420e40f1810a1062074c0f101d1016e078805a819f03c4067406181e20182035c11300d5043e087806a822304440354083810601aa03dc07b00d50306060806a820b0414035407d80fa01aa0c1c18300d5036e06d806a81bb037403540df81be01aa06bc0d700d502e605c806a817b02f40354109821201aa083c10700d5008628683f0801b008400640d18c4e03420bbc0b102ed014e00380528207040ca3e4147850e051a0cbc50504fd06461438604831b0c141104189800e0b120c2c505035905ee00387b882f3001c3af4171800e183a0b6c0070911047e003811e82bb0eac1cb411d87aa04720abc3cf0239054e1c1811c82a3173408e414b8b920472041c083023905261e5811c80f701ec08e413d8986047209dc3a3023904661d0811c822b132c08e410d8a460542075c00907ad039e8d9854681a70c8c00040bb82922cd2052c4f909f602940d840b1800e0d1204ec63d03d101de2e7811c80af0e742d0871080ab3df46da842b02390146a6e806a808b1b340b680728083001c759402382da04fa00bc141009a1a1c0a94011800e012c2c19171205e008c3398011227e066400b8e05003e0102011c04b002240bc702819900aa008c154820509e20574271813d2555008e0038220802300442c18e05205e0664003879f0b7a0a82008ce050b0640bc0cc80070542130c011801f0f3e07f40dc85990b2e05c47c6807725120042020c007098606647229119039500fe0bd802d821a01aa011c0070ce6005c362401fa9160f1401f80070c1645c488485f9005a45d400f80410d9219cc1338045004605c40284023898611440d2802301060274028c127197e0a8c61640459f32001c2fc801f04ce19cc261845100ee006c02a80830a920694022805b023238e2020c4c300ae010404180510035010600f80070082130c765801f000e01dc30585f900aa018c0418045281a055a02bc4c322320f92020c54900ee011471c91d7027900b68ba803f000e06642c1902f1c0a45c426183c50bf201dc016823b0082011402b81710a9238e409d80238046018430d402380b6008a02bc6730449011629284ed09de13c429391eb01d5010600380771f3200346b9402d800e08841168e05007e020c100400782960104003802d28e9010600380410e2e0952020c0d30535001e12a80410da204740038109215602c40004041808a01042dc85bd0b6a17bc01686b4808342ec01680450ae2010408a805721760a02020c0bb0081015e02b80e6822b01142b884a1033202ca073c0e70df50116003814b021205e436883fd073201142bd888122f212741d087950986039c08a86fa82f3001c0a58109000208341e9811d02f206140c483b5215634ca0c4d0ab1a5d06160848001041a0db20bcc109000208341e9811d02f20ecc1dc90ab161905e608490ab0b4d057e0af8219049d057e10e821703a9052e0a5852501ce14ec246815e8297001c044852b02f1015e02180b2800f001c85590bb00ad001e073814b28fa) (ReplayFast.packedGroup 6 0x1060118072807b3cd49864017802e235c00b80131e3a00f4020883b11d5010600b80411e5e037c46f4041802614b4044403d8016237400bc00b002614b4011807326f602243c78ff11d62005c4d183350d9a25948ca803c802f004c29680891fe2005c020803d802614b40448ff1004601cc79780df007a26ba020c02300e625cc01ec3350141005e009852d004601cc9bd878f0eda02247f883d9002e3f5420380cd1e5e189c4b94017802614b4011807326f61e3c3b68089022a052c00b804101a6038408e803d000204ec0e380328083020c01ac25700f1005e2968f2f01920334226811c8027005c02f81830082004c01a8f990161004e02f800f1f32017c03381830082004a033c01700be0104039818300ce029478e81551f32235c0058965001628d44b48133001201a47898779272a259a034c663097e04cc004896701aa4de44fd87310e6601a42d8878708ba1a9c1b9859f012d02964988f1d1239017e044896b00be3fc44e0802300e61b3447180171e5e037c4d3832123c9017e02f800f01b225ac00586d511c60564295899b1e5e0d1c06f80a5248a342c4d840d98016270400b88e3001e05d44cd8073030a2a3200bc0d90032038c01c800f047e002400b40e38072002c0048035004e028c0a0804d008a189c1ec80d502ce1cd439c87710fae4f1420740e18296025a06ec04d0c4e050206cc1830071004e0058073146a02c44bd821300260062005c0d90016067c077405b80b6003206cc26100150206040813e808b011409f40cb8c860932063c64322dd030e32180d88183190c0c940b1837a04fa057c64302f9029e695813e813f190c0a6409d8c86038204dc64301c5019e033813e812b190c86e4041808204fa047c643018d0236321929480ff190c2a540758c8650da037c6432535017632191a880ab190c93f40538c864a4a028c64323d9012e321916c807f18c409f403b8b9604fa01bc6430c7100ae174801d864201c2005c04b00a6002c01585111e3615ec00e863d02f6032c72982c10002041c019401d80160304015857b00a218fc7cc808f00fa03fc8c280748017012c029805d0bf6002c01b801d0c7a18e407d80df0146027a00ec053009600dc005813f003a028c03740378016012c06080530a22014420080a307b618f40b28da88017030404d804b00a604fc0058163005614942888fd707b618f40b28055014d00ae08580530096007431e8e1101be03ea00ec0530096007401580df263900ae09f8165007636d2005c0c100ba02c40398053003a00dc005809d021600ac0f980e080170304029808d006e37b402580b100e601440058161055a18fc7cc84c9119e04a401f405d8182014c073801c80a7012c060801d01ca181c096805300ba01fc0a1810e80a7030430380b305361ac4057404b8182021c02580eb04f1012e029834b00a6030c00e804b0a521b6c0ac826b0c1a388c228815c80970304061804b071a058c0c48094818703046f680870186058c2f2801d01ba1834247870501d70d2c02940c3806e030a046c4eb02ee0232061c0b500a5025630685fb0321014e06180530c1a02540a340538186030402940e7853603762f2803702f2040c02e40c381ca042a057c7290059025604a810a813b000409f80af01c20c8401c84411a6a02ec11981e519fd025606080530c1a17ec09f8087003a18fc01a848d001e168404a8163000202346f68223013a04c204ac01d027e00d400785a10c7e1234060851100a6025445d83db013b030c6d9842b014d025606080870c1a17ec04a4075a3be00b200ec07507f603cc04e86db013a030408b801d0c1a17ec0438130813b045c00e81a30c0e04fc058807302ca02740758db480eb00740d181170182181c09f860d0bf6021c6f681b5026205940f3806b84be04ba015c02d02e601aa00ec1170182181c00e851101ea00ac04d840109f60f6c07380c3033500ae00e80f5022e181c00080f700ea437431e80c31be600d401e802b0106006a03ac0c1022e0fdc0a9801d01ea090c2888607236618342fd808701e2021406e8107023a138c2c5855a803b045c0608607020203c406f801d011201d403c4101822e030c0708083012e00048de80f681d70c840974063855a018a061c58b21b9030608b80c080b3042402c40af8256192c09a405980b2030c041409b89ca13cc200403b8856110412f803a80bb01740af83b304dd022e328813e80fb1944075406f9b5219246d1404f9d5201c2001c623028100060018000807f003c33280b71856061c190808a80230404325864903d9000e2c1804b01fe18fca804001802201cc3cf81c90096160c077800107ce030401f81f30476013c6b981271aee2e64325832100061ef413b404f80de02dc08d80ae807f03bc00080c10b0606640358089035601fa000c79f01de00440258583033240bc027813d010600040a88651023a00f411685f5010a00fc03e8641013615da000c073027e00041908039004e10ec0c691911a6a08e46da4111836e06e427182cb048e0afc0ca40118162004200ec0890039042e044800c81d70b1c09f4081804e020421380ea820715ec0b64101833a191c10340ff81ea13040ae40f98b261654254852b236a249453340ef819e003205fc51301e50026004813e807b046408e40378afa0624110400d817e)) (q (ReplayFast.packedGroup 6 0x53c004401780321bdc06680a302d2375403440118066394c04f400d9f3201cc36686c312f5002e006804f0032002c03980430f9e16c430d8f4712f5002e37b800d009e028c37085130a7e002c34380690fa206943c380b700890036027801900ea00e2005c0730a7e003a002c23f02810006009800b00e6008400280950bc2045c000804b0afa0664006800b00aa01cc0168011008e4ae4332800f05d240146e180248023016c23b8e03092604f400780510036000c6dc4005811a005c002861d001a002c02a80730022007c174825b054a0a3c6e18cb0804319a44bd4017800a009c039800b000a187402a801703020c84153828f0006300c657877f1b85005e1528134800b0034005811700e600b40108227013615ec3348117044e005c002803d12f64834077401780520c84152801716da334c1f58cce8053096c07e82350dae0a4c0e04021801a01cc0b18021007a0c84014857b00b60042014c00d00b203f2010c02100e6002c332800f0cd20034016801712f600e42628023005211dc006800b005603f40c086d7052606fa015c2a519ad00a62bd805b00220a9466a402180e6002c332800f099219a43db896905d201fa006c00b00be01cc03085710aba17942ef800d003f1994007400d8bb6004c0018d3d011a08cc0f58d068017002c0068079003e15c40f8809a803f00540068079001600b400f80050132058c2ef81e30061007e0168dba801b0724046400b801a1e4400f8033001601e401d80870071002e0148033003e00343c8802b006e007403580830016008404b402b80e60c8401c8751042500a60168124803f00b4017801f007e062c0148228803f045c113805f00e601842b880210bbe028400f802b03d60a42017c02d005e00dc6db402f804203d408b822700be00b4017808100b602140ab402f806234a415a9255038e019408e4021801a1ecc167859f0d4e003c03b808c801b023c08b822701523a4c3b48073005a1b9400680bd007e1434010802f0dc600dc1b986cb0092025c03085df0062326c6944049810601ec271802500c606c201fc0730642005a019c013002d00be28683f2801b003400e8020805b014c35c857900b601f2006c03d002d001608b8227005201bc2b481d9000a2ebc0488214800b01bc0ec8569007e045c11380290b3e017401680a51cf200bc39f871b001a00140198b32801b00a42cf80bb00de00fc08b8227005a00a42cf800d009200cc00882a31879029608b82270052167c0198bac80bb00a402e8bea80df012c0148cd680bb041c6444033809600cc3a3806e800b001410a400b8af6017402d8144800f03d4042800a8007000c003405780ae001a00fc0cb000d004600880068017002c00f40a1818e001a04fc0ed000d027600580c48137001c00580c28133002c060800680d701ac0034095800e002c057408f800e002c04f408d813a001a045c0070016026a043c231000d020604a800680ff023c0034075a712001a037c08d000d01b6310800680d33e84003406780fe001a030c00b00ea001a02fc007001601ba02ec05d000d01560058055000d014e003800b00a50146003800b00a1016e003800b2359012e003800b0095011677d800680873ba4003404180162fb201fc647000d00f613a8006807709c40034037886e001a014c64b000d009e3228006804710ec003401d887e001a00dc5a1000d005e0058026802b0984003401384be001a004c037000f002400580150102001a004c00b002a084c003801300da009c0778009009a02ac1de868a8027002c0038c8900c200540778009009a004c0a08045004e03d400b800f1e762afc05586270cea2fac6da833102de03e46518264802f002c00a8027000e03bc05f80730012013400989d10281005612e80068027004c00390a9052a02d41a590b504d6400c101803f01d2005490f40138026016c003401380463c740398007001224948da801d024500360059000800f0034009852d000e041400b8f2f0111001e0038017802e01c2003c007001e00a478e801a80531994020401b8016003c00b81410026009c28284b70a661e4c3c380b720e1001e005801b002e009c01e8087000e004c01d82e902b607f400081a9034e044404b888d0b8219846f5897a8037002c00b8027002614b400d80290282022479780df019a010a00dc03d005a004c00b800b019a009c29680890036349c06f814100872844026403d820e005c009852d011200d67978070800f002c08f8007002e02cc0c6857d02e2177c14d810500861e5c2f780ad0116444405c8098802f002c00b8965002600d44ef878f0eda06b4009852d00be005c044897312ce037c0534017801600d4009852d0112056400b800f096e3cbc0648347019a041406f80d701b63c7412a803d00ce265c19a80d080cf1a1c28289df086a0b7c3c7879300f21db475887871faa237ca63833505c248d43658d670b3e157c0d0403d801626bc8c989a2806b002c009852d011200f402f8035068e3c744d18423031e04d201ac00b12ca004c00b800f007a12dc93d87910ed200d40418099012e0dcc0cb405f8026005c007802310b201ca01ec00b002614b40448017001e12dc01e8f2f01be265c28285330f1e3ac478e89af0d0e0cd47db8040807b259c009852d0112005c00780df014e044c30e8973007a) (q (ReplayFast.packedGroup 3 0xcc0058001019e00e40448023097244e43c7876d006a00cc06680df00da0132000c00d0dee000c06e804d0002003c01983d900223d4c02b80f48003000c37b80dd001a13246da8f3d000229246fd4003800e003437b80031b69001e30e800d0a4a002c37b801d001e1a1c008801f0fa21f5439b8015030600640518133021a4df400b839b08320f84004858b000e006c11e859719f9007e01986870c3a1bdc37c80690d9601c40518f2f02b2010468590b912f5007637b80671e7a016a008c6870d4201cc04e8f9901250036019800b0dee007401b808b0306021400c8133001a3cf4003800f0d0e00441f08017083a) (ReplayFast.packedGroup 0 0x980050426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31947 : (runProg 6 (evenMask 217) (s31947,get4 s31947 0) p31947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h118 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s31947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4128 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R Z5665 u27 27),Z1042,Z1042⟩,⟨(R Z1991 u104 104),Z7195,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u118 Z2773 118)⟩,⟨⟨Z183,Z4648,Z183,Z183⟩,⟨(R Z1304 u90 90),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),(R Z7372 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u24 Z372 24),(R (R Z4992 u27 27) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1498 93),Z6798,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z7559,Z2329,Z2329⟩,Z3237⟩,⟨⟨Z811,(R (R Z5154 u14 14) u78 78),Z811,Z811⟩,⟨Z1769,Z6964,Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4172 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 Z1128 118),Z5783,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2050,Z7246,Z2050,Z2050⟩,Z2795⟩,⟨⟨(R u65 Z233 65),(R (R Z4758 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1323 26),(R (R Z6448 u64 64) u128 128),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2237 107),Z7414,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3052⟩,⟨⟨Z459,(R (R Z5064 u14 14) u78 78),Z459,Z459⟩,⟨(R u26 Z1532 26),(R (R Z6847 u64 64) u128 128),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7602,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3375⟩,⟨⟨Z883,(R (R Z5170 u14 14) u78 78),Z883,Z883⟩,⟨(R u107 Z1818 107),Z7004,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,(R Z7803 u104 104),Z2645,Z2645⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5854,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2066,(R (R Z7286 u64 64) u128 128),Z2066,Z2066⟩,(R Z2839 u87 87)⟩,⟨⟨Z289,Z4879,Z289,Z289⟩,⟨Z1403,Z6682,Z1403,Z1403⟩,⟨(R u107 Z2269 107),Z7453,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z579,(R (R Z5083 u14 14) u78 78),Z579,Z579⟩,⟨Z1604,Z6891,Z1604,Z1604⟩,⟨(R (R Z2485 u104 104) u128 128),Z7688,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3496⟩,⟨⟨(R Z984 u87 87),(R (R Z5186 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,(R Z7065 u16 16),Z1863,Z1863⟩,Z2666,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4506 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z6096,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2178,(R Z7327 u16 16),Z2178,Z2178⟩,Z2946⟩,⟨⟨Z341,(R (R (R Z4915 u14 14) u76 76) u78 78),Z341,Z341⟩,⟨Z1432,Z6751,Z1432,Z1432⟩,⟨(R u45 Z2312 45),Z7496,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨Z736,(R (R (R Z5128 u14 14) u27 27) u78 78),Z736,Z736⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3652⟩,⟨⟨(R u24 Z1008 24),(R Z5362 u27 27),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1930 109),Z7147,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u118 (R u113 Z2712 113) 118),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4144 u14 14) u27 27) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R Z5678 u27 27),Z1095,Z1095⟩,⟨Z2018,(R (R Z7201 u64 64) u128 128),Z2018,Z2018⟩,(R u118 Z2777 118)⟩,⟨⟨(R Z191 u76 76),Z4704,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1311 26),Z6314,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2224 43),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z390,(R (R Z4999 u27 27) u76 76),Z390,Z390⟩,⟨(R u93 Z1503 93),Z6809,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2334 45),(R (R Z7566 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5158 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1774,Z6982,Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R Z7782 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4180 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,Z5789,Z1138,Z1138⟩,⟨Z2054,Z7252,Z2054,Z2054⟩,Z2815⟩,⟨⟨Z247,(R (R Z4762 u14 14) u78 78),Z247,Z247⟩,⟨(R u26 Z1327 26),Z6534,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2241 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5068 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1549 93),Z6858,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7610,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3434⟩,⟨⟨Z922,(R (R Z5174 u14 14) u78 78),Z922,Z922⟩,⟨Z1833,Z7019,Z1833,Z1833⟩,⟨Z2649,(R (R Z7816 u64 64) u128 128),Z2649,Z2649⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4252,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1160 23),Z5972,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2072,(R Z7296 u16 16),Z2072,Z2072⟩,(R u24 Z2850 24)⟩,⟨⟨(R Z298 u78 78),Z4891,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1410,(R (R Z6710 u64 64) u128 128),Z1410,Z1410⟩,⟨(R u107 Z2274 107),Z7459,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z589,(R (R Z5087 u14 14) u78 78),Z589,Z589⟩,⟨(R u93 Z1611 93),Z6906,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2506 113),(R Z7699 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨Z989,(R (R Z5190 u14 14) u78 78),Z989,Z989⟩,⟨Z1877,Z7073,Z1877,Z1877⟩,Z2671,Z3878⟩⟩,⟨⟨⟨Z141,Z4576,Z141,Z141⟩,⟨(R u24 Z1215 24),Z6194,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2198,(R (R Z7347 u16 16) u104 104),Z2198,Z2198⟩,(R u26 Z2965 26)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4919 u14 14) u76 76) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1448,(R Z6766 u16 16),Z1448,Z1448⟩,⟨(R u109 Z2316 109),Z7517,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5132 u14 14) u27 27) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1677 u88 88) u128 128),Z6937,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2526 49),Z7745,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩,⟨⟨Z1023,(R Z5445 u27 27),Z1023,Z1023⟩,⟨Z1947,(R Z7160 u104 104),Z1947,Z1947⟩,(R u113 Z2719 113),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4156 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,Z5755,Z1100,Z1100⟩,⟨Z2035,Z7217,Z2035,Z2035⟩,(R u118 Z2781 118)⟩,⟨⟨(R u1 Z195 1),Z4728,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1315 26),Z6340,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2228 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5026 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u93 Z1513 93),Z6813,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2357 109),Z7586,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨(R Z828 u76 76),(R (R Z5162 u14 14) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1778,(R (R Z6991 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z7788,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4184 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5797,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2058,Z7260,Z2058,Z2058⟩,Z2821⟩,⟨⟨Z270,(R (R Z4766 u14 14) u78 78),Z270,Z270⟩,⟨Z1389,(R (R Z6568 u64 64) u128 128),Z1389,Z1389⟩,⟨(R u43 Z2245 43),Z7439,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3080⟩,⟨⟨Z512,(R (R Z5072 u14 14) u78 78),Z512,Z512⟩,⟨Z1572,(R (R Z6868 u64 64) u128 128),Z1572,Z1572⟩,⟨(R Z2457 u16 16),(R (R Z7617 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3462⟩,⟨⟨(R Z933 u90 90),(R (R Z5178 u14 14) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1847,(R (R Z7030 u64 64) u128 128),Z1847,Z1847⟩,⟨Z2654,(R (R Z7832 u64 64) u128 128),Z2654,Z2654⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4312,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R Z6028 u64 64) u128 128),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z309,(R (R (R Z4904 u14 14) u76 76) u78 78),Z309,Z309⟩,⟨(R u26 Z1424 26),(R Z6715 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2299 45),(R (R Z7473 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z5094 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,Z6912,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z7712 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩,⟨⟨(R u24 Z995 24),Z5199,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1885 u104 104),Z7102,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2675,Z3883⟩⟩,⟨⟨⟨Z161,Z4612,Z161,Z161⟩,⟨(R u24 Z1219 24),(R (R Z6230 u64 64) u128 128),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2202,(R Z7357 u16 16),Z2202,Z2202⟩,Z2983⟩,⟨⟨Z353,(R (R Z4940 u27 27) u76 76),Z353,Z353⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u109 Z2321 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u118 Z3202 118)⟩,⟨⟨Z756,(R (R (R Z5136 u14 14) u27 27) u78 78),Z756,Z756⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6945 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7754 u104 104),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3684⟩,⟨⟨Z1030,Z5478,Z1030,Z1030⟩,⟨(R Z1967 u54 54),(R Z7177 u16 16),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u118 Z2762 118),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4164 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1109 24),Z5769,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z2044 u104 104),Z7225,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u118 Z2785 118)⟩,⟨⟨(R u65 Z225 65),(R (R Z4751 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1319 26),Z6382,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2233 107),(R Z7405 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z5057 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1517 93),Z6834,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2363 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5166 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R (R Z7000 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4208 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5819,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2062,(R Z7272 u104 104),Z2062,Z2062⟩,(R Z2835 u87 87)⟩,⟨⟨Z276,Z4870,Z276,Z276⟩,⟨Z1393,(R (R Z6600 u64 64) u128 128),Z1393,Z1393⟩,⟨(R u43 Z2249 43),Z7448,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3093⟩,⟨⟨(R u107 Z556 107),(R (R Z5079 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1592 23),(R (R Z6877 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2474,(R (R Z7626 u64 64) u128 128),Z2474,Z2474⟩,Z3467⟩,⟨⟨Z971,(R (R Z5182 u14 14) u78 78),Z971,Z971⟩,⟨Z1856,Z7044,Z1856,Z1856⟩,⟨Z2662,(R (R Z7847 u64 64) u128 128),Z2662,Z2662⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4496 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z6044,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2155,(R Z7315 u16 16),Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨Z330,(R (R (R Z4911 u14 14) u76 76) u78 78),Z330,Z330⟩,⟨(R u26 Z1428 26),(R Z6732 u16 16),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2308 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5098 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1652,(R Z6919 u16 16),Z1652,Z1652⟩,⟨(R u113 Z2515 113),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩,⟨⟨(R u24 Z1002 24),Z5275,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1892 45),(R Z7131 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2679,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z173,Z4632,Z173,Z173⟩,⟨Z1254,(R (R Z6270 u16 16) u104 104),Z1254,Z1254⟩,⟨Z2206,(R (R Z7364 u16 16) u104 104),Z2206,Z2206⟩,Z2993⟩,⟨⟨(R u24 Z363 24),(R Z4960 u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1494 93),Z6788,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z7547,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z773,(R (R Z5150 u14 14) u78 78),Z773,Z773⟩,⟨Z1754,Z6954,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7767 u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3707⟩,⟨⟨(R Z1037 u88 88),Z5489,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u118 Z1979 118),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u118 Z2769 118),(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4130 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R Z5667 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R Z7196 u104 104),Z1996,Z1996⟩,(R u118 Z2774 118)⟩,⟨⟨Z186,Z4684,Z186,Z186⟩,⟨(R u26 Z1308 26),Z6296,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2221 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2998 u90 90)⟩,⟨⟨Z380,(R (R Z4993 u27 27) u76 76),Z380,Z380⟩,⟨(R u93 Z1499 93),Z6801,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R Z7560 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z812,(R (R Z5155 u14 14) u78 78),Z812,Z812⟩,⟨Z1770,Z6968,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z7776 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4174 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5785,Z1129,Z1129⟩,⟨Z2051,(R (R Z7247 u64 64) u128 128),Z2051,Z2051⟩,(R u23 Z2796 23)⟩,⟨⟨(R u65 Z237 65),(R (R Z4759 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1324 26),Z6514,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2238 107),Z7415,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3067⟩,⟨⟨(R u26 Z475 26),(R (R Z5065 u14 14) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1534,(R (R Z6855 u64 64) u128 128),Z1534,Z1534⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7603,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3378⟩,⟨⟨(R u26 Z894 26),(R (R Z5171 u14 14) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1819 107),Z7007,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2646,Z2646⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4240,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5855,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2067,(R (R Z7291 u64 64) u128 128),Z2067,Z2067⟩,Z2840⟩,⟨⟨(R Z294 u78 78),Z4881,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1407,Z6684,Z1407,Z1407⟩,⟨(R u107 Z2270 107),Z7454,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z5084 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1605,(R Z6895 u104 104),Z1605,Z1605⟩,⟨(R (R Z2486 u104 104) u128 128),Z7692,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3498⟩,⟨⟨(R Z985 u87 87),(R (R Z5187 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1866,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1866,Z1866⟩,Z2667,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4508 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1212 24),(R (R Z6098 u64 64) u128 128),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2179,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2179,Z2179⟩,Z2958⟩,⟨⟨Z344,(R (R (R Z4916 u14 14) u76 76) u78 78),Z344,Z344⟩,⟨Z1433,Z6759,Z1433,Z1433⟩,⟨(R u109 Z2313 109),Z7499,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5129 u14 14) u27 27) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u128 128),Z6933,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2521 113),Z7739,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3653⟩,⟨⟨Z1017,Z5379,Z1017,Z1017⟩,⟨(R u109 Z1931 109),(R (R Z7151 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u118 (R u113 Z2713 113) 118),(R Z4004 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4150 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1096 24),(R Z5685 u27 27),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2020,Z7205,Z2020,Z2020⟩,(R u118 Z2778 118)⟩,⟨⟨(R Z192 u76 76),Z4708,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1312 26),Z6316,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2225 43),(R Z7389 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z400 u88 88),(R Z5017 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1504 93),Z6810,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2335 45),Z7578,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5159 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1775,Z6985,Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R Z7784 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4181 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 Z1139 118),Z5791,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2055,Z7255,Z2055,Z2055⟩,Z2816⟩,⟨⟨Z263,(R (R Z4763 u14 14) u78 78),Z263,Z263⟩,⟨(R u26 Z1333 26),Z6552,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2242,Z7434,Z2242,Z2242⟩,Z3076⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5069 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u93 Z1554 93),Z6860,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3437⟩,⟨⟨(R Z930 u90 90),(R (R Z5175 u14 14) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R (R Z7021 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2650,(R (R Z7817 u64 64) u128 128),Z2650,Z2650⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4266 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1161 23),Z5988,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2074,(R Z7297 u16 16),Z2074,Z2074⟩,(R u24 Z2859 24)⟩,⟨⟨(R Z299 u78 78),Z4892,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1411,(R (R Z6712 u64 64) u128 128),Z1411,Z1411⟩,⟨(R u107 Z2276 107),(R (R Z7460 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3105⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5090 u14 14) u27 27) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1614 93),Z6907,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2507 113),Z7700,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨(R u24 Z990 24),(R (R Z5191 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1879,(R (R Z7081 u64 64) u128 128),Z1879,Z1879⟩,Z2672,Z3880⟩⟩,⟨⟨⟨Z158,Z4588,Z158,Z158⟩,⟨(R u24 Z1216 24),Z6208,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2199,Z2199⟩,Z2973⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4920 u14 14) u76 76) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1457,(R Z6769 u16 16),Z1457,Z1457⟩,⟨(R u109 Z2317 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z752,(R (R (R Z5133 u14 14) u27 27) u78 78),Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6939,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩,⟨⟨Z1024,Z5473,Z1024,Z1024⟩,⟨Z1956,(R (R (R Z7162 u64 64) u104 104) u128 128),Z1956,Z1956⟩,(R u113 Z2720 113),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4158 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5758,Z1101,Z1101⟩,⟨Z2038,Z7218,Z2038,Z2038⟩,(R u118 Z2782 118)⟩,⟨⟨(R u1 Z199 1),Z4732,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1316 26),(R (R Z6346 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2229 107),Z7398,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5036 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 Z1514 93),Z6815,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2358 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3339⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5163 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1779,(R Z6995 u104 104),Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z7789,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4186 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5798,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2059,Z7263,Z2059,Z2059⟩,Z2827⟩,⟨⟨(R Z271 u14 14),(R (R Z4767 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1390,(R (R Z6597 u64 64) u128 128),Z1390,Z1390⟩,⟨(R u43 Z2246 43),Z7442,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3082⟩,⟨⟨(R u43 Z519 43),(R (R Z5073 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1580 23),(R Z6871 u104 104),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7618 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R Z934 u90 90),(R (R Z5179 u14 14) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1849,(R (R Z7035 u64 64) u128 128),Z1849,Z1849⟩,⟨Z2659,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2659,Z2659⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R Z6038 u16 16),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2893⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4905 u14 14) u76 76) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1425 26),Z6720,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2300 45),(R Z7474 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z5095 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u24 Z1627 24),Z6915,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2511 113),Z7713,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R u24 Z996 24),Z5203,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1886 u104 104),(R (R Z7106 u64 64) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2676,Z3884⟩⟩,⟨⟨⟨Z164,Z4616,Z164,Z164⟩,⟨(R u24 Z1220 24),(R (R Z6232 u64 64) u128 128),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2203,(R Z7359 u16 16),Z2203,Z2203⟩,Z2984⟩,⟨⟨Z354,(R Z4942 u76 76),Z354,Z354⟩,⟨(R (R Z1463 u76 76) u90 90),Z6779,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 Z2322 109),Z7532,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u118 Z3204 118)⟩,⟨⟨Z758,(R (R (R Z5137 u14 14) u27 27) u78 78),Z758,Z758⟩,⟨Z1731,Z6946,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3686⟩,⟨⟨Z1031,Z5481,Z1031,Z1031⟩,⟨(R Z1968 u54 54),(R Z7178 u16 16),(R Z1968 u54 54),(R Z1968 u54 54)⟩,(R u118 Z2763 118),(R (R (R Z4050 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4166 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5776,Z1112,Z1112⟩,⟨(R Z2046 u104 104),(R (R Z7226 u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u118 Z2786 118)⟩,⟨⟨(R u65 Z226 65),(R (R Z4752 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1320 26),Z6384,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2234 107),Z7406,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z446 65),(R (R Z5058 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1518 93),Z6836,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2381 u78 78),Z7598,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5167 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z7001,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7797 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5828,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2063,(R (R Z7277 u64 64) u128 128),Z2063,Z2063⟩,(R Z2836 u87 87)⟩,⟨⟨Z277,Z4874,Z277,Z277⟩,⟨Z1394,(R (R Z6626 u64 64) u128 128),Z1394,Z1394⟩,⟨(R u43 Z2250 43),Z7450,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3094⟩,⟨⟨(R u107 Z557 107),(R (R Z5080 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1599 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7630,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3489⟩,⟨⟨Z972,(R (R Z5183 u14 14) u78 78),Z972,Z972⟩,⟨Z1858,(R Z7054 u16 16),Z1858,Z1858⟩,⟨Z2663,(R (R Z7848 u64 64) u128 128),Z2663,Z2663⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4500 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z6066,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2175,(R Z7317 u16 16),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨Z331,(R (R (R Z4912 u14 14) u76 76) u78 78),Z331,Z331⟩,⟨(R u26 Z1429 26),(R (R Z6747 u64 64) u128 128),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2309 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5099 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1654,(R Z6922 u16 16),Z1654,Z1654⟩,⟨(R u113 Z2516 113),Z7725,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩,⟨⟨Z1005,Z5301,Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z7132,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2680,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨Z174,Z4636,Z174,Z174⟩,⟨(R u93 Z1292 93),(R (R Z6272 u16 16) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2211 43),(R Z7365 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u24 Z365 24),(R Z4961 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1495 93),(R (R Z6792 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R Z7551 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z774,(R (R Z5151 u14 14) u78 78),Z774,Z774⟩,⟨Z1755,(R (R Z6958 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7768 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3708⟩,⟨⟨(R Z1038 u88 88),Z5490,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u118 Z1986 118),Z7191,(R u118 Z1986 118),(R u118 Z1986 118)⟩,(R u118 Z2770 118),(R (R Z4122 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4132 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R Z5669 u27 27),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2006,Z7197,Z2006,Z2006⟩,(R u118 Z2775 118)⟩,⟨⟨(R Z188 u76 76),Z4688,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1309 26),Z6300,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2222 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2999⟩,⟨⟨Z381,(R (R Z4994 u27 27) u76 76),Z381,Z381⟩,⟨(R u93 Z1500 93),(R (R Z6805 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2331 45),Z7564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z813,(R (R Z5156 u14 14) u78 78),Z813,Z813⟩,⟨Z1771,Z6969,Z1771,Z1771⟩,⟨Z2575,Z7777,Z2575,Z2575⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R (R Z4176 u14 14) u78 78),Z35,Z35⟩,⟨(R u118 Z1130 118),Z5786,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2052,Z7248,Z2052,Z2052⟩,(R u23 Z2797 23)⟩,⟨⟨(R u65 Z239 65),(R (R Z4760 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1325 26),Z6516,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2239 107),(R Z7417 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5066 u14 14) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1537 26),Z6856,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7604 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3432⟩,⟨⟨Z906,(R (R Z5172 u14 14) u78 78),Z906,Z906⟩,⟨(R u107 Z1827 107),(R (R Z7008 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R (R Z7811 u64 64) u128 128),Z2647,Z2647⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5866,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2068,(R (R Z7292 u64 64) u128 128),Z2068,Z2068⟩,Z2846⟩,⟨⟨(R Z295 u78 78),Z4884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1408,(R (R Z6688 u64 64) u128 128),Z1408,Z1408⟩,⟨(R u107 Z2271 107),(R Z7455 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3102⟩,⟨⟨(R Z587 u16 16),(R (R Z5085 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1608,Z6902,Z1608,Z1608⟩,⟨(R u49 Z2490 49),Z7695,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩,⟨⟨Z986,(R (R Z5188 u14 14) u78 78),Z986,Z986⟩,⟨Z1867,Z7069,Z1867,Z1867⟩,Z2669,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4512 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1213 24),(R (R Z6100 u64 64) u128 128),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2195,(R Z7343 u16 16),Z2195,Z2195⟩,(R u26 Z2959 26)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4917 u14 14) u76 76) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1444,(R (R Z6763 u64 64) u128 128),Z1444,Z1444⟩,⟨(R u109 Z2314 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5130 u14 14) u27 27) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),Z6935,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3654⟩,⟨⟨Z1018,Z5384,Z1018,Z1018⟩,⟨Z1939,(R Z7152 u104 104),Z1939,Z1939⟩,(R u118 (R u113 Z2714 113) 118),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1097 24),(R Z5691 u27 27),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2021,(R (R Z7214 u64 64) u128 128),Z2021,Z2021⟩,(R u118 Z2779 118)⟩,⟨⟨(R Z193 u76 76),Z4720,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1313 26),Z6332,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2226 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5018 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1506 93),Z6811,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2337 45),Z7581,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5160 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1776,Z6987,Z1776,Z1776⟩,⟨(R u113 Z2603 113),(R Z7785 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4182 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u118 Z1140 118),Z5792,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2056,(R (R Z7256 u64 64) u128 128),Z2056,Z2056⟩,Z2818⟩,⟨⟨(R Z268 u14 14),(R (R Z4764 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1387,Z6562,Z1387,Z1387⟩,⟨(R u43 Z2243 43),Z7435,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5070 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1560,(R (R Z6862 u64 64) u128 128),Z1560,Z1560⟩,⟨Z2435,(R Z7612 u104 104),Z2435,Z2435⟩,Z3439⟩,⟨⟨(R Z931 u90 90),(R (R Z5176 u14 14) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1840,(R Z7024 u104 104),Z1840,Z1840⟩,⟨Z2651,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2651,Z2651⟩,Z3831⟩⟩,⟨⟨⟨Z87,(R Z4268 u27 27),Z87,Z87⟩,⟨(R u23 Z1164 23),Z5992,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2075,(R Z7298 u16 16),Z2075,Z2075⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨Z300,Z4894,Z300,Z300⟩,⟨Z1412,Z6713,Z1412,Z1412⟩,⟨(R Z2294 u76 76),(R (R Z7467 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z591 u16 16),(R (R Z5092 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1617,Z6908,Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z7703,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨Z993,(R (R Z5192 u14 14) u78 78),Z993,Z993⟩,⟨Z1883,Z7092,Z1883,Z1883⟩,Z2673,Z3881⟩⟩,⟨⟨⟨Z159,Z4592,Z159,Z159⟩,⟨(R u24 Z1217 24),Z6216,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2200,(R Z7353 u16 16),Z2200,Z2200⟩,Z2975⟩,⟨⟨(R Z351 u87 87),(R Z4921 u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z6774 u16 16),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2319 109),Z7526,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u118 Z3189 118)⟩,⟨⟨Z753,(R (R (R Z5134 u14 14) u27 27) u78 78),Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6941,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z7749,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩,⟨⟨Z1025,Z5474,Z1025,Z1025⟩,⟨Z1958,(R (R Z7171 u64 64) u128 128),Z1958,Z1958⟩,(R u113 Z2725 113),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4160 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1106 24),Z5766,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2041,Z7220,Z2041,Z2041⟩,(R u118 Z2783 118)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4733 u14 14) u76 76) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1317 26),(R (R Z6348 u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2230 107),Z7401,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z434 65),(R Z5042 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1515 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2360 109),Z7592,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5164 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,Z6996,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4188 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5807,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2060,(R (R Z7264 u64 64) u128 128),Z2060,Z2060⟩,Z2830⟩,⟨⟨(R Z272 u14 14),Z4793,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1391,(R (R Z6598 u64 64) u128 128),Z1391,Z1391⟩,⟨(R u43 Z2247 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3087⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5076 u14 14) u27 27) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1581 23),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3464⟩,⟨⟨(R Z960 u27 27),(R (R Z5180 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1850,(R (R Z7036 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2660,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2660,Z2660⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4476 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R Z6040 u16 16),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4906 u14 14) u76 76) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1426 26),Z6729,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2301 45),(R Z7476 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5096 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u24 Z1636 24),(R (R Z6916 u64 64) u128 128),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2512 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R u24 Z1000 24),Z5213,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1888 u104 104),Z7119,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2677,Z3885⟩⟩,⟨⟨⟨Z166,Z4620,Z166,Z166⟩,⟨(R u24 Z1221 24),(R Z6236 u16 16),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2204,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2986⟩,⟨⟨(R u24 Z356 24),(R Z4946 u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1465 u76 76) u90 90),Z6780,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 Z2323 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z762,(R (R Z5148 u14 14) u78 78),Z762,Z762⟩,⟨Z1742,Z6949,Z1742,Z1742⟩,⟨(R u113 Z2551 113),Z7761,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩,⟨⟨Z1035,Z5483,Z1035,Z1035⟩,⟨(R Z1969 u54 54),(R Z7179 u16 16),(R Z1969 u54 54),(R Z1969 u54 54)⟩,(R u118 Z2764 118),(R (R (R Z4052 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4168 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,Z5777,Z1126,Z1126⟩,⟨(R Z2047 u104 104),Z7238,(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2787⟩,⟨⟨(R u65 Z227 65),(R (R Z4753 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1321 26),(R (R Z6400 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2235 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5061 u14 14) u27 27) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,Z6843,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7599 u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5168 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z7002,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,Z7798,Z2626,Z2626⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4220,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5841,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2064,(R Z7280 u104 104),Z2064,Z2064⟩,(R Z2837 u87 87)⟩,⟨⟨Z285,Z4876,Z285,Z285⟩,⟨Z1395,(R Z6666 u104 104),Z1395,Z1395⟩,⟨(R u43 Z2251 43),Z7451,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3098⟩,⟨⟨(R u107 Z558 107),(R (R Z5081 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1601 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2483 u104 104),(R (R Z7631 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3491⟩,⟨⟨Z982,(R (R Z5184 u14 14) u78 78),Z982,Z982⟩,⟨Z1859,(R Z7058 u16 16),Z1859,Z1859⟩,⟨Z2664,(R (R Z7852 u64 64) u128 128),Z2664,Z2664⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4502 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z6068,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2176,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨Z333,(R (R (R Z4913 u14 14) u76 76) u78 78),Z333,Z333⟩,⟨Z1430,(R Z6748 u16 16),Z1430,Z1430⟩,⟨(R u45 Z2310 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5100 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1657,(R Z6923 u16 16),Z1657,Z1657⟩,⟨(R u113 Z2517 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u24 Z1006 24),Z5306,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1924 109),(R (R Z7136 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2694 49),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,Z4640,Z179,Z179⟩,⟨(R u93 Z1293 93),(R Z6286 u16 16),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2212 43),(R Z7368 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2995 u90 90)⟩,⟨⟨Z366,(R Z4962 u76 76),Z366,Z366⟩,⟨(R u93 Z1496 93),Z6793,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2327 109),(R Z7552 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z775,(R (R Z5152 u14 14) u78 78),Z775,Z775⟩,⟨Z1756,Z6961,Z1756,Z1756⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7769,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3710⟩,⟨⟨(R Z1040 u88 88),Z5494,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u118 Z1988 118),Z7192,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u118 Z2771 118),(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4142 u14 14) u27 27) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R Z5670 u27 27),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z7200,Z2017,Z2017⟩,(R u118 Z2776 118)⟩,⟨⟨(R Z189 u76 76),Z4692,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u26 Z1310 26),Z6312,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2223 43),(R (R Z7386 u16 16) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z384,(R (R Z4997 u27 27) u76 76),Z384,Z384⟩,⟨(R u93 Z1501 93),Z6807,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2332 45),(R (R Z7565 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z823,(R (R Z5157 u14 14) u78 78),Z823,Z823⟩,⟨Z1772,(R (R Z6970 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R Z7781 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4178 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1131 118),Z5788,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2053,Z7249,Z2053,Z2053⟩,(R u23 Z2807 23)⟩,⟨⟨Z244,(R (R Z4761 u14 14) u78 78),Z244,Z244⟩,⟨(R u26 Z1326 26),(R (R Z6532 u64 64) u128 128),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2240 107),Z7418,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5067 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1547 93),(R Z6857 u104 104),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7607,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3433⟩,⟨⟨Z921,(R (R Z5173 u14 14) u78 78),Z921,Z921⟩,⟨(R u107 Z1828 107),(R (R Z7015 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,Z7815,Z2648,Z2648⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1159 23),Z5964,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2069,(R Z7294 u16 16),Z2069,Z2069⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z297 u78 78),Z4885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1409,(R (R Z6708 u64 64) u128 128),Z1409,Z1409⟩,⟨(R u107 Z2273 107),Z7456,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5086 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1610 93),Z6904,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3550⟩,⟨⟨(R Z988 u87 87),(R (R Z5189 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,Z7072,Z1873,Z1873⟩,Z2670,Z3876⟩⟩,⟨⟨⟨Z139,Z4560,Z139,Z139⟩,⟨(R u24 Z1214 24),(R Z6148 u104 104),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2197,(R Z7344 u16 16),Z2197,Z2197⟩,(R u26 Z2962 26)⟩,⟨⟨Z348,(R (R (R Z4918 u14 14) u76 76) u78 78),Z348,Z348⟩,⟨Z1446,(R Z6765 u16 16),Z1446,Z1446⟩,⟨(R u109 Z2315 109),Z7512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5131 u14 14) u27 27) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),Z6936,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2525 49),(R Z7742 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3656⟩,⟨⟨Z1019,Z5411,Z1019,Z1019⟩,⟨Z1943,(R (R Z7157 u64 64) u128 128),Z1943,Z1943⟩,(R u113 Z2718 113),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1098 24),(R Z5693 u27 27),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2022,Z7216,Z2022,Z2022⟩,(R u118 Z2780 118)⟩,⟨⟨Z194,Z4724,Z194,Z194⟩,⟨(R u26 Z1314 26),Z6338,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2227 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5023 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u93 Z1507 93),(R Z6812 u104 104),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2356 109),Z7583,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩,⟨⟨(R Z827 u78 78),(R (R Z5161 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1777,Z6990,Z1777,Z1777⟩,⟨(R u113 Z2604 113),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4183 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 Z1141 118),Z5794,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2057,Z7258,Z2057,Z2057⟩,Z2819⟩,⟨⟨(R Z269 u14 14),(R (R Z4765 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1388,(R (R Z6566 u64 64) u128 128),Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R Z7438 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5071 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z6863 u104 104),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R Z2456 u64 64),Z7613,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3460⟩,⟨⟨Z932,(R (R Z5177 u14 14) u78 78),Z932,Z932⟩,⟨Z1841,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1841,Z1841⟩,⟨Z2653,(R (R Z7831 u64 64) u128 128),Z2653,Z2653⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4280,Z88,Z88⟩,⟨(R u24 (R u23 Z1202 23) 24),Z6012,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7301 u16 16) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u118 Z2867 118)⟩,⟨⟨(R u23 Z308 23),Z4901,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1413,Z6714,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z7469,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,(R (R Z5093 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1623 u87 87),Z6910,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2509 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨(R u24 Z994 24),(R Z5196 u27 27),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1884 u104 104),Z7098,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2674,Z3882⟩⟩,⟨⟨⟨Z160,Z4596,Z160,Z160⟩,⟨(R u24 Z1218 24),Z6226,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2201,(R (R Z7356 u16 16) u104 104),Z2201,Z2201⟩,Z2978⟩,⟨⟨(R Z352 u87 87),(R Z4928 u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1461 u90 90),(R Z6777 u16 16),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 Z2320 109),Z7529,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u118 Z3193 118)⟩,⟨⟨Z755,(R (R (R Z5135 u14 14) u27 27) u78 78),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6944,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3683⟩,⟨⟨Z1029,Z5476,Z1029,Z1029⟩,⟨(R Z1964 u54 54),(R Z7173 u16 16),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u113 Z2726 113),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4162 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1107 24),Z5768,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2043 u104 104),Z7222,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u118 Z2784 118)⟩,⟨⟨(R u65 Z221 65),(R Z4745 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1318 26),Z6364,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2232 107),Z7402,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z437 65),(R Z5045 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1516 93),Z6832,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2361 109),Z7595,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5165 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z6999,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4206 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5818,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2061,(R (R Z7271 u64 64) u128 128),Z2061,Z2061⟩,Z2834⟩,⟨⟨(R Z273 u14 14),Z4806,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1392,(R (R Z6599 u64 64) u128 128),Z1392,Z1392⟩,⟨(R u43 Z2248 43),Z7444,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3092⟩,⟨⟨(R u107 Z554 107),(R (R Z5078 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,Z6876,Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),Z7625,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3465⟩,⟨⟨Z970,(R (R Z5181 u14 14) u78 78),Z970,Z970⟩,⟨Z1853,Z7038,Z1853,Z1853⟩,⟨Z2661,(R (R (R Z7842 u64 64) u104 104) u128 128),Z2661,Z2661⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4484 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z6042,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7314 u16 16) u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z328,(R (R (R (R Z4909 u14 14) u27 27) u76 76) u78 78),Z328,Z328⟩,⟨(R u26 Z1427 26),(R (R Z6730 u64 64) u128 128),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2307 45),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5097 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6917 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7718 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u24 Z1001 24),Z5271,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1889 u104 104),Z7123,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2678,Z3886⟩⟩,⟨⟨⟨Z167,Z4624,Z167,Z167⟩,⟨(R u24 Z1227 24),(R Z6258 u16 16),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2205,(R Z7363 u16 16),Z2205,Z2205⟩,Z2989⟩,⟨⟨(R u24 Z359 24),(R Z4949 u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1493 93),Z6783,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z7545 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨Z772,(R (R Z5149 u14 14) u78 78),Z772,Z772⟩,⟨Z1743,Z6952,Z1743,Z1743⟩,⟨(R u113 Z2552 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3690⟩,⟨⟨(R Z1036 u88 88),Z5484,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u118 Z1975 118),(R Z7181 u16 16),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u118 Z2768 118),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4170 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5781,Z1127,Z1127⟩,⟨Z2048,Z7239,Z2048,Z2048⟩,Z2789⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4756 u14 14) u27 27) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1322 26),(R (R Z6446 u64 64) u128 128),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2236 107),Z7413,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3047⟩,⟨⟨Z455,(R (R Z5063 u14 14) u78 78),Z455,Z455⟩,⟨(R u26 Z1530 26),Z6846,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7600,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5169 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z7003 u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R (R Z7802 u64 64) u128 128),Z2628,Z2628⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5843,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2065,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2065,Z2065⟩,(R Z2838 u87 87)⟩,⟨⟨Z286,Z4878,Z286,Z286⟩,⟨Z1397,(R (R (R Z6670 u64 64) u104 104) u128 128),Z1397,Z1397⟩,⟨(R u43 Z2252 43),(R (R Z7452 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z5082 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1602 93),(R Z6885 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2484 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3495⟩,⟨⟨(R Z983 u87 87),(R (R Z5185 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,(R (R Z7062 u16 16) u104 104),Z1862,Z1862⟩,Z2665,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4504 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z6094,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z2177,(R Z7322 u16 16),Z2177,Z2177⟩,Z2942⟩,⟨⟨Z335,(R (R (R Z4914 u14 14) u76 76) u78 78),Z335,Z335⟩,⟨Z1431,Z6749,Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z7492,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z724,(R (R Z5101 u14 14) u78 78),Z724,Z724⟩,⟨Z1663,(R Z6927 u16 16),Z1663,Z1663⟩,⟨(R u113 Z2518 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641⟩,⟨⟨(R u24 Z1007 24),(R Z5353 u27 27),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1925 109),(R (R Z7144 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u118 (R u113 Z2708 113) 118),Z3984⟩⟩,⟨⟨⟨Z180,Z4644,Z180,Z180⟩,⟨(R u93 Z1299 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2213 43),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u24 Z369 24),(R Z4963 u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1497 93),Z6796,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z776,(R (R Z5153 u14 14) u78 78),Z776,Z776⟩,⟨Z1768,Z6962,Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z7770 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩,⟨⟨(R Z1041 u88 88),(R Z5663 u27 27),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u118 Z1989 118),Z7193,(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R u118 Z2772 118),(R (R Z4126 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31947 ok31947)
