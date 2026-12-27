import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 9127264264) (lf 57349)) (node (lf 1026919682362613922) (lf 107215269232704) (lf 130853695766576) (lf 1026919682362613922)) (node (lf 100949364644900102929465414) (lf 131951999451166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 1080987067951743072) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325703) (lf 3309923) (lf 114358605185036) (lf 92919001325703)) (node (lf 59926403964965) (lf 10200907800) (lf 59926403964965) (lf 59926403964965)) (node (lf 974871) (lf 954862088324022312) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 1080973869248512072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071625) (lf 89620398833688) (lf 801734202898137130) (lf 14027071625)) (node (lf 12819341467) (lf 9371900836136794882072) (lf 12819341467) (lf 12819341467)) (node (lf 6510321749) (lf 12214435884) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363702) (lf 116011094409236) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560971784) (lf 109964249595948) (lf 96768029491236) (lf 10330573028832560971784)) (node (lf 954873085387358340) (lf 12214435868) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564549) (lf 139651399532616) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 1728700) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3342661) (lf 738678309214519308) (lf 1597579)) (node (lf 1384489) (lf 1144024269602144328) (lf 1071971073140834384) (lf 1384489)) (node (lf 62127843434573) (lf 900819991636017182) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 1135012671428460608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885804043) (lf 3482023) (lf 12617629710) (lf 2885804043)) (node (lf 11216124835161333661736) (lf 116558433779736) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798002143725928598) (lf 8855301938875533361192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 1117015860944044108) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 13087719452) (lf 11812470832) (lf 10403094675)) (node (lf 16980091061) (lf 1080950779503951900) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 136347495530540) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 116009483042852) (lf 2056315) (lf 2056315))) (node (node (lf 1302683) (lf 13423108168) (lf 846770199574429734) (lf 1302683)) (node (lf 57729259986953) (lf 1080973869248479260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 138552693194836) (lf 7449927719) (lf 7449927719)) (node (lf 3326223) (lf 1071986467847127148) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 846766899294666764) (lf 10000343173)) (node (lf 57727112224777) (lf 711652306021744664) (lf 130855037943876) (lf 57727112224777)) (node (lf 16174948559) (lf 9298059819944828796958) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735787) (lf 1144050657008795768) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 93468420816916) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 1144013271600185368) (lf 16308953267) (lf 16308953267)) (node (lf 15101272265) (lf 9150539916047970631720) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576213) (lf 950340894362599432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283283) (lf 10940039198) (lf 134153036365940) (lf 117110136283283)) (node (lf 1581121) (lf 12214173724) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 13825900622) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436586065756252) (lf 950363986120392742) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843104918) (lf 16912769148) (lf 846773498377797674) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 1117024657037197340) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 116560447832148) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 738678308946083848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 8707655913298387664908) (lf 11208351879)) (node (lf 1044931881915957412) (lf 819742003800817688) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 102762974726248130400632852) (lf 9372080983420424912926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 7822347334334842257472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805698701) (lf 711652306357305368) (lf 855774099891798052) (lf 10805698701)) (node (lf 105015642841255) (lf 7822320290746845429784) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608356753915930) (lf 14227767340) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150688575524852891828) (lf 1004399483322499084) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671562903) (lf 864783498371137576) (lf 16375873652) (lf 10671562903)) (node (lf 1597507) (lf 16643981340) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 17047142526) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 1062965522482430002) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319523) (lf 109963377926216) (lf 103365904629808) (lf 319523)) (node (lf 42336231399437) (lf 100066161688606) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 1080973873812209736) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260711) (lf 8560027915313891016712) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1062952875280138248) (lf 77978150488493595035746308)) (node (lf 1324080283297005574) (lf 954870336271843392) (lf 127555966140472) (lf 1324080283297005574)) (node (lf 131405666967755) (lf 100067639017502) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 1135039059573309552) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3309929) (lf 134149814779916) (lf 13490004101)) (node (lf 59926672416781) (lf 83567984345112) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777863) (lf 1135006073419169832) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 8265096218100487585864) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936836692953890952) (lf 1008913529116033048) (lf 936842191719497770) (lf 936836692953890952)) (node (lf 16845873323) (lf 9298239960631389061144) (lf 16845873323) (lf 16845873323)) (node (lf 6241820749) (lf 131953610063916) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164312) (lf 1062965520469164052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972865490711134356) (lf 123158389325868) (lf 882808892064038948) (lf 972865490711134356)) (node (lf 1630279) (lf 138550679928860) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 16107044940) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 14966833214) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3457353) (lf 801728703997820940) (lf 1089541)) (node (lf 57727112241189) (lf 139651063988300) (lf 15570796648) (lf 57727112241189)) (node (lf 53331750395977) (lf 1135007172259708958) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399416036) (lf 1080973873946427464) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3277173) (lf 792721505279934484) (lf 13624254603)) (node (lf 16174817457) (lf 138548666662936) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 900812289551695912) (lf 8120901717) (lf 8120901717)) (node (lf 66528306159701) (lf 1144052852273938508) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 10939367452) (lf 11946688562) (lf 1220629)) (node (lf 69823350956063) (lf 98967321116700) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 1080980466318344236) (lf 2089183) (lf 2089183)) (node (lf 17114833147) (lf 950367284521107492) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 96768163708966) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 113254932774940) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 138553498501216) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1099009165123027054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 6494001588452941152268) (lf 11074117765)) (node (lf 57728185999369) (lf 100065758904344) (lf 130855843250256) (lf 57728185999369)) (node (lf 16175079633) (lf 1144001175227039774) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735759) (lf 7822320312737077985344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171471) (lf 3539325) (lf 12617678868) (lf 1171471)) (node (lf 99517816152213) (lf 954863186761908248) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564270233) (lf 9150593959243499175976) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028053) (lf 116007603994632) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283269) (lf 100066161877022) (lf 936856485370658884) (lf 117110136283269)) (node (lf 1441187619047669808) (lf 116553870049308) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 16644472952) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 1004399485335765034) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805829785) (lf 12215287971) (lf 1062942977796014122) (lf 10805829785)) (node (lf 8560226109437932765320) (lf 92369580261406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 139650192015486) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 87970057486344) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 9395699724) (lf 22541666164743)) (node (lf 1044931881915941000) (lf 7600770210677578252312) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8117540287063797563540) (lf 12215189544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 9371873836529263165504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879440521) (lf 10200834072) (lf 1098968479770247204) (lf 11879440521)) (node (lf 1107989974220161174) (lf 927825091357147160) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 16912449580) (lf 2056413) (lf 2056413)) (node (lf 8523817079) (lf 950340894765252622) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 92364077555752) (lf 7674593222366639472676) (lf 12282159251)) (node (lf 1614019) (lf 105565196386332) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 116561118134336) (lf 1925315) (lf 1925315)) (node (lf 1148555359906676926) (lf 116011630624824) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368227) (lf 116561320263764) (lf 882808892869345328) (lf 1368227)) (node (lf 59928820162573) (lf 1080950779504066590) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 131953475846220) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 747672308692598792) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 114358336749576) (lf 1335429)) (node (lf 100616656707719) (lf 1135012670153392192) (lf 15838576696) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 927840489888661534) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 1144052855897833596) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490135177) (lf 3309933) (lf 792721504877281294) (lf 13490135177)) (node (lf 62125695672361) (lf 1134990677302935576) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023635) (lf 1008906383364194344) (lf 2023635) (lf 2023635)) (node (lf 1085498367919587504) (lf 9150593976835685220424) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 936845490254872712) (lf 1134996726496591896) (lf 11409817642) (lf 936845490254872712)) (node (lf 855787295240175770) (lf 9372080980121890029592) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241755165) (lf 109956263641132) (lf 6241755165) (lf 6241755165)) (node (lf 13872496542763149099064) (lf 127558315409512) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269787) (lf 1474627) (lf 1071960076413943844) (lf 1269787)) (node (lf 15503794375) (lf 927847081589604380) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 116562057658446) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 1098994320709419076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 882793497290637324) (lf 4630585349)) (node (lf 31338833174537) (lf 1080980466318344227) (lf 16376103028) (lf 31338833174537)) (node (lf 12396644407632502292552) (lf 7600923336363444011038) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 138554371817700) (lf 131953610063948) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624500363) (lf 3408249) (lf 882793497827508244) (lf 13624500363)) (node (lf 1378164161560985618) (lf 900818891721736216) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288921) (lf 9298059825442386935848) (lf 6510288921) (lf 6510288921)) (node (lf 68727329300565) (lf 9298167936022699835476) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190542357) (lf 131952334995484) (lf 129753110380600) (lf 46731190542357)) (node (lf 106115691372703) (lf 92364077334556) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 1117015860944044076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816755) (lf 1062965521542905892) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072873654419468) (lf 15033983072) (lf 1062952877293404198) (lf 1279072873654419468)) (node (lf 99135754527527676485877768) (lf 138546787221532) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 139654083887216) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 720652915320127496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 6494019602851450667020) (lf 13221798021)) (node (lf 97318121824393) (lf 927825091356753944) (lf 130857722298476) (lf 97318121824393)) (node (lf 1745107) (lf 9150593953745941037086) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374758) (lf 9371846814931498893376) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1216014782356905990) (lf 3441023) (lf 127553281785876) (lf 1216014782356905990)) (node (lf 134702859460773) (lf 7379562404179991855128) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 9298275998224501112872) (lf 1007709) (lf 1007709)) (node (lf 136905641074869) (lf 1044951121154342920) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087049461892) (lf 927831144039825438) (lf 1098992669026058320) (lf 954862087049461892)) (node (lf 106115691323553) (lf 1490972) (lf 106115691323553) (lf 106115691323553)) (node (lf 942187) (lf 13423263816) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 122607358115888) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100813471) (lf 116561320247380) (lf 1044938479052324906) (lf 15100813471)) (node (lf 5302231115) (lf 756691603917439006) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 954868686199095360) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 1062937482117349384) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3473761) (lf 1062952875548573708) (lf 9740205143286557491204)) (node (lf 10994736873683535806474) (lf 9150296712871999160344) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 729159) (lf 123156577386536) (lf 729159) (lf 729159)) (node (lf 13577312605488510992464) (lf 8855446067257749012544) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202703) (lf 98966986489880) (lf 801732003874881574) (lf 14027202703)) (node (lf 35737953443865) (lf 1134990677303197720) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 12080218156) (lf 1826971) (lf 1826971)) (node (lf 17114800375) (lf 950363984509779982) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 1144021519011135528) (lf 6494019616045590200356) (lf 6715326495144419672198)) (node (lf 46734412161093) (lf 116560312827932) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 138551351017536) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 134154579509304) (lf 3187075) (lf 3187075))) (node (node (lf 10773096719422698307588) (lf 131954483052656) (lf 1098981674983522352) (lf 10773096719422698307588)) (node (lf 100344827885064449117683724) (lf 12080889886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 954876382780489806) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178801) (lf 846770197561163784) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 846754804666581004) (lf 1335431)) (node (lf 1035927981128999074) (lf 927851487487967304) (lf 1062957276816310340) (lf 1035927981128999074)) (node (lf 8781650092016033906830) (lf 1116991674238566430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 954868686333313088) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3285391) (lf 846767998940528654) (lf 1138699)) (node (lf 11216124835161333661736) (lf 105563317338136) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1826967) (lf 7379562412976084877352) (lf 1826967) (lf 1826967)) (node (lf 1085497268139327664) (lf 1008919572671742028) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3422740499) (lf 13086588956) (lf 936845490254381104) (lf 3422740499)) (node (lf 1126003272882405530) (lf 900806791724777500) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16980353237) (lf 1117002666804314156) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437720) (lf 950350791846445092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080595987) (lf 1491011) (lf 8781695104366632828964) (lf 2080595987)) (node (lf 8486430125394151096454) (lf 1135012667535654940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 138552290541646) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 1062977069569114216) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 1098966279404814348) (lf 2483200005)) (node (lf 26940786647049) (lf 1135030264486920288) (lf 8707800059272789360708) (lf 26940786647049)) (node (lf 132505178595529) (lf 9150449838557864919070) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 1144027567264612430) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42333143932939) (lf 3506553) (lf 1071944682177413140) (lf 42333143932939)) (node (lf 133602945179827) (lf 1008905282778824728) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101272277) (lf 1134999473396219944) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250566740) (lf 9150666047623862812768) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981044251920580612) (lf 756691601501478942) (lf 107764757299268) (lf 10182981044251920580612)) (node (lf 17114325175) (lf 1080956277062172700) (lf 17114325175) (lf 17114325175)) (node (lf 123709890896033) (lf 1491124) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056427) (lf 14966620196) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 16643981347) (lf 127554489745446) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 1080980466318344220) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 105565331554368) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 8559919828922833928200) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 93467883945996) (lf 2617368583)) (node (lf 128104984289445) (lf 1143997876691763224) (lf 128104984289445) (lf 128104984289445)) (node (lf 1744981) (lf 9298239963929923944478) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 1080969471202000960) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892706439) (lf 107213658325027) (lf 765702107344224292) (lf 13892706439)) (node (lf 1098981675319574692) (lf 8855301930079440338968) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 679963) (lf 12885426220) (lf 679963) (lf 679963)) (node (lf 134705544077493) (lf 950340894631034892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1677910023) (lf 98967321116707) (lf 15570567272) (lf 1677910023)) (node (lf 106115624304800) (lf 13825064988) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990885) (lf 15033876576) (lf 1990885) (lf 1990885)) (node (lf 1139544861982818492) (lf 14966718512) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123708011454617) (lf 138551552802940) (lf 127554758180906) (lf 123708011454617)) (node (lf 13893197963) (lf 9297915704756752678942) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 1135012671294242880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 6493992579054663139336) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083657170948) (lf 3162467) (lf 7674728317161321299980) (lf 9740205152083657170948)) (node (lf 26941055131685) (lf 810740302104297496) (lf 26941055131685) (lf 26941055131685)) (node (lf 679959) (lf 100067639099432) (lf 679959) (lf 679959)) (node (lf 13577312604388730732592) (lf 9298276011418640646208) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587981) (lf 864780748853870616) (lf 1062940782262845478) (lf 11879587981)) (node (lf 1405189058732695592) (lf 8265096191712208519192) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1663131) (lf 136351522422828) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 14966439950) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428896601853558792) (lf 1597484) (lf 792723698129174564) (lf 10330428896601853558792)) (node (lf 97926681115941660810297348) (lf 138550545711132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 123158724870216) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 116011631607876) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923200854310916) (lf 139651064447102) (lf 107763951239216) (lf 10773348923200854310916)) (node (lf 1695823) (lf 10603823134) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 1080980470881976404) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162419) (lf 96766150443016) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 882808890184990728) (lf 90117)) (node (lf 1026913085091496068) (lf 954868679756480547) (lf 134152230699056) (lf 1026913085091496068)) (node (lf 100948774286038799349235726) (lf 136350046027806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 1135030263480287328) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261111943) (lf 3178857) (lf 127552744914956) (lf 110512261111943)) (node (lf 59926403964941) (lf 98966247407640) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038938879508502) (lf 1008905283852566568) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074417) (lf 1144024264971223112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202697) (lf 107212584878104) (lf 93469226237994) (lf 14027202697)) (node (lf 12685041835) (lf 9150593950447406153752) (lf 12685041835) (lf 12685041835)) (node (lf 6510321741) (lf 113261912113196) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 950363984912433172) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 13086851116) (lf 103365099323428) (lf 88520954912905)) (node (lf 1026930679425286276) (lf 116560447045660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 13825065036) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1827004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3375433) (lf 747685508469276684) (lf 1335443)) (node (lf 26940786663461) (lf 113262784528460) (lf 13960183888) (lf 26940786663461)) (node (lf 53331750412361) (lf 100066161950750) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016382146554406048989228) (lf 1144019870683217984) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 3506545) (lf 738678309751390228) (lf 9597722763)) (node (lf 12953460905) (lf 123155503644696) (lf 12953460905) (lf 12953460905)) (node (lf 1777753) (lf 9150449844055423057960) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 1135030259721961548) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 105564055535644) (lf 97867272749106) (lf 12013707411)) (node (lf 139101174472885) (lf 1134993975837704220) (lf 139101174472885) (lf 139101174472885)) (node (lf 778271) (lf 954876376337989676) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 122606552809508) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269907) (lf 13423370312) (lf 792724797640802342) (lf 1269907)) (node (lf 57729796874309) (lf 1117002666804314140) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 139652204838996) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 1099008065611399276) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 7231862344203410636812) (lf 11074084997)) (node (lf 31339370061833) (lf 83565836730392) (lf 8707908152260916215888) (lf 31339370061833)) (node (lf 132506252353737) (lf 9371846796239801221150) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 1144052856032051324) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887797121271134789642) (lf 3416479) (lf 846773496901402644) (lf 9887797121271134789642)) (node (lf 8929043885775664726162) (lf 864791194214334488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 9298113868637915480104) (lf 16711950553) (lf 16711950553)) (node (lf 139104664576181) (lf 950349690455752712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190661) (lf 13087522846) (lf 1540256) (lf 99516071190661)) (node (lf 35738356228145) (lf 109955994976284) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714698912) (lf 14228553812) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1711436586065690716) (lf 1062965521677123622) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140627843104910) (lf 16913031292) (lf 8707655929791062081578) (lf 8191210140627843104910)) (node (lf 128107132035209) (lf 1135039055815114780) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 123157517598816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 747685508200841224) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 96766418878476) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 7084261376612771282968) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 134705007206597) (lf 11274649640) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913489) (lf 8855365002464456196160) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879440525) (lf 711652308504789016) (lf 936838893184614436) (lf 11879440525)) (node (lf 105015642742935) (lf 8265042148516679974936) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 15033172012) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 116011094343692) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 6494001601647080685604) (lf 10268893319)) (node (lf 565315) (lf 16912449564) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 109964048269376) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 14161428530) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 352291) (lf 109964250497096) (lf 1044931877552980016) (lf 352291)) (node (lf 59928551710733) (lf 86866519228446) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 1117002670831239240) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 8781388844198808289288) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 12617580552) (lf 1106053)) (node (lf 1324114368224616482) (lf 1008913531800387648) (lf 129754989428792) (lf 1324114368224616482)) (node (lf 131405666967695) (lf 864790095105359902) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 1144046258828066928) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325701) (lf 3342697) (lf 720657313769357326) (lf 92919001325701)) (node (lf 59926403915789) (lf 954846689523761176) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023641) (lf 1144013272673927208) (lf 2023641) (lf 2023641)) (node (lf 132507057660081) (lf 8855392028460266979400) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 936845489046913160) (lf 1080947480969109528) (lf 1044928582776586282) (lf 936845489046913160)) (node (lf 12819259563) (lf 9372026936926361485336) (lf 12819259563) (lf 12819259563)) (node (lf 8389369941) (lf 136351656640556) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164280) (lf 1071972719723921428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 972861642219094152) (lf 136347495456812) (lf 936852087592583204) (lf 972861642219094152)) (node (lf 5302198343) (lf 139650191573020) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 16643981388) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 1044951125180874820) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3539273) (lf 87970325921804) (lf 872488965)) (node (lf 31339370061863) (lf 1008922871206674467) (lf 1071986466303623276) (lf 31339370061863)) (node (lf 62127843418185) (lf 1144014371514466334) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039063399416036) (lf 1135017069474971720) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3309941) (lf 801728704534691860) (lf 11476787339)) (node (lf 131954281685160) (lf 139648178307096) (lf 131954281685160) (lf 131954281685160)) (node (lf 5973385241) (lf 7600959370658021179432) (lf 5973385241) (lf 5973385241)) (node (lf 68727329415253) (lf 8855392031758801862734) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15944596496403) (lf 13086851100) (lf 12617777208) (lf 15944596496403)) (node (lf 12953575607) (lf 100066832744476) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 1117009263874179116) (lf 1826975) (lf 1826975)) (node (lf 16980599027) (lf 950373881590972452) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279072873654468628) (lf 14228414548) (lf 1044926379994841126) (lf 1279072873654468628)) (node (lf 99135754527527676485877828) (lf 116553870311452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 139653010145376) (lf 16577847527) (lf 16577847527)) (node (lf 3293461) (lf 15973638254) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 846767998806310924) (lf 13221601413)) (node (lf 97318121824421) (lf 864774695634042904) (lf 129757942218856) (lf 97318121824421)) (node (lf 1080987069898670280) (lf 9298086841542593069086) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 8855337980866691924032) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789794827) (lf 3359103) (lf 8707745989688981749780) (lf 43432789794827)) (node (lf 134702322573477) (lf 1008906382290452504) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711884953) (lf 9298167911833444024360) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028021) (lf 122604673761288) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810731505810817156) (lf 864780749256523806) (lf 1062957274937262148) (lf 810731505810817156)) (node (lf 175926222979120) (lf 131948911886364) (lf 175926222979120) (lf 175926222979120)) (node (lf 942181) (lf 16912908412) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 122608164356138) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677910169) (lf 13087719604) (lf 11408965674) (lf 106113677910169)) (node (lf 8560262138234951729288) (lf 810740302506950686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 900825490670551104) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473695) (lf 103364831543304) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 882808890453426188) (lf 40133852209157)) (node (lf 1342096881098178570) (lf 7822131139562495524888) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 9003002018649834406036) (lf 105564391079976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 8855392024062220468288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026924169) (lf 10939990040) (lf 11007164452) (lf 14026924169)) (node (lf 1107986125593821334) (lf 954846689524023320) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 17046683692) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 950349690858405902) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 107213658619944) (lf 8560036937906308562980) (lf 10671546503)) (node (lf 1630403) (lf 109963242962972) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 123158187999296) (lf 1925283) (lf 1925283)) (node (lf 1148553160883421374) (lf 127557509644344) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1400995) (lf 123157516910627) (lf 936852088397889584) (lf 1400995)) (node (lf 59928551661581) (lf 1116979577059901470) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 136351522422860) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244331) (lf 8560036922513145774088) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8781695088973470040072) (lf 1597573)) (node (lf 127005875314855) (lf 1135014321366990912) (lf 12752224318) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 954862087652933662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 900825490804768832) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490266249) (lf 3342701) (lf 87970460139534) (lf 13490266249)) (node (lf 62126769446957) (lf 1143997876691894296) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728663) (lf 1080963977402253352) (lf 1728663) (lf 1728663)) (node (lf 8892402629997261095088) (lf 9372026963314640552008) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 801737501433020464) (lf 1204243)) (node (lf 1126004373065187498) (lf 86864371630108) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369885) (lf 927851479636181036) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 1310803) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080612379) (lf 1597620) (lf 12617809956) (lf 2080612379)) (node (lf 13490512007) (lf 954868679756480540) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 123159127523406) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 1099000917779185732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 936836692819181580) (lf 1409392645)) (node (lf 57728185999399) (lf 1080980466318344259) (lf 114361960628286) (lf 57728185999399)) (node (lf 12396716465226540220488) (lf 7822284265248361283614) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 138554573168868) (lf 136351656640588) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 936836693356052500) (lf 7453250302387237781643)) (node (lf 1378164161560985618) (lf 98966247669784) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120901705) (lf 9371846801737359360040) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250681444) (lf 9371954912317672259668) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190509573) (lf 131954482479132) (lf 134151156957240) (lf 46731190509573)) (node (lf 140200686117047) (lf 927833887449874460) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 1144037459110920236) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816747) (lf 1071972720797663268) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 16107044899) (lf 12617826342) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 1080977167783411740) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 138555109113976) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 6124949611188743929864) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 765688906225369100) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 954846689523630104) (lf 134156257230956) (lf 128104984289447)) (node (lf 1728707) (lf 9298167906335885885470) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 927847081589702720) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671480971) (lf 3473791) (lf 129752305074196) (lf 10671480971)) (node (lf 134702859460757) (lf 864774696439644184) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 9372080988917983051816) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 1062965519663857672) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813060) (lf 1144021518340046878) (lf 13959954512) (lf 954862087250813060)) (node (lf 106115557105825) (lf 12885426204) (lf 106115557105825) (lf 106115557105825)) (node (lf 106994141370981130044981282) (lf 1491020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 116011094638640) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 123708011454623) (lf 123157382692899) (lf 1062952877561839658) (lf 123708011454623)) (node (lf 5167996939) (lf 7822176178857304195102) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 1008911881727639616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 1098966279136378888) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1071960074803331084) (lf 9740205152082650513412)) (node (lf 1342130965958639626) (lf 9297870665461944008728) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 974937) (lf 131952670539816) (lf 974937) (lf 974937)) (node (lf 13577312605488510992432) (lf 9150666030031676768320) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805682313) (lf 107214464548888) (lf 91270202982438) (lf 10805682313)) (node (lf 66524816023593) (lf 1143997876692156440) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 116560312827948) (lf 2056403) (lf 2056403)) (node (lf 16712130791) (lf 1062965520066510862) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 360483) (lf 846770199440212004) (lf 1253401)) (node (lf 55530505183301) (lf 123157382692892) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 139650862661696) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 1728568) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923201055662114) (lf 138550679928867) (lf 12617908272) (lf 10773348923201055662114)) (node (lf 100344827939109294114947084) (lf 12215107614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 1117005969366122574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 792708304966385672) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 720657313635139596) (lf 1597575)) (node (lf 1035920284480454790) (lf 954873085252239432) (lf 13154877508) (lf 1035920284480454790)) (node (lf 1712209) (lf 1135006072748081182) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 1008911881861857344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3342703) (lf 846770197963816974) (lf 1006739467)) (node (lf 1369155862660481064) (lf 109961363914776) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 2023623) (lf 864783492532666408) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 1080977167783411788) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 1335324) (lf 1044931881311469616) (lf 3422773267)) (node (lf 1126004372394033306) (lf 86866519113756) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 138553499295956) (lf 113254932774956) (lf 138553499295956) (lf 138553499295956)) (node (lf 1121531563521933528) (lf 1004393987374891044) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080595979) (lf 1597622) (lf 127554355527716) (lf 2080595979)) (node (lf 1646665) (lf 1144019866924613660) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 123159530176596) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 1099005866588143720) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 10738565132) (lf 4630683653)) (node (lf 57727649128485) (lf 1144037463741677664) (lf 114362363281476) (lf 57727649128485)) (node (lf 14027448521) (lf 9298023791147809767454) (lf 14027448521) (lf 14027448521)) (node (lf 69826438324303) (lf 1135030263614505056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 3187075) (lf 1098966279941685268) (lf 42334217805837)) (node (lf 12148170899) (lf 1080962876816883736) (lf 12148170899) (lf 12148170899)) (node (lf 14564368585) (lf 1144006672785178664) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 9298240000213807661152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046450943836164) (lf 756694358199435294) (lf 114361827065936) (lf 10182981046450943836164)) (node (lf 17114325151) (lf 1116985074618007580) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 12886376512) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072701) (lf 1004399485067329574) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 16644333688) (lf 129753513033766) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 1117009263874179100) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 109963378065480) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391773) (lf 76974940848136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 792710503989641228) (lf 9597689991)) (node (lf 128104447385737) (lf 711652306961285144) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135043605) (lf 9372026940224896368670) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1116998268757835840) (lf 1974385) (lf 1974385))) (node (node (lf 13892837519) (lf 1597475) (lf 792723705108496420) (lf 13892837519)) (node (lf 1098981675319574676) (lf 9150449835259330035736) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007691) (lf 13422362668) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 1004384090159480844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2080563219) (lf 98967322124328) (lf 1099008062188847212) (lf 2080563219)) (node (lf 869299194305052832) (lf 14227767324) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876163) (lf 16107618416) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 116011094655026) (lf 2089087) (lf 2089087))) (node (node (lf 15101075617) (lf 139651064430718) (lf 129753781469226) (lf 15101075617)) (node (lf 15772246155) (lf 9371702681051725103134) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 1144019870549000256) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 738665109437841416) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778631) (lf 3195235) (lf 8707745985290935238668) (lf 10268778631)) (node (lf 26941055131661) (lf 7379454317788934766616) (lf 26941055131661) (lf 26941055131661)) (node (lf 778263) (lf 864790095776448552) (lf 778263) (lf 778263)) (node (lf 132507192107241) (lf 9372081002112122585152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027071629) (lf 878307490654584856) (lf 1098969579281874982) (lf 14027071629)) (node (lf 1405189058262794264) (lf 8855392002071987912728) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2056347) (lf 138550545711148) (lf 2056347) (lf 2056347)) (node (lf 17114783975) (lf 950349691261059092) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573011789929414664) (lf 12215148588) (lf 846773497975144484) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 139650057355292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 131954818023496) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 116012436914256) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063557) (lf 900825489529700416) (lf 114361021104176) (lf 99517145063557)) (node (lf 61028331806735) (lf 113260301500446) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 1117009267901005908) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 846774595607740424) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 936852085713534984) (lf 90119)) (node (lf 8412526037914533249156) (lf 954868685058244672) (lf 12617924658) (lf 8412526037914533249156)) (node (lf 100949364644900102929465358) (lf 138549069316126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 1144037462735044704) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3211625) (lf 129751768203276) (lf 10268778629)) (node (lf 26941055082509) (lf 100065759035416) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777875) (lf 1080962877890625576) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 8265069196502723313736) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202721) (lf 927831143637172248) (lf 103365502828586) (lf 14027202721)) (node (lf 12685041819) (lf 9371954879332323426328) (lf 12685041819) (lf 12685041819)) (node (lf 8389402717) (lf 116560447045676) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 950367283447365652) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 720660063086346376) (lf 116561319460908) (lf 1044925280483213348) (lf 720660063086346376)) (node (lf 8412670170696942895236) (lf 123157516910620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 14227767372) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 1098994320306765886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3408201) (lf 765699906978791436) (lf 1597587)) (node (lf 31338833174565) (lf 123158389325900) (lf 1062977068025610344) (lf 31338833174565)) (node (lf 62127843434569) (lf 954863187164561438) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 927851486615552072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3178869) (lf 747685509006147604) (lf 10403029131)) (node (lf 132504104607913) (lf 131951596797976) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 9298023796645367906344) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 1117024657037197388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 107215269134364) (lf 936846589766008882) (lf 12013723795)) (node (lf 138551351550132) (lf 1144001175226662940) (lf 138551351550132) (lf 138551351550132)) (node (lf 1843423) (lf 1008919572671741996) (lf 1843423) (lf 1843423)) (node (lf 8523833459) (lf 116011094540324) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269899) (lf 1335372) (lf 846773498109362214) (lf 1269899)) (node (lf 44535120437257) (lf 1135017065582231580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 131956428636256) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 15839420524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 8707601870102859120652) (lf 13221568645)) (node (lf 57728186064937) (lf 10200776728) (lf 9003074071839315427408) (lf 57728186064937)) (node (lf 15101206729) (lf 1080950779504328734) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 900825483691229248) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121271134789636) (lf 3441021) (lf 96766955749396) (lf 9887797121271134789636)) (node (lf 103915996995749) (lf 900819991233363992) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272217) (lf 9371900844932887904296) (lf 15101272217) (lf 15101272217)) (node (lf 134706483601589) (lf 1004392885984198664) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235077) (lf 100066161614878) (lf 1044939577892864062) (lf 117108257235077)) (node (lf 175926223028280) (lf 5100634140) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976446263456) (lf 15033860192) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14020088513050675347548) (lf 1098994318696153126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 96768432144426) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 1135043453861691420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 131953610621040) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 765699906710355976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 103363488710668) (lf 13356032135)) (node (lf 1044928033423917192) (lf 7379409281792660979736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704470204565) (lf 1116985074618040360) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 9150512907644345892928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026924173) (lf 89620398571544) (lf 1044925284241702948) (lf 14026924173)) (node (lf 855784546461073558) (lf 9298059816646293913624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 16107044908) (lf 1810643) (lf 1810643)) (node (lf 9298276040562678857908) (lf 122608164110348) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282175639) (lf 900827139132686376) (lf 747687701855387684) (lf 12282175639)) (node (lf 581699) (lf 17046683676) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 12885524544) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 14966734898) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 417827) (lf 12215148620) (lf 1062946276330897456) (lf 417827)) (node (lf 59928820162629) (lf 954849988058644510) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1135017069340753992) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326247) (lf 90169080578056) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7674728314962298044424) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1080969474624847936) (lf 1540152) (lf 10847144904496058220550)) (node (lf 131405532717199) (lf 900818892124389406) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 1135043457619820664) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261111941) (lf 3178861) (lf 747685508603494414) (lf 110512261111941)) (node (lf 1450033) (lf 1008889885857513496) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 100066833039400) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 9298113886230101524552) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936845490254889100) (lf 1080947480969371672) (lf 1062942981286101034) (lf 936845490254889100)) (node (lf 12819194011) (lf 9298275989428408090648) (lf 12819194011) (lf 12819194011)) (node (lf 6241820701) (lf 138550679928876) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466033208) (lf 1098994317488193556) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 972865490711134344) (lf 1474595) (lf 1044938478649671716) (lf 972865490711134344)) (node (lf 6912811079) (lf 900825483422728220) (lf 6912811079) (lf 6912811079)) (node (lf 15638241445) (lf 16912449612) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 1062965523690389572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 103364831576076) (lf 1409359877)) (node (lf 26940786663433) (lf 1008922871206674499) (lf 15839232108) (lf 26940786663433)) (node (lf 62128917192781) (lf 7379562407478526738462) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957302051044) (lf 1144024268729729096) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 3252619) (lf 87970862792724) (lf 13624270987)) (node (lf 168228701880338) (lf 100067638968344) (lf 168228701880338) (lf 168228701880338)) (node (lf 6510288969) (lf 8265042157312772997160) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 8855446074954330406990) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509587) (lf 116561319460892) (lf 114359947362360) (lf 46731190509587)) (node (lf 12953575583) (lf 864783491727163420) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1144030862041055276) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 1044951123033391140) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873654468620) (lf 14228676692) (lf 11140530214) (lf 1279072873654468620)) (node (lf 99135164195684672269221896) (lf 131948912148508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 136355548954736) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 16376291444) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 8560036924712169029644) (lf 11074183301)) (node (lf 92919941079177) (lf 900803493189877784) (lf 130857453863016) (lf 92919941079177)) (node (lf 696403) (lf 8265096195010743402526) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 9150485886046581620800) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 3383707) (lf 8707800032884510294036) (lf 43432789794823)) (node (lf 134702322573461) (lf 1135007171857055768) (lf 134702322573461) (lf 134702322573461)) (node (lf 9150593986187708924056) (lf 9371954888128416448552) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641205973) (lf 116011094310920) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954846693886673028) (lf 900809546275553310) (lf 13154648132) (lf 954846693886673028)) (node (lf 106115691421873) (lf 136347495268380) (lf 106115691421873) (lf 106115691421873)) (node (lf 876647) (lf 17047126142) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 14161362986) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863954585) (lf 107215270084672) (lf 882808892466692138) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 819747501761691678) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 105565196484672) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490079) (lf 936836692550746120) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 936852085981970444) (lf 40134926082057)) (node (lf 1342130966025822242) (lf 8264852997332330070040) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 9002984002601856041108) (lf 109962437656616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 9298113881832055013440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879587983) (lf 10201096216) (lf 765703206855852070) (lf 11879587983)) (node (lf 1107989974220062870) (lf 1080947480969445400) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 12215287852) (lf 1827019) (lf 1827019)) (node (lf 8523800679) (lf 116011094360078) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 954855485616750627) (lf 8781397866791225835556) (lf 12282224791)) (node (lf 1663171) (lf 12080218140) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 131954281152576) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 127558314950712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 123157516910659) (lf 1044938479454978096) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1134993975837818910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 138550545711180) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260715) (lf 8781397851398063046664) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 127552476479496) (lf 1138823)) (node (lf 127004935774343) (lf 1144021520621748288) (lf 936856487249707076) (lf 127004935774343)) (node (lf 8781650092566125297806) (lf 1008905283181477918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 105565330702400) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261243017) (lf 3162479) (lf 1098966279539032078) (lf 110512261243017)) (node (lf 62126769446953) (lf 12080840728) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827015) (lf 1135007172930797608) (lf 1827015) (lf 1827015)) (node (lf 1085498367919390896) (lf 9372062992111659581512) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 1144003925751349272) (lf 96767761121328) (lf 1543675923)) (node (lf 1126004373065187482) (lf 10603446300) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 15101305045) (lf 1008916274136809516) (lf 15101305045) (lf 15101305045)) (node (lf 1121531563521933528) (lf 1728672) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378259) (lf 1490979) (lf 8560226089090658467876) (lf 1946378259)) (node (lf 15503843527) (lf 1080969471201902620) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 131955220676686) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 14161576004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1044923083876270092) (lf 2483134469)) (node (lf 57727112241161) (lf 1144030866671910996) (lf 130854635290686) (lf 57727112241161)) (node (lf 12396716473473078755400) (lf 8265006123018195828766) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 138550679928908) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3449251) (lf 1044923084413141012) (lf 1155085)) (node (lf 12282405043) (lf 927840489486008344) (lf 12282405043) (lf 12282405043)) (node (lf 5973286937) (lf 1008898681950797864) (lf 5973286937) (lf 5973286937)) (node (lf 13724918087124272316500) (lf 9298239993616737894484) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182728842672787832836) (lf 138549404860444) (lf 1310776) (lf 10182728842672787832836)) (node (lf 140200686117023) (lf 954855485616750620) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 1117024657037197356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089211) (lf 1098994318561935396) (lf 2089211) (lf 2089211))) (node (node (lf 10551960965571011592206) (lf 16107044931) (lf 8560226090190170095654) (lf 10551960965571011592206)) (node (lf 114912455614661) (lf 1135020364117164060) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 139654620758136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 6493884492663606050824) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 846770197829599244) (lf 1006706695)) (node (lf 128104447402121) (lf 1008889885857382424) (lf 134156391448686) (lf 128104447402121)) (node (lf 1990867) (lf 9371954882630858309662) (lf 1990867) (lf 1990867)) (node (lf 1144046262788374734) (lf 954868679756578880) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13892706443) (lf 3506559) (lf 130851816718356) (lf 13892706443)) (node (lf 134702322458773) (lf 7600923333064909127704) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 1474604) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 1098994316682887176) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 11275624488) (lf 1062977066146562152) (lf 1237015)) (node (lf 869299194305052832) (lf 13422362652) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 13825917006) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 122608164405296) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12953329817) (lf 123157382692931) (lf 1098981674580869162) (lf 12953329817)) (node (lf 99740291179273090748661770) (lf 8264898036627138740254) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404841) (lf 1080969475765698624) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 10738532360) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 1098981672567603212) (lf 79791760605869319544422404)) (node (lf 15771984011) (lf 9371657641756916432920) (lf 15771984011) (lf 15771984011)) (node (lf 729111) (lf 138549740404776) (lf 729111) (lf 729111)) (node (lf 13577312605488510795824) (lf 9298239982621621616704) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879424137) (lf 100066498117656) (lf 103365234393126) (lf 11879424137)) (node (lf 66524816023577) (lf 9298086838244058185752) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 123157382692908) (lf 1728667) (lf 1728667)) (node (lf 16712130743) (lf 1071972719321268238) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 1335340) (lf 8707628904894762926116) (lf 31337759301641)) (node (lf 97926090784102505085681668) (lf 131953475846172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 13422395464) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 1826872) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 138550679928899) (lf 7674701315354766327856) (lf 88255274378863047984037892)) (node (lf 100344827939107644646129676) (lf 105563719991326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 1135020367875637326) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244337) (lf 846773496096096264) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 846758103201513484) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 1044949475376562256) (lf 8486322021408760414342)) (node (lf 44535523156041) (lf 1144013272002838558) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 1080969475899916352) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885787659) (lf 3375473) (lf 1044938477173276686) (lf 2885787659)) (node (lf 1369155863667154988) (lf 10201169944) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1630359) (lf 7600923341861002149928) (lf 1630359) (lf 1630359)) (node (lf 8255332403) (lf 1144027563506122828) (lf 8255332403) (lf 8255332403))) (node (node (lf 82814444134824463330082835) (lf 1597468) (lf 1062946279820984368) (lf 82814444134824463330082835)) (node (lf 12953559221) (lf 954849988058529820) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 116553870311468) (lf 794719) (lf 794719)) (node (lf 136905708339416) (lf 1004396186398179364) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671579283) (lf 12886237248) (lf 129753378816036) (lf 10671579283)) (node (lf 57729259987013) (lf 109956263641116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 131955623329876) (lf 7449944167) (lf 7449944167)) (node (lf 3244303) (lf 15570985064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 6272631652368769122316) (lf 4630814725)) (node (lf 31338833158153) (lf 1144046259834699888) (lf 127556503011396) (lf 31338833158153)) (node (lf 132506252353743) (lf 9371810767442782191646) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 1144037462869262432) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 10738630676) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 1116991673835913240) (lf 16308936883) (lf 16308936883)) (node (lf 16711885013) (lf 8855364989270316662824) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 9372081019704308629600) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 99516071190675) (lf 86864371671070) (lf 127555966599272) (lf 99516071190675)) (node (lf 140200551833759) (lf 1134999473395925020) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 13423247432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675347548) (lf 122606687027238) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282391) (lf 16643981379) (lf 130853024677926) (lf 105014166282391)) (node (lf 114912455598217) (lf 1135023662652096540) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 12215287884) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 720654014831771656) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 846773496364531724) (lf 11208302727)) (node (lf 128104984289417) (lf 86871619387416) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762974726248130400632900) (lf 9298275992726942973982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 1135012667535753280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394254614662) (lf 89620398440472) (lf 90170691354660) (lf 927828394254614662)) (node (lf 1098977826827436180) (lf 9298023787849274884120) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 614427) (lf 622636) (lf 614427) (lf 614427)) (node (lf 9298276040563618513076) (lf 1004392886252634124) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2080563207) (lf 98967321337896) (lf 15839002732) (lf 2080563207)) (node (lf 106115624206496) (lf 15033171996) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876131) (lf 16644489336) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 950363986925699122) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1008911880453079192) (lf 105565331415104) (lf 130853293113386) (lf 1008911880453079192)) (node (lf 1053955576127045770) (lf 10603560990) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803301) (lf 954873084245606472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 846766899026231304) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342520455) (lf 3228003) (lf 107761535320076) (lf 11342520455)) (node (lf 59926672416811) (lf 756688305382555672) (lf 59926672416811) (lf 59926672416811)) (node (lf 974919) (lf 900818892795478056) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 927851479636213832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027202701) (lf 900809545872900120) (lf 11141382182) (lf 14027202701)) (node (lf 12819341491) (lf 9150539907251877609496) (lf 12819341491) (lf 12819341491)) (node (lf 9224371956932425629850) (lf 139650057355308) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783927) (lf 950350790772703252) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560988180) (lf 12214362156) (lf 8560081973902582349860) (lf 10330573028832560988180)) (node (lf 117111478853765) (lf 105565330604060) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 136352864600136) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 127557510332520) (lf 3326211) (lf 3326211))) (node (node (lf 125906229469349) (lf 900827140743299136) (lf 127555160834096) (lf 125906229469349)) (node (lf 61028197556239) (lf 116558836432926) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976939) (lf 1135023666410520660) (lf 7449976939) (lf 7449976939)) (node (lf 3227955) (lf 103363220275208) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 1044938476770623496) (lf 155655)) (node (lf 1026919682161262724) (lf 954868679756505152) (lf 129754318340146) (lf 1026919682161262724)) (node (lf 100949364644900102929432590) (lf 139648580960286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 1117024661063794800) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342520453) (lf 3228009) (lf 130851279847436) (lf 11342520453)) (node (lf 59926672416805) (lf 900803493190008856) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827033) (lf 1116991674909655080) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 8855365006862502707272) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 792721504878035080) (lf 954870333587488792) (lf 882798996190953514) (lf 792721504878035080)) (node (lf 12684976283) (lf 9150666008041444212760) (lf 12684976283) (lf 12684976283)) (node (lf 6510321693) (lf 123157516910636) (lf 6510321693) (lf 6510321693)) (node (lf 66528306077753) (lf 1044951121959649300) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969714099905612644488) (lf 123156241842220) (lf 11006312484) (lf 7969714099905612644488)) (node (lf 1026937276495052932) (lf 136351656640540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 15033172044) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 14161526846) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 792721504743063564) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 138551552344140) (lf 1071984267280367720) (lf 22542605918217)) (node (lf 62128917192783) (lf 1008906382693105694) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1008916279908368456) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3195253) (lf 765699907515662356) (lf 11476770955)) (node (lf 16174686377) (lf 136349643374616) (lf 16174686377) (lf 16174686377)) (node (lf 5973385289) (lf 9371810772940340330536) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 1144046255204073548) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 109964249595932) (lf 1044932980823097394) (lf 7748434236364146507923)) (node (lf 1564735) (lf 11274616860) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1008922871206674476) (lf 1827023) (lf 1827023)) (node (lf 8523833451) (lf 122608164306980) (lf 8523833451) (lf 8523833451))) (node (node (lf 1279038238836817932) (lf 1597516) (lf 8560081975002093977638) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 1144024264971190300) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 136354475212896) (lf 15638257863) (lf 15638257863)) (node (lf 3227925) (lf 15839518828) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 90169349013516) (lf 10000375941)) (node (lf 57727649128457) (lf 98966247276568) (lf 129756331606096) (lf 57727649128457)) (node (lf 16174948553) (lf 1134993975838081054) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 7600959383852160712768) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9463480452) (lf 3506557) (lf 1062952876085444628) (lf 9463480452)) (node (lf 134702859460787) (lf 100065759297560) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711885001) (lf 8855446054063609479208) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028069) (lf 1004399483054063624) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136316053) (lf 100066498166814) (lf 12751994942) (lf 117110136316053)) (node (lf 175926223028272) (lf 113254932512796) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 16107602032) (lf 843877) (lf 843877)) (node (lf 1711436585663037532) (lf 14161330214) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 103365501976618) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 1144052852273938460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 138550680387708) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 792721504474628104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1062926485121597452) (lf 1122313)) (node (lf 1044931881915957384) (lf 711652309108768792) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9003002018649834406084) (lf 12080971816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 9298086860234290741312) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805698697) (lf 107212584615960) (lf 1062939682751217700) (lf 10805698697)) (node (lf 1107989974220161190) (lf 9371846792941266337816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 16643981356) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 14966423564) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 92364077334563) (lf 846768000416923684) (lf 10671546515)) (node (lf 614467) (lf 12215287836) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 113262583201856) (lf 1990891) (lf 1990891)) (node (lf 1148555360443547838) (lf 14161510456) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351843) (lf 13087719500) (lf 11811618864) (lf 1351843)) (node (lf 44535388872717) (lf 1008893184392396830) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1144024268595511368) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 6494001586253917896712) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 8560226073697495678984) (lf 1204357)) (node (lf 10847144904496058220550) (lf 1080971125838446656) (lf 15570108472) (lf 10847144904496058220550)) (node (lf 131405532684431) (lf 98966650322974) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 1144050656874578040) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342651529) (lf 3195245) (lf 765699907113009166) (lf 11342651529)) (node (lf 35737416605737) (lf 1116976278525018136) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728711) (lf 954863187835650088) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587536) (lf 8855446071655795523656) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936845490254889096) (lf 1080971123154092056) (lf 1098971778305130538) (lf 936845490254889096)) (node (lf 16845889707) (lf 9372062965723380514840) (lf 16845889707) (lf 16845889707)) (node (lf 8389369933) (lf 139650191573036) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543862660726840) (lf 14161510560) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 972865490711117960) (lf 1474723) (lf 1062952877159186468) (lf 972865490711117960)) (node (lf 13893181639) (lf 105558217064476) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 17046683724) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 1071972722945146948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 855771899526365196) (lf 2483101701)) (node (lf 57727649128487) (lf 1008922877850550356) (lf 15973449838) (lf 57727649128487)) (node (lf 62128917192777) (lf 864777994974527518) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554573168874) (lf 123157516910668) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 3375481) (lf 103364831641620) (lf 11476885643)) (node (lf 168232929878050) (lf 864790094702706712) (lf 168232929878050) (lf 168232929878050)) (node (lf 8120967257) (lf 8855337967672552390696) (lf 8120967257) (lf 8120967257)) (node (lf 66528306045013) (lf 9150593983432754987092) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15944596496389) (lf 123158389325852) (lf 127554087092280) (lf 15944596496389)) (node (lf 17114341567) (lf 900812289282998300) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 1080987063388209196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 1044957720103157796) (lf 2072827) (lf 2072827))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 882808892198256678) (lf 10478164980977407000588)) (node (lf 99135754527523827993837576) (lf 136347495530524) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 138554572243056) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 16376389748) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 91268860657676) (lf 13221666949)) (node (lf 128104447402149) (lf 83567984214040) (lf 134155988795496) (lf 128104447402149)) (node (lf 679955) (lf 8855392005370522796062) (lf 679955) (lf 679955)) (node (lf 9372026984762366017742) (lf 9298059838636526469184) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1216014781350232070) (lf 3408255) (lf 114359142055956) (lf 1216014781350232070)) (node (lf 103915996881045) (lf 1144014371111813144) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 9298239969427482083368) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 950367282642059272) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087250813074) (lf 89620801486878) (lf 1044949473497514064) (lf 954862087250813074)) (node (lf 106115691421857) (lf 1474588) (lf 106115691421857) (lf 106115691421857)) (node (lf 942183) (lf 12886392896) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 14966669354) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12953329823) (lf 116560312827939) (lf 936852087995236394) (lf 12953329823)) (node (lf 8560262142083443753096) (lf 7084306415907579953182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 927847088434823232) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522847) (lf 1044923083607834632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 1044938477039058956) (lf 9740061028098481635332)) (node (lf 10994736873683535806474) (lf 8855148807692109463576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9003002017000365523092) (lf 11274911784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 9371900858127027437632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071631) (lf 13087473688) (lf 792724804620124198) (lf 14027071631)) (node (lf 9076653868811560468630) (lf 1116976278525280280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 109963242962988) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 122608164126734) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 954855485616971816) (lf 91270471270436) (lf 12282159239)) (node (lf 1613893) (lf 113261777895452) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 136352327729216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 129756532932664) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 123158390030432) (lf 1062952877964492848) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 1144001175226777630) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 139650057355340) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309867) (lf 91268592222216) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 129751499767816) (lf 1204359)) (node (lf 819747502366670982) (lf 109964249628744) (lf 1044942878306795588) (lf 819747502366670982)) (node (lf 8781650092566125265038) (lf 1080962877219536926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 927847088569040960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454317793297612932) (lf 3244399) (lf 846766899428884494) (lf 7379454317793297612932)) (node (lf 1369129474381414440) (lf 12215058456) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023647) (lf 1144014372185554984) (lf 2023647) (lf 2023647)) (node (lf 1085498367650955440) (lf 9372081006510169096264) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 103365905481776) (lf 3422724115)) (node (lf 1126004373065121946) (lf 100066161573916) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980386013) (lf 1080973869248479276) (lf 16980386013) (lf 16980386013)) (node (lf 136905708437736) (lf 1826976) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946378251) (lf 1491107) (lf 114360215797796) (lf 1946378251)) (node (lf 13893165191) (lf 1116998268757737500) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 136353267253326) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 14161674320) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 1062937482385784844) (lf 4630618117)) (node (lf 31339370061861) (lf 1080987068958376032) (lf 8560226106682844512324) (lf 31339370061861)) (node (lf 123709085573321) (lf 8855301933377975222302) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574823) (lf 139650191573068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 24740957888523) (lf 3473785) (lf 1062937482922655764) (lf 24740957888523)) (node (lf 100617462112403) (lf 954862087250280472) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120901657) (lf 1080956277062467624) (lf 8120901657) (lf 8120901657)) (node (lf 13724936101522781798484) (lf 9372026969911710318676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187346) (lf 139651063988252) (lf 104466222415934) (lf 10182981046451145187346)) (node (lf 12819292319) (lf 1008898681950502940) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 1135039055815114796) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056435) (lf 14161313828) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 16107724912) (lf 8781695105466144456742) (lf 10551960982613777399830)) (node (lf 128106595147973) (lf 1008922871206674460) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 139654889193596) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 7231754255613330292744) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 8707628891700623392780) (lf 2617319431)) (node (lf 97318121808009) (lf 1134990677302804504) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728659) (lf 9150666011339979096094) (lf 1728659) (lf 1728659)) (node (lf 1144046262788341966) (lf 1008911876090331200) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671480967) (lf 3539327) (lf 747687708834709540) (lf 10671480967)) (node (lf 846776247694688404) (lf 7822284261949826400280) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007699) (lf 1490988) (lf 1007699) (lf 1007699)) (node (lf 139104664330421) (lf 14966390792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080579607) (lf 13087604776) (lf 1099005863165591656) (lf 2080579607)) (node (lf 106115624304816) (lf 622620) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 14228570196) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 1044957720908464176) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100813465) (lf 123158390014048) (lf 12617859114) (lf 15100813465)) (node (lf 15772278987) (lf 8855193846986918133790) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 1116998272784728128) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 6125057697579801018376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170950) (lf 3539297) (lf 12617613324) (lf 9740205152083657170950)) (node (lf 128654337392778) (lf 92369177608216) (lf 128654337392778) (lf 128654337392778)) (node (lf 974931) (lf 139649252048936) (lf 974931) (lf 974931)) (node (lf 13577312605488242360368) (lf 9372026958916594040896) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026907785) (lf 107214598766616) (lf 1044926383753330726) (lf 14026907785)) (node (lf 66524279021593) (lf 9371873814539030609944) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 131953475846188) (lf 2056395) (lf 2056395)) (node (lf 17114783987) (lf 14161133582) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759285257) (lf 548908) (lf 93469494558756) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 136351522422812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 116561655005256) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 122608298721342) (lf 3285391) (lf 3285391))) (node (node (lf 10773348921001831055364) (lf 139650191876222) (lf 7674728336952530599984) (lf 10773348921001831055364)) (node (lf 100344827939109294114897932) (lf 109961766567966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 1008922876843917396) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309873) (lf 8560081958509419560968) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 81373255860236) (lf 1335435)) (node (lf 1035927981061849222) (lf 1080973874818842696) (lf 1062963873886077008) (lf 1035927981061849222)) (node (lf 53331750412365) (lf 864791194616987678) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 1116998272918945856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033271307) (lf 3457393) (lf 1062952875682791438) (lf 5033271307)) (node (lf 1369155863667154984) (lf 113259898847256) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 2023575) (lf 7822284270745919422504) (lf 2023575) (lf 2023575)) (node (lf 16577896691) (lf 1080987063388209228) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 12215148572) (lf 1098975076840013872) (lf 10134659219)) (node (lf 16980123837) (lf 1008893184392282140) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 123151745384492) (lf 778319) (lf 778319)) (node (lf 136905574121688) (lf 1004399484933111844) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10671579275) (lf 13087801408) (lf 130852890460196) (lf 10671579275)) (node (lf 40136939708425) (lf 927851479636181020) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 136353669906516) (lf 7047274535) (lf 7047274535)) (node (lf 3293455) (lf 15571083368) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 6493992581253686394892) (lf 9463472261)) (node (lf 57728185999397) (lf 1144052856904466556) (lf 129755526299716) (lf 57728185999397)) (node (lf 15101206735) (lf 8265042151815214858270) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995278) (lf 1135043457754038392) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 846770198366470164) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1135006072345427992) (lf 12282388627) (lf 12282388627)) (node (lf 14564368537) (lf 8855392010868080934952) (lf 14564368537) (lf 14564368537)) (node (lf 136905641320629) (lf 9372081028500401651824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117108257235091) (lf 107212987269150) (lf 129754989854828) (lf 117108257235091)) (node (lf 1144019871287656606) (lf 360476) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8302034753247350751392) (lf 1474636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065756268) (lf 116011094556710) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191075032088930599054) (lf 16644595832) (lf 792726996664057898) (lf 8191075032088930599054)) (node (lf 128107668906181) (lf 1144030862041055260) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 113261912948814) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 720657313366704136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 8560081960708442816524) (lf 13355786375)) (node (lf 792726454291169416) (lf 810734804546076696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 102762089264516544363790356) (lf 9372062969021915398174) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 1144019866924712000) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722761) (lf 107212584484888) (lf 103365100175396) (lf 9597722761)) (node (lf 1098981675319459988) (lf 9371810764144247308312) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007643) (lf 13825065004) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618382004) (lf 1004396184787566604) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10268893331) (lf 107214464679976) (lf 15973220462) (lf 10268893331)) (node (lf 106115489988768) (lf 16107044892) (lf 106115489988768) (lf 106115489988768)) (node (lf 1925351) (lf 16912924796) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 950367285460631602) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 107215270101056) (lf 7674647272159237783600) (lf 303139)) (node (lf 59928551710789) (lf 98966650060830) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 1008916279774150728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 7231862342004387381256) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490004103) (lf 3260771) (lf 8707800028486463782924) (lf 13490004103)) (node (lf 24741897609229) (lf 7822176175558769311768) (lf 24741897609229) (lf 24741897609229)) (node (lf 581655) (lf 98967321411624) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 1008916274136842312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879587977) (lf 900827138058944536) (lf 792727003643379754) (lf 11879587977)) (node (lf 12819341483) (lf 9298113859841822457880) (lf 12819341483) (lf 12819341483)) (node (lf 1810525) (lf 109963377180716) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 116008409301012) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 13087719468) (lf 8707655926492527198244) (lf 10330573028832560988168)) (node (lf 1026937276696404162) (lf 109963377180700) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693605) (lf 138551887888456) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 129756533588076) (lf 3350935) (lf 3350935))) (node (node (lf 810740302977712260) (lf 105564055633984) (lf 129754184122416) (lf 810740302977712260)) (node (lf 61028197523471) (lf 123155906297886) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742795) (lf 1144030865665278036) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 1044909887320424456) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p36522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114423353d390ea21ca9e8c6050cf64c8a9e7c4b1275e14ca9e6c1ab0f5f1eec3d753cb8326055c9a281b6a79349b40be53c78a2e1d4a9afc5dd26bd1c7e2d185870e3d4f1623a8532a7871afc367856ea78304c49b4c44d26d14efe15a8310a77b0ad418a53bb8c8219142b753b9899606229dac52127694ede466886aa6e714849b953b58a6621ac46693738f8a232c9b953b389964d729c8c52127214dd62899374a73314949cc419f833e034c0df5379895611349bc53b1a4ba4ebe1a293ad90e64eae43a8810a753131c2f3871ca74f21ac9d2c8cd11954e8e37a816d27430ad4174539f90d649729cec33702da49829bac32926e94e6e2588532a73312f428a8540a72f1d7c46588cd272b202c1a253938652148c9c8c505268e4dec4608473118621b4299538f8a4a4daa9c6c38f07994e2e93e8740a713230c460538790da49729c2c3b327072144412c8c310494e0693e925c90a722d4429537f8a1a4df622684a508c2173c92e537b8a421c8c9a3875f1182230c467537988c205f49bbc85111861eba9bac5210e464d1c46088c30f8e233c9b9c1b709021d7a9b8c7350de24dbe294832f0ecd4db642888c30f8d4dae2619350a6d311849b3c853116a1ef40d5536582c206229b1c5a30ec94d863a0853324fb49f4460535f8de214a42e8856f0e6619043b2535d82ca06229adc4510d9a18342b753598d761b1c2b7535790ea1f329aac327036d4d4e93f81aa8f77230c3dd53518a2e15029a7c87310ea22e29a6c34526971f14466880aa693059437e82e8a68f1c8c3a0534583564d0e3e29341919a1ee299fc16124c10f6e1ed84fc8c671494319533d8de24cee3689339897a1c620fac03d03e94cde17a84b702fd4cd605392ac8fb701cc3ed88bb0f094cce2d985b109414cc63088650a65f1cd4996c6fd0ecd4a7e0f58307253e09da995c047018d4ca645c88750f694c9e3db87d0a64b161c2f853238b0e18b2449c29711261f4a97ac5a925e94c863a6858f0c614c7e2d78650a63b131c25052bb8b5e184495d821ea6371a242c385a904a617c298cc60304dd4c5e2d4825325b94c5663482b518cd14ee244848b0a754c4e2d1865084df028413753118a2a11aa987c6f5261b131c2f6871aa61702ac13b53098a321d4a983c36307d60dea982d259018d207e434881ea6070e4c013530186c6116c1bc47d583be09e4050826b0fd622b43ea81f8a5ff1f4c4498298a5fb026c05e52fb8976128297cc5890be51c7e33d85f28c1f013c30747178e2e122c38f4887915a221a97bc1a50346009a97ac061043d1e4645e87908edf1dbc00452f383c20aba978c7db11764bbe3f88296a5db164c31552eb8cca171a453c8a7117a2212974d2d3053d4b9e1b1858108b60dea455c1e7009a0b3c10347a78f4e22b43c947f98f4a1ede45d87f88f0705fc3c187b68eb31dec45547518ea213a43ac438786d20e1a972c06509414b8e2d185f2a5c32074454c89911511dc6449888e8563045c34d81e5102e1dc43fc82b0a5bf079c02481fea55718040f192aaa5bb018410d4893917a1fca3bfc77f11254b6e45d87daa55702741f592ab04e14b660f380510b3208123efc88d0c451dd63ba87dea5af181c30484fca5ab0a64969c7db11761fc2968c1e70b2e1a84103800f05854b3e04e827b04d54b363ee87e9917a1fa2965c24b257b079c96482030aaa155c95e52c98016003410d855f04ed4b1e3058276a58b045c15647ff8e9a18aa3bbc7770ffd4b0e3fc88bb10054b061b480510b320e0a95fc36900a216641c247ab897a11b23bdc77b0f551f9e45d87e68ff7182c31643cf917a1fea003c1e504660f3c00382b0a57b086c95dc01504ed4ae624682ec8f2b21a43ca52b78f26206e456881aa56b079c028859904054ace45687d4a56315fc01c81f890fb1dd443e8552a55f02ac956c61104ed4aae31187e711762232319c515097214fa317c62f0aae18ca106c1e300b20832954c8cd0f894a9e2c585eea54b16443a75243885616f492152a380ae0f3a632cc650b823462950c26704be16342f7529f816213f294ec5af2537181432c52998dd21c3c1a488b3116a203a29dc5250a761d9427b8410a52f228441452958a4a1304222853e8bf3303460c85bd182d17de2fc85550bed3f8611782231fc14a4e29284c30a8149de2939276877f0efc1db84a0a523184432946138c2609da947c319251b1ce439b856ea4cb49940e3928b833e009a1e7c59f041d0f261e784890791183e1b484650b2a0e1a306c60f0c1a13f2944c4c903154a1e264818c8b9f21b42e6c8c310a1151e2e785470b994a16286845f03524a0e42988b50f794a0628381a90a6249fe3dd927d918621b2423c3d107dd1e063c08846a4f71304292843724ea139c29e5279828e062a23dc48108f61d7a93bc38f082d49d61c78525086e104a939c7350ed149c639787568caf3f9c7f982331fed195632b855f0ca949be0bf926d8f8a23343d6526b89960632934c75f06271f3443a88d4831f185427e4185831e12340c24311862613ec18852678b3a180c31f526582ce06740e352638b1217ba930c1a10381497e331865f2449497628e84a50a0214ca92dc4b10a5d496605280a909f9495e2b58557009a081a821c12305853f7e0ef81f49f6f3f7c01a802f1f6d3f7e821802b1fbd) (ReplayFast.packedGroup 6 0x106427387570c3219e42e0843b19fd52ae4bd897f28de342438d85b7295551c620d842f28e152ae29386790c321d5c27284a11a020e3c67f94a986e20eaaa53c6cb19d9522e026814ca8d30b64a4582daa88b5114671545786521ba4179852302ae12dca349456a94b20043bcc00910d21de2a3dc33928f55116a228ce6a947141c0c993fd8a464ff2a50c6d7282d527e0d292ad83d64ab2a4ec5870add52660ab817ca6ab148c9aa5465a56a0f22a22ccd91a16148ca0f887310ea22e40d9872f18c65274a4c81dd28ca14a4a2254658a46507c4398875117221ac46687c505e612bc0c9949f28ca5284a515465a93e5194275948729455196179832728f25192a51c523283e21cc43a88b905e612bc67e86e92945511617984af288a342414a85bf28ca1c3c19386e70ecd528e38785bf19ed527e1798d091a1e0a541949464a93b342c66c8523283e21cc43a88b910d623343e28c6305e612bc0c981b329320774a4f8cd729425244a4e54a182ca148c3978321056a1d4c353870d26ab1b9c240935505d1527e291941f10e621d445c886b119a1f1417984af0326138c2758cd7288a5274a43832728ca06dc240870f0b86091c66d809120015276291941f10e621d445c886b119a232c17984af19fa1ba419487630e1e519431a85b70b8633bc14684470d2d526e33d8750a933318ca4bc2f3226952560ab8a8088d714642359493825206aaa48c5292889523e1248fe4a91b11340948460a91701341015481864e521aa31c4c90122044408780a3018e012c02383c7093a061a685d4631a162f729ebc70f0c72520445b485790ea215a685c5170a4a318c66c8d0b26d60734a4493d71fdb0bc45414fe3a0263f8c1148fec907f233441f54898e5e0c8436587529a1733640d08c6327ae0bcc6858cf9066e521e397832127794f5e66c81d10a2e1494a0d8c6328f24f5a963c5170a4a07342628540830307ac9634179830211d40bc548589be13440d5540188a25002a31d46306423352a41c1c92739520633b889f9142227aa3fc48d093e1c62a3ec4fd280e0f72a3bc6f30ba21c52a31d46328ee2f72a3dc2b52691519628e9464a8ef1cbc19d81a1062a07b49578cd6a8e714a43788766a55f1bf495793e0a8c7518ca398bdca7ff132c37a82b50d960b6c16c93ff0e3551be3a8946f0e3150063649400a8e751cc66b8ce70e5e068418b831503da517c15f947702da1bd41765479852a3392a3bc0ab00c24b2496e8563004d51d62559420a8e70cdc66b541788a21464a0b546d82c214ac0e481bf031a0624069946ca8e349dc67f4657a34e092432b546f8c4e18949fa546d827a50daa31cceb19b2518c5ee8c6305e61cbc0d08315062e07b466b945f273a0ad405580e701da09dc2ab820123c23ff411c9182a8d721cc43a8811069551a6466880b115e1eb41a4870f048e05faa33c52b03924cfaa31d463066e2f72a31cbe1064e318c17981a128c6338c9e78a80a8c70c9c0e481610a56518c0df5465a75a507aa31c5210dd2035c63182f312ea338c10b84af283e21cc43a881111720d2438785c3048e08bc66d80911f8549b693681b6a69b04c40d548c18a464d32173c2e711814abe39a833903424abca2f52698a4249a2a30d4390e194e5e2909396a88f11340989446828305240a08026a8bf14ac0b681a1038d517624e849b05d1516e09482daa8b31b042b7541d8a3a1414391941ca8af1f1446581b709be1d7aa1dc50b28754cbe1958525265d0b9e46188b085cb0b9424f82e6a8ab1f0443a88c6a8771c8c374844d09521ab4a1d54538a1a04c40ab9378a4d349a40db54518dfa5092a27c165289b12fc0c454258a525092a25c4e909d60c52a24c44d288f1ab4230539d8a564e72a22c339265d510e28984b70d5a4f029a5c1b726960d22a20c339274150fe0489286a87b1494a0d543b88c2214442b88c310ea22c446788c70e121d7432e873ca87317344585437810a01ec013543585520d7aa19c6e926f54d8628e84af0a0a4d82a18c44d06e21172a17c8b10e19216e466885b090550b637b86fb0add4eb69d68348a857149422184c10a79204e40a8812a853234c422c8a11089509e09886ad26f150963948766a6131b5c984542382521a9c16d5421826205f21adc31f06b5507e25785070a6550763af93a70a65506e2248542a55f4abc18b54198a560cec9305417828e11aaa0ac4b30b7a1c3aa09c2b505b514be256842f0a5d50462d485f2a81f110420b540d8dea1c62a05c5dd280e15ba9f6c31f27d950264028553113221faa03c6250e5a1d3a9b9c58d04014d060d5934126e5500e2959402a80b125c24f9403865a4982a00c51908d54e6e283939aa78b202c40888cd10ea1f1443993c5036d4ffe2c6814304054c462289310a7fb4e6c0ab8877036e1f3e40a87cea7f713ec3a953f98a0e12c49cd817d27ef21bc3d8c8b50f614fd637986ef0add4fce4669372a69b4d340db53f1918623043a153ef8a2e4fb63978752a7d7202c40888cd10ea1f1443981b709a614ca9e7c5210a0e4f3a9f4c529066a070427d8766a76f4edc3e253e78e661cc42b753e5808e052c9f1c01d018d4eae22a87310d491eae22887aa8f9b1f349d58346a7c314a439a833b0ed94f7e06d8412a7bb114423553db8b0e18aa9ecc0b503594f5e1559114a7ab)) (q (ReplayFast.packedGroup 6 0x218a1eac8bb07a91dbe45d876e90cb22ec44a479991761e622a9c87f0aa5218e43c855290c322042a9485f90f6154a270c86509c1217643384e090632184270482f90c61382241c85f090520b642e848287ab20b41ea47a3905e0f523bec83107a904763d1811c80131df400447738ee60022107c1e1041d14be28e852e836f148c0db45318a3a14c23b1c5210ec54d8e29493629fdb132c7f654d183b650f29a8c52926a14b9e01d92e6a5eb07a497a531983c64c62985c1eb26154b760f492dca66b07ac99a52d185964b42309c1eb0c2549ce2949272840f079c103420583ce08121bfc36906fd0e161b483848d4b1154352412788ae049a100c1e70401080e0f3820283ff079c0ff421d83d2087210fc1e9043d150e29285428a8314942a0453f8a4a14fa29ec5250a79086e0f4821a843307a410c421783d2085a237c45108dd11a6228846888db114423643dd86da0f721c0c36907010e0e1b483828827149c20945458a4a15121ccc36b073109de0f58276882b149c20a44118a4e104220bc527082d106629384188edb14a43b647658a521d923b4c5290ed10b0e0f682c2a08707b482154cf82ca49aa0e2c52b038906fe29581bea4c314ac93041c18a5607020e1c52b03851d9e29487668ed714a43b5545f866e517aa39c72928e553361999450a7571bdc9d5531783d24c5aa05c7190e2e51dc377940a838f14ac0e354cb885a186c92354c9871e10ec1e654c78c5e186c8ae525b896214740bf93f724b5531626385e70e294d8e37d936288cf170c23354c38c4a50b2a60c6a70e3552fe0c4818d027e50da0cfc52b033d52f619b816d05d14e6e463883b90ea20ea45cc857118d20964128834916f05940c548298de21c6438e86bf26bd1ed69c183aa8f6714749cd446788a201b425b82f7116e120423e817f0f661ed44508875105222e41d7871106de1a9c23354bb81a6035c0135447896e144ca235479896e0bdc03685c328f152e61e483c70b12169c2f854b782c25062299c51d0a6552d61738740916f114425b82f70b864ca4387847f116e22e4450887510521ed41d7817906de04a42345329896e0bdc03685c302fe4ca438754b3839a4e7299fc525039a4cfaa58c8b10e1152be0a3944ea95b148c0ab81b6a94f108c439537383ce4dca937c4b500da49baa50c1290311526e40583468e5b1cb4395856e904f22d44135495a9361c5aa37d3f702f1515e313945690471b2ca37481590460eaa3e1c8150f85345e28b8d16a8f3505c0bf54578c4a15baa29c5172855511631a85b70d2d508620e8d1ea8370b4c0c448cb919a1484465875ea7ff14949a847fd915a1ff29a7d34f0e1d4f7e37a93b58d961c62996d3b508ea11cc9344fed8dea1c7268cc6cb0e2d345e29281d12835342e295838f08764f7a543c4bf29412146295833d2659208e41f882288bf113422f446b98c61cbc685846b0a2e33649ff8851098652246958fed150e51e468b8d19064e51cc67e4d1982ae064c9a54d17a7fe11ac428851729122a0a543cc631fda064c1948cf7052a52549a5485190a2318c66c93ff150e11ac28b9421288a13042fb8d171a3234d42e082ab23c5345e428846b0a2e33649ff9421288a13041558d16a88b149463185410a7a041408084450bee345c5478d191a6a01b42e08ff69a2f17dc6318a871a2d5086a3c8c6290a3318c66c93ff1a1611ac28b85251a56122c25c8851150e1cbc66a83210ea61a9c36186d528421d944ba89792775508654994531a592146235851727fe34ac6318cd9150e2142695c525089214f2543c2f305e22a3a428c46b0972128c28b942b27fe342c66c872f18c6508419087530d4e34ac37494570e1a2a1c5458a891162113428683711186214422e4d2b951e514c695542198c62a0ca2b8cf8a6d714940eb936aa697148c9a5541789021c3aa00c7bb10194ffe235926d898a149428b81d70a81345e9368d170b86478a936c5bf23f934ce2df85c31a2d21ce1c583b08f8b075c94a446b9a16064c631944519b221cc9368a8d05e2055c69987c5119a1eb43dc93ff094612ac69384510d92347c288846a9a67064c29181b71a0e0ca4a488d32a7ff50840be8d2702524da625e9400a4db21cca22926d094a12c45458a830a325222936cc631a16511466c88730a4649b4a48936919fa2a4c19086cb056a0bc40ab82db02524fe29b4c6f50a0e064c291872f065214cca51886b11ca2a0c46683210d960ad43e282d905b606dc026815504060bac2aa859304361d5c00b8519029949b66858cd910e64da40c9944518c6529c3978d0f28e60c9c4bd84c70a4633fc542806d05e2055c936817ea6d30ca4a518a84930f524466b4873a88a21cc4c38cf506424ffc6834d058a1a4da2439d445099621cc2528cef281a511443984a519de132c67694171a0933ce265871899df1b2c3648cf290e751146858cd918c621cc6778cd506420ad49ff94ab83ce0b62677c1650a0e132c29186a70d961b24679937f089a14cc094886d0316230c048885119de11741b88cf0a8e31c742d384a090e7132ca53872f19da0c84a0b8d0510e6343c4bdc6f10e3121ce283852312f625fca378d090a6621bc45a882710e621d4451886b119a232c3e2829503260ca40db81b902aa11fc24080c90ec618d431c8d030a4e51c4a55849b082e) (q (ReplayFast.packedGroup 6 0x55417456078a0214c2b02c6490821580e1b89214ac03168c9f355ff893e071aafec7670ed625ec38e87330e6257ee2d185890add57e630a80b104ed57de246848b06564e82afac1a1290d522e15a948705b60b64090948aabe7012410355f18dd21c32af7c55704ed57b62ed85e50add57ae2c795e98c0a15baaf3d2cb0621579615a87350629578e39186e90e7a1c2432e875cabc317b438e55df8c362d12aeec2030016086aaedc23923cd57660e78be09a4f576454584b11a4d576625584a51519575e41087d8abab47e422d90c4aba71934325856eaba316441c155cf8b7a12cc374852107a20e2c31c840110862114ada88d309ae1d72ae6c193036d572e1cc84a0ab930dc491f55c78a12211ca86845c907720ec46a543988ba50e4384554b90862344aa555b5904e20b41d881552b69571641688d0ab870c84a0955c18b12498c2b086dcab7f16541bf55bda4fe14caaddd3d30a6556e63138382ab6f126c1e655b580ce0632ad9c165031956c61c78410ab5f067c95554ff8f764e24a7f55ad89b60fcaad5c835104e5372ad4c1930355020604081632af5530e31394c2ab4f012c1c055a5893e0622ad1c5e91a3156862ca8384ab3f0e2ca6c559d8996566e2f4871caa171404252842906e2542aaccc0d9004d565e2f48716aa235444230559580c2087aac9c7072261564639783210ead1f7e43187deab1f1bc438e558d9106171aac5c08f0309562639495878de21d92ac2c08f0319560e16086a4ab03122424e818a8efb1df4004557f8bc615baabec155036955ee265818aaaf317ac22382a7079209a402795778b320e1aabac49f031955ce4228870aae305840c6556f883e5362ab6c5e7079a0f2424d860f298955ae1938766aad34e9441f87230c721d7423e8406aacf18143165565908a234c3b1538586e214249c2845ea8c35184230556380960e0a351c6a3208550a620094290eb9558624f81c0aabf10e4a9554e9a9d21182aaec8390f7d556e2f685e30705553e39186e92a9d556619d95578e6a1d9aaaac6a70e315236353948caaa71c8c3ae555189021c32aa7c6390eb94dde9bb8178aa9b1be415c86a4aa971004aa4c4db0eb9551e26f875e811b02341be83c6a60f12e4983554587ae190c2085543856a5172aa0c6430add54fe0d0953d856a517c18a83110e724c2a43cc5fd0ae617243118879110954ee39195398dd21d72a9bc1a1038d54d600e814aaa670df49f55383a7061172a7dc16929f554c605592acaa5f116c384552d8dd21d7a306c60d081a0f72a95c38f082554a61b89516aa4f1ba4a0e55258716100a42fc5c710be2212a91c045070154862c7862a8147028c063551f89861512964c16f25915476261853caa37055c0c981b4aa331c8c39e55178a021ab492e95158b9e1172a89c5070a66064c43592a90369532604984c70bda5322a88c5cd10da14caa87c37108be0fb4a86c83910a9542e22f85cd2a1321b429847b58a120dc43da845eaa0f100433887818f02228a412c3ab104a0fb2a82c6e92a071c8c3af5501834206faa7fd4850e81535626385ed29aa0f2aa7ec8c50e8153ee15b81268dcb16541c146df8dca156436f542f89561ab4285846126f21734240942ea5ff4bfc7ef54f987a2100aa7bc5010d5a14c42e78460a9eb059c09354f38b5e087aa78c46f25820b7aa07c7290ed12186288813128ea0dc4a0747058ef22182241c705090553be37e8766a9db162c1c154eb8cba1002a0bc7b1106a12dca0b9474a9d34ddc0bd48cd81ce021c46654e7814e031aa6ed4dd0e11539630d8670a9c716f41d954e18ede1e92a6fc0510b32081aa6ec47d0755536e3948764a9b30f4420054d7856a0b92a6ac49b0e35534e41f8400a97f4f549ee81490705507e0278382a78b4f14060540fa6ee117a9fcc63908014fae2f683c8a797162c1bf53c58ee61e4a9e0c6f50e354df6020804508d1017e0b7805f09414d6e094846ca60f145429e52cf809a11b2964c169004d4b16210861b25770fb4200883f10654ac635e935aa55712fca5f52a3899620a2942c51d27f14a0628e93eaa4f3148c9e552658a1a4f027f0c51d2789233629592649187113494248bd8a3a4a0245dc50126f922d614192aa9167149ca0741f58b0a07d2456c513268d228628e941e84df0784137489b8afa4c1a44cc1eb257522561168fe0911f0794962488b846a4a8a440c1e3259d21fe0f592c890f7077c9584875897e49e20dcc523037108260f082088a6f147429b42af83ca0aba159c1e505650ab60f282ac84170784105426b83c609aa138c1e304e109b60f1826c84e7078c139437786c60dda1bcc36306f10dd61b1837486f70d8c1bd41f383be07ca0fcc1df03f1100e28f840288c31134230445d889a117229ac51d0a691d7e290875e836b148c0da41bb8a4606ea3b0c5210ec11d76290875c880f147c20344018a3e1002202c51f080907de0ef81f683e3077c0f8485d90ea21723e0c8750f811dce45687728f1322b43c4485f917a217a40cc8bd10311f4e45e87d290f322f44474839914220e2416c8b5105920d645a88b2905f230c417411d91860472418c8c31069202646688308efb20243be48699012226a433c80911152136404884c90432024410479f90d21e7a3c5c8690f15201644c88048f5322643d448639176) (ReplayFast.packedGroup 6 0x155c2c996e12d935b248c956e3a31609fc83656e18e520c7c3a984e7284a1bec24d87692616194c20996a9820a450ab3ac557063e509437b8729299a1d543a886d52d2e59d4b5456ddadb2194aa16c31f284a1ca43b496dd28594a96b7092a520aa0a0482052a585064a92b70d071231e09fc8e956df868207542e756dd8c0a1844b4b8754adb75a5c3a956d981c603f420956d7801a00740a656d58016005c0a656d38cf64c92b68c0210026031ab67c1fd2d9b1b5416c56cb8b26080ab64d07704fe475ab63c5bd24515b160ec93fead87165c10052a5851645ca369c5190da64a949ea56c1a4fe06b2b5fd181208e0a248ce56bd846a458a9a7c4af0b7e4d3c29956bb84ae07fab5cc01d02a15ade2c98200ad6b011c0a855958a2202ec0d741b18b5e56520d3c1a709a606c2b59c5190c4e1b4c3a756b18a0614c2b57c04d08dd5ab6026805108d153862b185690ca50d962ab86528337087c37d85af0ed904ee01694ad037613640c9819b03320154416813b06ca5382b55d1fb01f6418a67dc327294533c667d861d0c3633c267dcded0c3e33eab1ed63d10d95aa61888315034a09dab53c5050a615a9625b817cad4712e428a8540ad43136c200569faa9e350241dc3d10c720fcc41d875cad3b163c36e5699a7aa5a649ee569ba7ba4f540919699809e052ab4bc4e909d60c5ab4ac4470bd60f32b49c3d9004d5a4625d83ccad1f09dc308860b0d295a362af85eead1716f492641c582ce0712a5dc72d0ea91a8e18b86a306214a2e2c38262838b52ec0b381c5038605ac9455689810e01f40135687809258eab42d64f1bc95a0e2588532a6df1cd49b7410f8126043aa84c5c910ce1f62423c3710a02211c4189508ad0317ac34b567f8342070ab3ec48d093a0f2ab3dc1571a4d59e61cb80d90825593e049964e82cf06740b381c0aa231404a8855d7abae0ddaa7ac19d29e959de38682e70e8d59d6161801d04ed59ce2e4967180e659be3c58888acdb107cb35c3d10809543e31c8762a7f310ac1e8838b27f153ae21583d129d6543ab34c43f0a852b8625484b315c155860ab8b16a7d355842a0848b091a4fa2b33c43f2165558627584e9066a558419a8766ac3b1864b0e5665898211142a256638d5a4582b30ce0b0b7a379ab2fc131217959760c994acacb720d438756598982110c2a256578ace18b2b2ac6df22c1594e9598792aca318843a1564f8bd6111c1e4564d8d5a37dab23d6472c9e59348e0564f84f20a1482a564d84fe4172b23d17b2c8e45cab25c279050e474ab24c28123dd591e13d9040ac8b0134b21c597040d4e162579384a793055c9e494acac831344299563fa74e14c29c2c4a9096e2be22d3c50908c116962d385a509413abe215938495c7129425584a715c52bf657e84b11d5d58f641883f2aa1b14241f9950d08c12a3e2c48a8e99ef33dc298563b8b26081ab1cc37108bd58de45c9346ac6b0c543098310ac67003413b55c786e2571ab18c0a104d558be21e8542abdf029caf7562d874e4532b15c7e90fe556a628395a897db141c5f688a0ac530254b13c165250d173e2e78ce0ac4b122429e5623ac2a0f12b10c7670ed21bdca6193bb2c3f1b543a8544b86560c7415a944a8b9f33640ed85ceac3b18d434855e58f6251d2aecd3cd02f5173e2e78a80a70f1bd49d44cf7919621aa43ec5d10e2d173e2e78b3f19b221f4a9f8cf682a71eec9c3414f82a6003c0a7553f85524abe18f8a9099ef341c67b8cd89a4f04c4942487d90fa33922e7cb3f10fa33642e78a8097cf1ab438645cf9a4e173c5f38ce897d7131c2f383c497cf4abc5f38beb2bb14abe957953f2bb333d4195831d05520d5aa9fcd27255e49749a9886d039e5792957cce319ef4d4caec45cf8262143469785cf24ba21b467b85cd08c21a9c18e8d09065658725f5d25d26a62faa69bd35f0e2d34362d4821e8b9f173c69a4cf98a1a49745f6c86d0f7656a25f5cbeb10d9173e69785cf1a6d2f9e6738d071a1a173e92e85cf288d2f7e16082b50dc521f666c81db10f92396253950e90fb338443e8a8080132084004487d99b2073c59f88e519ae349c67181310a1a497443687bb0b9a11843538cd9065656a418f948b17bd020e04180268f4721f43d14a9186560d5a547c5870ea12a3615183569507161c38b48e59a4e2cfc5468a9119c23364b0f88e517ce54fc67a48e599b24974435886d10de4e9441a88e517da54fc67d48e5a71214345f588e514b62a3c35695e315062a4c18e92ae97d71734a238beb19f254fe198831d2a7d587e6838d0d2c3e073c52d561fa4ba21b42e69447039e2faa548cce115022a346938b3f1522338c66c87b310da579437a833102da0ba415a8cd4abcb143409885cd08c21a9c5ef832b063a5872548ca8d2bb23362546cb3f2c3e338428695e5151a2a4454786ad24ba21b49c48a890c361d1aaf2d35319c5527e15a87352bca1bf4188949f0ed94bb630592ecac3f338459f8a8119b2335c37a832b26a633d418e95f7056a0d5c38e82e505d20a8c2d4816f04354d4e098850d03264d4c3d9561d8dea57dc15a871b05ca0b6c16c804d0b1a093c101561b89ce14f2b0bc3230d960d5cb0b8750ac33029c13b56178d121c5ab0ac045070d584e1b684fcac23165c36d560f854a0d5ab06c32706ad582e9e9925cac13)))) (q (q (ReplayFast.packedGroup 6 0x5cd427683411e2e3d647c497851e7a03cc17f84ef1e9e0b3c1348f3904f2318a473c91911ce24fca518988911707844454f49a64e0aca793c55f04ed3c7e13c8f269e3b00440634eef80925b2a770c55704053b162b885850b063e4c02583868fff1634278c049040513be24c84872f060622276c4ed1df23b8478b8ec506825d2c27884ef0a5214ac3ff8eef01ce3d24b994eef8a4a12642958487059e5d4c0ee4ee19dc23c5a762cf171dc23bbc78e84ed1df2039c1a08525093214ac2438f8905fa07740c582cf05a63b1476b8f391dce3d947d7802b2eb607c2777cf1d09da0d047708eef01ce5ccc7bb84f109de14a42958f1f1e930b2418c8f6d2ef60cfa78fc0e71d8a318cbaf972e9dc313b47704f1d89da3c5cb9a8ee181da3be276fc5a904313b7634d82b28fff3b743ff8edf1e3e09ec17f8f1c9dbf0a1413f82ff1e913b767708edd04f23b9417f8ede9e5f3b943ffc7ff1e4d3c6e00a82768fff0a147aa44ed9e2e1ffc78d8f2f1f0613b463182ff1ee913b67c187ff0682032427884ed092e14a429284990a56121c19f82fd05fe0774b8782eb01663dd40c581e90422050c09e8979004d3dd67ac8ee704f63d3a797cf1701fe0d0478b8f831e5e3c6c29284990a56121c0ee817303160b4c7738faf1e723b5c2c180351f4e07da797c4f109de5d4407f973305920c6496597589e373e0c78d80ff06825d447978f74aea3149424c852b090e0b3cba84f1b86821494295978503ba3c6cbc6c499090e0b3cbc5818aaf0b5e147ac570f8a4a14acb8748478966211abc5c58d2f155cce29284990a56121cb99578b84b65e260218202843b095410e5787856a0cfaba8c1dd01fe062a3ffcee70ffe5d2e7c49735ae963d62b87c08f03b93e9e02a8f9fae6a1f5a3ffc0ff1f065c3c7ba803506823b5c11e80552ea201bc3c387d32e4607dc145827f0ae215e42c18fa71e9e3e7c7d7860b0d121ffaba8c5250a565d42b9ac78b00dd5c3e79c83410a4a126429584872e693d463c587d69e47157c3164ecb8f32033a763c27b2e1d3b167658ec51e3e08f47634ec5848608dc7624ecb9ea23c8c11c8ecaaf0b3dd41228f9eaf0703cc0c5578198660dc4616577f8fa21f9c98c48b58afa22d210ec5a900ba0872bbec60104e15dee24b849905da0bac185972eaef33cf478b57778c723662bbac5af04315dce31c8b5880c3018410b53bd8652353a933c3fb24cd3cf6292852b03b93cee27884ef27793cbe76b823d1e713c6e7978f1b1e7a3d44112823d1e753c6e79782211e3e3c8c11582431e365dac7624f3d8442088c11b82391e7a5dac7654f3b84423cbc79d976b1d8d5dc602e821aaedf017410b576dac560a72bb5c05d2ed316a410d576782021a5abb2c05500dd5d8e3fa92b32e455d8696d9742aebf3db4073825eaebb12b47245653aca602f2badc69b0fa21edc157575989e213bc24b8529093214ac18a82eb067d5d5e10d801b0add5d56391932caea7039c0c5575182e60772b9fc0572e7d5d3e128805d0b5e086aba6c0a104e15d2e1a18f74ae93015c10755098c0609c20f9c5790cca1674a8481f2ae8f1994ba2c59d0b915d0e02c973eae5f14a4295972f067d1a7634e8119033249a2ba0c059041d5cfe2d0820eae7b180cb86573b8c065c9ab9cc0590b3e083ab96c6112e595cde0c9850703515cd6167973383160772b97c4f109de5cbab98c71d0e3217449e156ef8da25bbab03c4a52c0d5cbe15a8318ae5b16bc32c572b8b925ca643387e4ae4f0284b86d70d052d5c962d792dcae4700d40f84f6d8a4e14ac055806101b93cbe7978f6d1ea208ec7915721898a15027abc4cb0e393cbe7978f57047e3c7a797c237048a3cbab8fc2d908ca0b5ab8ec03706ee4adc05f571b84f25c660178fdeae2f182c98557158b3a5c52b87c09d2e1d5c562bc95092e2700d47ef5711a5820e0c0228268ae1f180c14d970dac5609c2969c0590b3e0a6c969820eae1701ccb84c8210f195c1e04e827088070e2c211840285c7127c3b287670b5e0b8c10f4e879d0e3a042118e9a9cfb10b473e4e7f8842109473f4e7d884e10bc73e4e87883e10a474357058c0a18a2b81c4bd0a321b249ea570186e210ac91c56ff8c8e0e5420843c18782162c0228384addf132c0a396ef08d95bf62c3858f0e295a9e25696a6adf712b429b56f980c2066a9dbc47108fe14c49db81b6adef109c31c96f70eba11cc23e85312ae61002b7bc8d311aa21149e9840108e214c2b7ac4bf010a05140c356f3a0ba45ec14591eeade3178c38d52f38d364bcab77c6f502ca1c6c0c596ed808a162c1e08382add7182cb72c5930c595b7e02480c6a85b0c7cb7296df285a1ca43aa856900425ba613b9696adcf0c7c1ac56e5adce5b7ca1694cd2dca27c2b73c31f0e521da433f8356adcb5b7ca1685690ab6196c31656e18a320e1ab6fc1eb063e07b418856dd8b2216543a84fe7974216fc59748478852211a7eccb390b7a2cba63ecc850b7a31f27ebcfd9047608bc1238fd69fb33f6412082291fcd5af6b6e91f29fb35af47ec56dda3260a1483b542d863e50b41ab54c3a3a2463413c91eca85b50b4a618729284a122c369831f1a675b7c1ac4c6598c634cc6328d34aceb010404b54c3a85a155c18f94250df6126c39487692cea530c2c7875309ce5b7418f96750b1e) (ReplayFast.packedGroup 6 0x602621d92768813102422558078ab615b436e57df8aaa5f7a380c5630ada1c047f358058ab6158c2f7580384be4bd413455dd8ac60dac2b4836d2bb96006bb8818ca8c312a4a3057ff82ca0bb2b26d64d22c155de0289576affb0e041bf92c1008a162c13456ddadba0dfabfdc04d04095fe62c787faafef1c3445792a9274a551ca5657f5809a58eabf9c55d0ad618b2bf8c2170432018c99957ef8436018c17457eda5921282b2bc5592cad5fae13495ed2fd10fde30f915c87e30fc426783f6a9e31b5ca7857e984d2097c2d49262af870cbcbe18540afcf196c2df8c7ca9db0eeca7657e589525122bf1c62f22b95f862c385ef2fbf157c31457dd8916123417457cd891a122c175974b2f995f5e2ab85670db95a76beb969ca9df2c041b88ae6a2630ccca7750b7a16e44c2278c59709e142de85b81771fa15eee13097bb04d15f6ebeb97d0afb31bf43b54487890e13f2bdfc6a12f7d5f5e2ac85670c513a2625484b31d115ac620f96b0aaf3024cabc559981aa5662beac2a906b94b6696c83c8afa7165c10257d18b1e1b6abe7c7290ea94bee293838f25f55f361088026af970cbc93957c98d5a370295cc48b2571546635686212a315f1e2aa821eaf8b0cbc1ab57c38916555abe0c38f07b10f7e9c485cd0a1e12a4356845d07be4f5aa8ac42906e2545429857bf8b2e1b72bdec6ad1bf153c6a7893dcabcf0cac15a835705ca579c16b43df87be1cf2a78c4bb29e15eee02e821eaf73079c16b57b79df21d7a9fbd49927ee5a0abdac29315015ece2de95b4a533130421b938c86930ca41a4847525314d2e194934b2f5f4aa49d297aeab5b0ca446084df272d491692290cd08b648e29cac4d12b594d2e17a939486931ba419483492696202c26f88ca8107130421b838f078a0f340228082af63186c39f57af86525eb6a9684df29595eae95493a50372137ca9657a9896e0bd438757a78baa17849f357a58dd2388a6eccdd90d5a37427f3c36b08a612827eccfe70b863f62bd1c5030a5d5e8699285871e455e7e15d979aaf3b155c2af85f4af37057c09355a589165692ba5c1ed03d20baa4ecc16513b20632b71d1e923e2116c861566b81225d2cb7154d3879a0f1c1c3c58b070d4f5e2268509105d1c4631c87110cee11c4a69889ca70759ac3c086768e231ba49eb4079a7060eaa03bc1472b15000603b800100f11c2e38584730e215e660b29584af2f02540c257958dd20ca49bd552b887654aaad5c42107a2186c2de95aaaf27186c2de842b07a20e2ca8355ab8966143c35683712b5620dc1f6410f888e043ababc43f0a7e1224246841309f206fab8dc5092c7159260f4975683e708ec0f952d3845e4b4a757c4a71d5d54a625695288f6b129c3da4e879cfa3a1a73fc4271cfd545e11c971a95fb09e4b24444fa70a2bf2046c4bb01190f562529516823b113c08e436786ce0f529bac19326e95d4e2949752aea30c8cba844658b2a1192b69c5a32da50b8e03182e2af23029cb6f56bb80865aea570c4b715c157d6261897a83eb0cdcafa41df83be07d244dc037113550ee290943a839705840e54f5589723d52b62c4c52d894fa60e993e8ac8b0b54b22578f8a2e5472bc6c72f06424c229d5c2bd2755509e2899426af0b18e4b508760af071c8c194932caef71f340dc5693882e10541cb9692aef314bc2178871113e19e27bac2b503fa07ec7ba575f83b25a8a0e5c1cb28051da637d86f727ce4eec3b452fb88a24bea306c42307161002056c4fd015a1832a20c6fd288121d60b2809510e94aee1e892baa58b0f4428792c4aeb307240b0818d033e50daba9c45306d6132c37884a0aea31b2c3a849d989160baa4e8c9d10d5a2762ba5c5630ab617d47eb85f0ae6b023c2f9483b884220eab97c4b90a2a4f528b6c36d0ad20dac2b1843f2e5d404e1b4836b0ac6156c2608445078a0f1c04985f09fc7404c7f18235048245b2b99c8b90e7d5cbe3288410ae1f12640c655dd8ca210628dbc257040546664db8639138d404e80991b7044e46627ebc4472c0522567eb95dd112a45ac11c8feaadc70da41b584c9079559f6b3e9286ad975b8c8e756c1890206dab52c30d09f958f63978754a4cb14a4229836b14471bf49324a198e5e13f250bca17083e10a450c4a179446108c50b56058a06107c1e8963d2c0d580e1b4836b012213241e35067888257f282dc41d2c05414e82d906704fa414aafec36d06d65812aeecfd71fee45f411391a697d70da41b58beaaaff1404b609606a9ef132c9ef54eb84b21ffa993c4cb08a60dac37a926582ca12827d7c0bb034d3e9e0b682ec9f2728041b88a089f1328a4510837114693dde17a96a49eeb0b94108821325ee4a3418a43d981aa0f642094f6dae0a18a430387649ecb0e2c28884b506e204c422f87b5109e20fca754f558a2a11a2232c46507093d3e2ec957e9e9712ac932474789861bc4afe473f8e7e13443a34f3d898a4d4278fc4af29ed3be626884df27f93b5e7aa8f1f1e953b1602589c18b220e1a4c4c56904ed0376005800d01b924fe4e089c30add24662d4824b0b1a5772276c4ed1f051f560f681eb063113be053818089db13b427780f91e2d13be48c834109de5e34bbc44ef89da0d0424c974b05fe3c5c7ac8f391e9e3cf407980e109de21d476b8ef905a600bc76287d49233)) (q (ReplayFast.packedGroup 6 0x450c17f91112b16023c16982cf1faa458487585832a2d34065de8ba506e22ec25dfc1a32f3d04d609a913505e631d234ec2ad0d3a0aba5dbd13505ea04d45544bab81162bae0a181849103220452cc1351abd2956c25915c914b0a5463a4881826a218ea488db68ff3218c45247a78a2202ec0d6439d867e451a09dc049014e3b8413b4135939e0d040d9839d026a1d6c19491471e261e9c09d833e8f4f60f446b881311aa4d5c46793890f761c8c194852303264dd428981ad30e606dca5681b9105e0d1c35687430066026c144815b07c61dee09c87a7018104eec1e88d527a6595446785cd027605cca57877b26ba42f425182b5176e44a428586ad0ff211723bdc12930fa2eda09dd83d11aa4f4cb2a82b52252079409d8a54826f60ec1a24135873a04d46ac8135073a36ac52c947b139d04d652c84af0f0221dc4098135026e2e2c5f681291a1e562c64b82f3302504de5a88bed025204dc179958b18d104de5a884af0f022fb4094887710260d1419395a52aad04d6257878110ee204c43687bb0a0a29644e794af02ca51ec15a9129026a064c5f681ad228604a444795a50eee0ba43f6832705fe0d1c4409110826b12bc3c0886d0b9a14140b981352fca2efa09ac88f022e20043bd8137026a00ec1ea4a59873a29646ac8aeb14b22eac54b4bb981762a125d5c513095e1e0443687bb10ee204c43787b110d64aa417a8b7f82ae4cdc033983695d72d4452cd88314b12a4e36286a494b30e74a488b05152629623fcc03b0ff12a4e257878110da1eec2828193035a2a4c05d8af28e1b45848ac870722690e762918aeb098a3404374983d119e234446a87bb0b9a20d49ab8bab1772342422684a90a161ab4bf2845d0e121c3409482f326ba06240aa882d16560e74bcb8b7e9a131314c1e88cf0f7623549ab8bb9089218cc5ad4bb98652144ca504bab9a0260f446785cd06521d6c57584c5068206ccb519721228e13fc5d597e502524d7419f4babb07a23549ab88cf27121eec391832929422ee4c458baa9a0b1314c304d0195d6273c6808b5128f62d923fcc117055a1fe409a4d0195d61314a13819330c213142a286ad0c5e12a46828129030a13149ae8445087e562c07b87030bee340468198791c6218748aa4d038c4202ec81b4d0199fe342468095ab1a05509eb518aeb139e368ca3d8d568a970acc2a581f895d7509c57582f530b52baea139795307a233c9c487232d462bacc228a8aaf2b142c3569794b117186c3a15427b1025a8c5558b6505ea055ca138da2b113186c356915d2fb64582c43c2930695621630e873eb1070bd489a582388422d6239ec3ed30461cf23e6c7cd036d620689a82f530f561fe29d8649087a139c274841109361d92c3dd491152d61d613b831aab3f1074acf49cf939e352ab26c4af06521ba40ab97af1df221acc3a9268939f1c0cc3d983d11aa4f4c4e7965530fe1b7cb26587fb07a23549e9965513a604ec55c88cf0f76370ca278b73025261cab2ac4af0f01273ec3d9655139e1314c1e88cf0f7636f40b2818902522db4c39c19330e561f628597e4939f5a8c4e786ad26ea5fdc52349cf939e04ec55b587bb0de3532c1bc193035a06d41a580b5306d61e6c3c8e810b8632dac3cc5bf0b7a32a2c3bc12917d952860c981b703560554a50587589a614cac39c51303551e0628285328cef19dc3c08406aaa311d4aa8583bb0762302c38c2f52931596e240965aacab61bc6a5850f2caa5a8cc3898730326370cbc18dc8b0e361bcb2a96a31a96143cc38987396e612bc299886b274a60f45bd5871b0de5954b518d4b0a1e064cc3897831a9961c670289d30276616c55c82f3097e5e64641586fa92234e2c36c50f0e86136c1f6586b888e1a62c34c6e72aad60ee40784753075619ea488d5eacab59546a15865851a1a42c31c295069561862248544a9bb10aca6e585f969e61760988a94b0b71ba41948723272d61661948d4cacab352c35687032ca953e620f94f8b0af0bcc647471187a20a543884c8185e63202c2ac37130a9537628483710b7a5372c2ac4a90a121172c29c47f036d614630c8694b09f0bcc648584d8dfa0ce43b55237a46e612e2c8837ea9bb12cca6e5837819260dac24c38f0876534ac23c165012a4a22c22c50f2ca11b5636a86c30add610e259850906e2117438383aab08310f49835439895250e2a54c42b295160fec1c8ad6a9bb117442a85cd252e22c4a6e470b8b7e1c2a30ac32915550f7630a83dcb07b0ca4a82583b906a5542c1cc371304d0fd69cd83f4b06f0a34083531189724c42bded7bd1c1160d6260838f086e0f1a981c36b260560ce9c4873eb0630e8441656398a1216f4b1c87b50b9a11f44589414b05f1ba4737582d915e5052c15c6e92b59588e21b838f0982588c94c58298f221e1abfbc2f5096e1ba419497f6b04f45249e5914e8a77192421e962f0a7614f2c12d3bb0ec9608e1b786a72e5d608613c9192b03f084c175581d8b0e17bac0dc3291c79606644580570fb5605e6d2829319c560566d2829518e1604e147834ab0231ab43a0580f8a1e1884c06c3451182203426f93f0b0170ca46d5578786325e1c18b57ad8df61db20bec7790fc504ee17a8157096e148c37483290e461d7cbd688d111aa22bc3d693570e1a4cdc0be86ad02755eb695493a52f59) (q (ReplayFast.packedGroup 6 0x4a54262853f083610fc3888193174e145c262853f252a50f479e8b9e974f32cc6558ca9195e1ba419486390ec6234c46a884526ae614ca6c4b9f898a2e9cad98103173e479a5d3ce2d069238a25cfc2951af51c465d38b2f17423f645ce8b9f05e61c42636c11918da4f64a2a84c9012206ccad995e3b0360e725dfc13d177d51569ec811918da5154b148d58a8ab4f6408c8d4528f6613c89a53d998da0464af193d928aa50045b3562786522e2aa2ac4c9012201dc54395b3287e2e2c5c181550652497443592a9274a5152af1c11918da55f49ecc09127b155f6a488b5085df07b40f482eeaabb20343dd9484a7b34f645f64349852a16fc1a44c6da26a35e408c82f316aa2fb4094958b18d9046603b81190a2e4a54c418a9aa87b145ca1e554f8642450aa78c6d726214a5e9a8848b28490ab6353931082330464c418aa2823708b4b9f4119b1062a54c419297036653c443588772552204cc3d86152a9e0bcc8a3833f056a44a453b80931faa00043c287b7055a046c08c81b6aa9f18541a25529864244aaa7dc343222d043e153810ea9e312bc45085330a06293aa2ad52d09be06daa24d5d30ed9509e0f681eb06214eee28c94f0a52f4a5c6bc8a9b24ba21bc3d8815705ea51d45aa5297a52e377c558964d1bce52446dd52979a0635da78fc32728a1340ebc68076916304a405a9736811313a43b3407780ee022242ac06727b10f7e3dd95a880ef04d46b2813528aa3c7c03b88550d5a22c41ef94dd1c3922c628780911c3a186c0c284a90d5a340a1efc85509521ab478f94550a1e0f7c09a8e4b0c3622c4ac58d0382525ccca2448b19c961ab438185f7193216fc8ab97db22a9215609a83df1ad101de78f807728aa1314287813502ca5e6445884b327761ab4a6e8371194211742e18855031a4a5c0338d02a77722c403b9455098a3c7c1ef81351cd610ac6e8947b1cde1514ae7843f1cc122c603b9455098a5e6478f81352776509cb328e4b1ca2326430d86e90b7e22c2a13c165287e51ec6e553bba8aa05941ef8135287e392278fc0771a0a5152681c4b3287211f41d74961871610741d648b189521ab4384983311610f7eb51807780ee258203fc389078d01de03b807f026a12bc2828d0327760f7c72c8e550d5a1e046e6886b10da21bc9d29389106a578c72f947b1c290f7e03f80771a064eec38181350a463c7c0c983df284e4584bed915d0c363872a13c1350d5a35a21efc3df28030244b1343df895e1e04436850529225004356951507be1c8c72854019cd658e47244f1f972650045ca8091085a3c7c9ecc12903094eee381813515a62b64c448ad69a0701dc09a94551a0638542578b7d0f024eec43685cd0a0a12bc26493d90252512470c53bb895e14146b486ad2a2a384a681d4550a0a12bc03b813502ca340c5c78e5503261ab43c08dcd10d621b443792a90b9a20d415a943f28924d5472281290e12562c2e18c9a9a0704d43818d030dbe37648b04d0382ca12bc09a943f2802064c3c0886f1a0620d49dd4d03895e1e0443685cd0a0a340ca949449193204a4ac553bb895e04d40b2943f28021e0443592a9032608849dd9135056a4d548b08709047e09248758fd50b2e5e229ddc193026a1ab4681ce490852340c66c4e1b8eca4eac9dd40779c3601dc03f8135155e12fc6dc81652f3250fc9fe8dca80ef01fc70d9427026a2a6403b8147030a02449fe8e12a94316442c793d4a72b04a4ad44e1b9c3604d469d4e1ba72a01fc09a8523284e386c2578781294221bcbd28f13158612fc0a38bbf031206149ec8155093a384c416838b13ba277c70b943708820f62a50c07f272a509c0c98135095e1e0443592a9107e515425f8147031256949ec81551c2606dc193876b0c6a192470a959f1c2d515603f94a0a7b321b43dd886b2552144c0c9809127b2061c064957ca84f04d4a578a98a72b01fc09a8a4b16d252bc5be407f826a35c4a138193288604d46b496a300fd340e05d862112c720243d3955d27292026289880892c304d46b5407f826a01fc6b548098c421e9ca2a874280ff022409a807f1ac9022609a8d7080ff04d46a79427095e1e0443687bb026a202403f913529220bdc04480931faa05dcad44089895e1e0443593a51942329c216954f22a610ec64e407f832612bc3c0886b2552055c0da80c929460c9c43687bb10de1ec42828135088e340c9ec82f700ce024c044807f02f631ec4b0896325ee04a415a94fb28ba454c013841f07b23272404d427294604d440497951b963754b1cc61b2c725f7c8ae5795864e0ad46b182e527fa084c6b696398e06186c2de915d303a4562404c193095e1e044358505026a148c78994911ac610a48a984411ace20246b955aba2ba5f848ac54a1826a2a629ecc44727b20422681c19327b2340aa13c13516a550065c99529171920261e8872310114ff638185f722b24fde2de85c31941340e0c9815702fe06d403380c90212041c3458d0319b146fe2148e489dc333c48ae4d098c32414c1418289237d2f9e28293fc976f14149fb4a59885658e24e7c4a917cd220635694dc8cf3187433c469d868e50040d6413594b204d45db89cf226a0bd444083290dd2451c15a91290d3a20043db878b0fa234248908221011e3f544ec800104a6092c8ac90eb0b7638c601781f69a13) (ReplayFast.packedGroup 6 0x145ca1e929507422b4c56c8ad1085616f42418adf0e222b5421f8633307d1c462de842b07a20e2c31c95070c3e3362241c517252a2b44a1e8ad90b7a10ac39493512d46150c2458ad7087e1d94a6e8ad50c6a1a9c1e8838b0e9e1864a8343a18232359408c83a100ee02e4a1e8517252a120c3888d63096e055c38185230f9235b421585bd14061ba44168b7f140e385c21f982706e238625bfc14f1ba2373c0989666940f10ac28b9295287a0c8415a96cf1ace10fc29f914f09161234c0f85ee940710ac73783711eca609c21f8e688f93281c25b87030bee1f24501842b0b7a10fc8a74a07896e0bdc9948861305d1f2625b8ca11cd60bdc4304711817201dc28b9295023212e43888a071b991c4638880b909720e8424180770a2e4a543e48a078dae5cbcac88591297d1f2608c8633087e373c291811900ee50f40ab84b71baa1f246ed4a03994e328464e87c98dd220b2388c0b900ee145c94a85a78232358a241c4b702ae01dc28b929503260464291872926a24a5cb5185431e26122c193843f0eca52b431a87c70f921f2c3e785cd0f6221142d38e451caa394c286813128ea0e2c24184608b4f12dc6b1959f1cc204c4b8d43ef8362099a05cc1191532046409780b91ad612dc1d0811900ee141c3d994a310da0c9c2e68d6902621184b8d86a71c2a3734087c321291502e608c8d6b07421c440978221096e055c0c9811900ee1ecc435886d25521eec0da80c90b4e024c08780b91faa05dcb9b83d399b202ec6b2412f8232340c69d412b885e0eca05cc7b310de1ec443688310a0e349c942817f1caa39ac5018a07025e04ac02a842d00e61e143c3876f103202e41e983ef07e615f41bc45a78f6621b42e694a3064e12dc7228e491b9604c42d383210d4e522c7094b7387364ff2388c11900ee553c388913487c30f849eb482d88564fe431c83d10716210ca1484d7105928969ee846f09764b023b4c7690ecd25b63d8949892b310bc2168e44915f108c7314711955e0bdc63d4553850244121d0c11916a50e76875822321f9046608c8a250e220e841ce855300ee2564457896d0a2e131429f841b087e37246de95cf1b7d289638883a1073a154c03b88af12da50f46e248af8e22154c1d0839d2f32562c26288ae92df4e5caae834492db562cc3b8dc292b30e8403b8f3d0e220e742a9958b115f04a45f68d448e1f0dc451243a1915e01dc3879881073a064c08c84b312b20e842de8c6c874350f44b68abb0742382a4b6c959287a2a940c984b307424f24094813129e23ada4acd52930b124be1948db08e1f1c3c457c2f5152a1c46aa780768e1f62041ce870f30162a8c0c9815711811c3e450887710260d1430a88a110ee204c43787b110da1eec43592a90a0e2dfa26cd363303a498c3a7439d92b206cc26c870f2c4e0e72387c703125e04641cd870f0b7a01dc2a9895909b24564c0281b3169e1cbc0478321056a1c4412989d88e1f24bc5af44d996a251ec5a74465809e11921d0c1570966148c37483292f5e29dc45787ad09b2137c1d0870e92d30a4c1a349678dd25ebcc16495f851644724aed7b5154916ee21785ba92b73f841a3492f8aa62564ac5812900ee50f408c892f16ce2dccbcc84bf16e2542c5b6492f80ee04642a9895912b60a9ca1e81b30e5e0c844ae892f0e222e124aec553054e01dc190872f12b22a1c08c895b2b1604a40d9895d0e222e0ca858b8092bb24b4a85892a92b7562c04782a722862d3c7ea872907362a1c5d582cf04d2097c1718381031a453424583a50eca1a048a94959a26a0bd452248bd8912104a388cbbf1756023cbcc82b52f9a0694bc380ab014e041a1d0d3372a5a0e84ae245bb90d65bea2dcc8690fc9154e08c839b0e0606cc38894970aa617dc2dd85b91926325c2de8329067e45122dcc07702321c44a4b855307361c0c2fb91590b7a31f454382b5064232fcc3c85b906e244e22ddcc6902ca1bf419c931505d116e696096cd06fd154e2a98077287a525c63845539966064ca4b8711023201dc450886b10da21bc95485cd104e44d47148553192e31e41948a87036e615c23f8e251919154e388816500ee0464a4b8cb30326228443592a910da17344378827226a38a428384b30a4632ec3748329265a06dc26b87270e4a11fc0ae815b0aa6256c4ac895d12be31fc2149843190212fca2792ab031a56d4094809900ce16ec2dc88bd0e0a00dc1d645539966064c450886b255201dc08c84b30e22525c283913510da173443788271c5232ec19481b702b611fc99687250e4e1ba454382b506422e7c2dd85b912da25a44b3855292db10a4c21896d12de154e2a98777056644a265dcc8b19762a1c15a8321198a542ca1195149c53524463446e588d21b949ee4e258852610a659d497164d32be1c596fb10d620fcab74c6d98da0d12655d5bb102131b6460965b101d2e9e02681fe973f22844378835023212cc38486a730ee0b6a53bc2f502ae12cc29186e92f5e0ca493488af0f5a52b426b870f266e60c43e44711a26a0bcc17a8a76823301dc08c8c6d098a3cf4a1e8517252a14fc21f8711011e5e645cf8193031a055471686e9065206dc3e788d70ec638a431c8e24973f31b403b8517252a2d52388cc6d00ee145c08c84c50a7e10fc20d9295287a3cf43888193174e0bcc79e943d0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fae32f83fb0865152e3f592b30ffa152abd9d01b0d6e40a209cc11702713d460188f5100e51fbe067879f0fdd07de11281f6a28f450c8a3834d22415ebe1949278af4b0744b3253f9888a130429e53f183ae5c820cec0eb033a06fa9bbc61b0a261c8c9fc93f1108133169bb95648f5310fc662475982c6072406b81be8d6f045c22d869b02721d6435b437b82721ea41bd579fa0160e9c90d47138b121c4c36e52518cca19ac928579b83ce07a412f4f519ea2077abcbc5110a263a8abcac7bb10da14d2bc1c4af2a255d660ea809103094a560e89294aeaf4b6c3db97490a9e0acab84c577074e0004b59d70906ed0816021858d04093eb63838fac98fb5f9c63e85c31bc1516628c96b328b21d3aba5c2d52ff55cde02a96f9805601caaffc5730b3e0ea433485c8914715dc445837710321f7244ec5850fa607da1d8c8a31139066e05695fe82d7066cb7c816b038d05d625a847f02ea0ec2362d3ff091a500a0a0c32b2e360ad418882e505ae0b64109821102821b6436282750add5c6e1958f7491971c8c19481930f9a0d1c24088ca880b20fc9d28404ade7142cac155cb8d5a5fda156c12905593c4e37986ef0ade4d647895185a55a005410d517984765c4a820d179230a08bc8b248a391465bcc142907091470a2c143905c913b463c82096f288e34cccae54401913a228c41f93d30a6a14dc267847108015b3628c87290e9d53bea778af2ad0304840a55667839a0584a80554986721d1a203c34100ed1016203840508fa5522662c0db198a074427384eb082612740df55bd8e6a1d92a6ec02b0ae60faca1dc3a706ed2dce28c86c927d92b860c987cc88cb3374224943d0c6633a467086ad2cb2458459f8cdb02620dc485e846522992056672881519d62b8428a851719c233a4b408b3f2876336409895bd15012b86672881519d6337494a8cdb085616f45708a8116e6337c21f966696e712cc21586e90a420e2c4168b7302aa055c193926117b92b8694a8cdb098a552c29f843f19bd20566728cdd29ba33a479e93510e52145cb51966515c2122c2a18ce119b61d9420d843f0b7a0dc431a8cdf2b3e0e2c40a54dd99ca5374b518ce0a9bb337435694dd2cca336ab40c13517ba4e7466b566799b63374319983919c1596e224951ea8db51b40ce9758ac831bc4ace563982624f22b14c1d52f31387670e82daac4f06341aa805d04a2086ab09c5070a65584619986fd2aad573e3569360ab8b337430d865b0e765f8aadec65b2d8a33a4a638cdcab770b942b086f92fdd56d60b782e8ab0704c493c41bb865206eaabac1650dea5d2a0ddd3a5255206eaab7c5050a6933160e897568347068c6624c9f894a327aab6c6f92b053a262578e88aacb129cb8d555d896656d2a3ece2328f9552e21095ce9eeb079c7ba54e98a0a5e0aa71c4c72ad921862558860a92f12aca744f6588423d922ebc5d70e29522e16594818d421b8aa3ac5051975515619486390ec54ff62d79330a7e70ca46d153d98bba1c6a23dc32927e506ee0dc81bb09be11ea9dbc5e70e2d232e465880a8ec74aa49d287610ec6137cb6053378b2e1b8a940c3291016204494093a527a6590423d504185124102994c86b0a69498e7a78268a36b16348cac04d040d452615f82e8a01f1c8c3a147f98d4e4d1a3dac7f90d651eb63d687b1255221bc807411982321ed47254119885e04628a2d3d326ae403eb4184d329592ede2588bb69e27177438b4e6989621e0272bc2f515813956065863d0e09389621d97c08bbf177c7124e4786e2538a714c0c92cd938962e9856e9c47114cb09470b85e61c2a70ed61105ad37162de86709a0714149a34cc5857e5e6a65fc1ed2f7132ee93e874299675f246e347a98f52207264fc50108b9327630e8742992718749164c81903222125c2c7fb062d2dfe1529680940f17ac95a496181f603e434c48af872a22ca306c60d1cc5049e15f81268f6b10bc45745a7a01e465411391b4825f141cade97368233109c72340778172046403b852312c204bc2d384b30f6a395c72a8517098a3cf4a1e853f089a397c72c841b087e1ba4729838b0c725eccaa547b58172281c26285a700ee3cf428b853f083610fc08c87b516fe388cae78e1696ff281c03b81190f6a50f470e47b58b4e04bc05c811900ee2dfc5038517098a3cf429f9799083610fc5c287b50b7a573c7308c7bab664d7403381291d5d1ed67358ca10f6a398a5c2ce6f194e39a43dad35d0b860e2c09487b4940f25845034b7f92c2046403b943d1ad5258608c852d12c234ea5b9c6392aca53624b0c1191ad6169c05c811912c22dfc0478b7296ff04646b28b7f0b4d258608c8d65017201dc543839b18f602141c0808f00f6019c25981190852140c298886f104e2e140c9896106e232024b0c4b3076625848a485c308823272640c4b30a6221bc4138a09140a386464f85c307624bdca4093b6970b12cc28184290a6221bc413808f00ce2a1c5c98371170a0eca63dc1191aca2dfe2598503085214c443687bb017201dc5438119030a04a45bf97370176336263cc48b2ae92e7ea858d64970b170c5964b7f82522e3ca858b92940716dc33845a78b4e02e404884c92b66280a503c1191ad5280e08c8d4e8f9318e45c8471182621182241c36927a90e860088023029502e608c80770172) (ReplayFast.packedGroup 6 0xe9c3358379103e2224ac9854686f300c41d3837908b2054400e932a9137455486c85c71f8a429c44d908fa582441a44dc22122aa436430c98a1313e012488298a3221e226c410878d220605dc158800122020e9c162910b0b1a57ca44dc02d22aa436430c98a1313e012488298a3221e15ec98092e7074e1884885858d040e440c16281770d6e44022e3d15521b21864021978b221615cc44d98a121fe627c33591053146443c8848221049a43b4881859f0e0e171c44192db2e82037c84751098086628c88798a1313e5e2c88592b503fe441c16282cf2202429c881869b00761c1c35a83a301ee442244dd15521b21864b5d91b70b2e1664887910701ea62bc81282c5059e226aa08c2532821456e08b8edca2ab0a0488850f9a1ba0a048814fd1ad8659142cb96432be608840148051008662fcc508fd1304e092cc60915b22aa42dc87c859f00ae01d43c292db2e91630614190a7220e442c88190ed074e53740bb805710421e3403a58bf8442406cc4f903720623ec4c13824b0afa40d4811902b074e167c02b817700ea1e1c3c698bd9032219c1bb861f0b9162bec57902cb177116c8a645538aa644fac5cc6892645226e853910108b60ac444d4fd19fa20a0c7e251b7808646dac5bc0452ba162d6888827f21d562ce01583e722d162c6882827f21bd44aeb2288ab059e15c42c9912aace35ca42e5512bb04e00ac026912b03fe08841258c81050645548ad90f90b3e015cb3885ca99034434885910721da53741d3859f190162b696883188e9b1d34beb8630a2b745541d3914aa2570134c56915b315e164c1018259225644f43839140a2b722ac2c6859322b562b614198ad221e22ac2c6910b2b271c1c881515ba2b6564c8aa58afa27e62b61419104b15705dc54a58a9b152409413c9020b1530a1413d90d8b14f40ec890827b222162962b38630b1470b44b2158a1b1420a2414190feb143443413d911cb13f409c81b827d204949ae047926ab13b075c03b4bab8392067c3ac8bab004d50be098942e92b7064c283895a9d3b4ad42364e839d06108c74e589b83a24e723b1c3290ec5626626084372c3656c2af0c4c70dea5782c46d0ef21b6089c7e356afb11a5592b03c0512d5d551e37e82ec91a70a8c0478106899f551cb034403895e108c2678403107e211443588d30a621344a9644cf895e1ba426d84cf19ed625e0c987cd068e1204405880d274a1eeca42875eaa9b1cacaa6589583aa562ab28c5132ca1624e098845e8173077405c58918652528a0acc05502b205eac47c6ad2a216236427883f2b3d622e3789556b113076c94958818a2a12e4368972f306652fac3bc15703260ca4934539ba7361d0ac39c7a709be6112c30c50d0e21554617a95511eed53f642984df29f9616e28b94888353143409881a8b0af1bc4aac58538a3213f2c27c19329d1610ea768716b07f1864807583d82c20724a80583b899651b2c1cc193065206b43dc92a9274a57342409502ab8f12cc35695c68117022c0c5546b91420bcca35419d82c207240cf819d286d60de047818ab067162c38a57bd89360f1ab06c1932c1a52b2bd6c4c707995d2e2058654ae43165cba5543b83da07a417251698aee50ea137d2db0fce08342a6826e8b4f5c848b482350b4d5c860f782410b4d3ede0188fb6ac970864bba97acab97142c3569432ab8b1bd42658fed0e321624a40413d82be04f49dc54c7ac8e3362662c2f1026201b4662546fa8de14ca9d7d3af0f6551260949310a7df0c849f753e783da07ac18d53a3981a0dc4609531d8bee09740c25171a7ce5122511c529144537666ec90da9c630a0c8b84dd9a1fe09fc8134ce39bb2375a2c1c5831c612056bde8e0688cb338c40a8a8103ae119292fc32903261c8c9cb8481118120566718b3f102a339c261846503a22f740c98cd519ae1bd438c86a70da23d2c670522b866e4e8a4b3c6f52675205623281db08ca074459f881519b20bd425b8bdd032611249838cd719c252440988ceb06524f2240accd919ca11940e88bdd102a336c66b844527f25244983851719d63384ae58ce8902b0bd44b3898719d5119640a84652cb6339a232c815245611945404815a4be2054673525f99ca33749c794c719d148ae6828ce52e42145cae28ce8a44f13140eb9798a44317cc2f886f5263945ce8b9925f243a197490f5173a442489c334922a95fb45ccb258afd238145ce8bd918f04fa45cac18d20d232608948d9582fa4621c1c914582d869a0d448a1582784b24dcaa16c32f2859587e313961ea5b3111c2f392d91129607e0e494b6b027073497052c385f64b0c76e580b805a15d41d3845b06f2320664085caae2715fc1459712aff720fc9d294d908fa1d72bf7c6f505d15f9e310861b1a515f960b282e8993b144c64e4041a766533c0208150afc715542d486e30e355f8605d862120e15f7e0a8818a9047132c4115527895e549a655ccab068d0d261798348a7431bd49d057db80ca086aaa3c40510d54a0640592811fc24e942399546af9b1ba417a9396af9348b48c9828123ad526e1948763293553ee3678a82a26f44dca7d912a9e931bc43b545518a9215447a481f8af8316a496e46b98b021ae2ba6c6012e995ee61f283a506ed5ed61dd837ea5c313142a246b988b64c0497086b88d6b116c98092e10d69)) (q (ReplayFast.packedGroup 6 0x40a22e3d14f225a44948a89011216609463838177022e4b0a03ad2b5049609642cc91b700a2081c1628221115601d485a91271f9e44bc87b8177005a423c02b878500dd01d695a824b0b3246dc0288207058a0884c5188ab050619a403a82510d72429487d90f10752151c44187b722b501d633485730442167c2a78fc91fa61c1c03a958c8a9f153caff45c58012001c13e8619315e44e488b8599256a46dc110825904963f2c89e90f50b3e015c07e913b2bfe220c96d820e8563167c158454f91060dee96d888a86f3167c11a82b18b925ca4106403b8cbe16841fd80cf0c7e21a43d04009a2aa43ac15880670012450c003828304fa0de488d9035009200ec45582cf0ab24b7c125837b27ca019c1b7967d13b236ec1d280fd229d0dee091904302960bf463c97fe80770124c519157225e00c4033836f216a06140bb845b06f6449c162870d00750dee22d857d06f50de61588031228615f4003828304fa18642c688ab0a9e627c815901b304e05dc16882c5207240a422d97b3022e0de22a7c58d115600c42be80490ffe57ccc518259058a4454854911f222605dc22d837b822e1adc1bcc62106f50ac60048007050609f440e82b11f8e3ec4a758fce85635e2c88d80f52069078e3f4827280eb4b6c11082510b3e082a01dcabd0f562ada004c00907460e9c0038283007601d47d88103206501d607a80fd1f9900ee00483a3074e001c141827d204e3f1c07b91188013450c003828304fa455403a800921b6409c02492df31460b3c88f90a906f24452004c0752286001c40e8283001200ec0ff96bb0402002c7d885550436044c811403b859e0b4480d903906f240aa004c5b70afa0dbc1b181e325be13c416782c501ea038c07e81850a9e0f2401d80a11f9244b4856912300620154bdc8117001100ee01d90bb1fa605dc1248a7a80771c1c01d8fbf21561a6c158454fa12a422c84983798e0e00ea089c23506f101d68a180070506455403a80290062044c2a7902101ea3f022a7c11304a2167c110857d050609f412b98a31f9217147e9820d0e0e59c2089c2210afa0a0c13e90db1f8e628c12685c7223e43bc88a87070b3e59c41064075a286001c141827d22aa172c2a7859f00ea436c81390ef00920934c5191150d663f1a03ac5cb0b3e153c8a18007050645541288075049643cc811804931460ac487d4075a2aa001c13e82832286172c35a859f04a20154050854f044215f40f1902121f201d4bdc80fd21c501d61b1881710421dbc3c6811300ea05cc0bb90a3008e052c16982b121d11ad635a90eb0b3e226a35ac54f21b6409c2e380490b8a628c88a86b38562447a2e5c221228615f4003828304fa455435a86b321b6409c2e380490b8a628c88a911f0e0e602c2e590a9110a0b3ca6e46b38d6a1acc0038283103a226e125902301c6423240ed15521d51ad611086b52286001c141827d22aa083440e88890f16226c12888a380aa01ca44dc00704fa448240ec2210afa172c40e90db204e0124c5191150e0e447a40ed0eb0d73092c87990230e0e0124c5190fa84a309447e1824b1f810946128825721ad1ad62be87dd317a1f92359c22106f2001c141827d22aa17142e3825701ea40822e3d02701be42422e2cfc71f62038c7de43798b3e0e9c018857d1146222c30f972a807700ec2be889b0d721ad440f861d0a9e22242e242b18e0e15f4018824905620ddc310861f0d66229c2a342b1903a207c45488890d6618742a34007a206001c883857d0b8e0e6c8aa90d906f2441415881ff04020134021858d214e3f14b3e910b049205dc53c4379a20a088400391070afa171c1cd915521b2186415883791fa2609cb5d824b221e442c7e290ed0e0e167c64085cb3016409444290a7009253721bcd15521b2001c883857d0b8e0e6c15882210c32628487f989f0092628c88795f30b1a442c33587070a8e221440c889b214e0de40498fc4913700ec98042b185620b3c01d90a6800f171c1cd915521b2166402892b5040e0884881889b1f8a5e2c8db824d221643fc87685730cd6167c2e491051106628c16292db0f6e443c880869b000d226e881915521b2014444d910f3146441244dd15521b2166495a82210b8e0e6c44d90ed0496093c87f910b0cd61c1c882854711562224853878b02ee000244dd15521b201442cc8207256a08842e3839b00ae226c853802d02ee01d43c2908f22020b14882508f822e5d5a44dd15521b2166444d45c7a2aa43642e3908e913722ac88245c79136455486c910904b2442c12590ed0b3e171c2b982210c3244147e283a700620dbc88182b11fa2443cac98707009a44ac2e59025110a537640c837885630b3c16890a7221e0ac498051099136455486c8619256a441c884910b0b1a609c3ff8203315e409402682d107d6429c88782b125cd44268aa90d9221201340ff82cf220944262e38fc522aa436495a9107074e00c430c90a7221262bc81294dd0562564e8538fc5220606140bb8ab085630b44158910ea2134ad4883857d009213c40ff910f26024414158c2c50562440244dc5c71f8a455486c8619314243fcc4f8049220a226c3ff92b503fe442c88382cf074e091c8539103030a05dc53d489ba2aa436430c98a1313e012487f91053146443c2bd85c71f8a088444d88ab059e16342cc910b220e) (q (ReplayFast.packedGroup 6 0xca41ff89bf13364e7c0aa87cf0652573448e48458a4a0db4229851714311f3e31c87cb0f9e211446b950f0ec211f4391978508361084bc78a26880326fc2b485630de2194cade43fd832606e21f6c817114d0dce1f6834a80d701ac4df89a906e60ff420083ff271e3f6c4db89c30f5b143c81c440183a20ffe03589b087fb26c4261915113cd0fb6af2880e86e7271cc2b89be80d726fc1b9806a875b23bc4db8fd713450dce4cd922b13250666202932880d7269c4df806b03325384c26899a833306644db436181224a220ccc5690ac6193c4e389a90c7214b44d4841f06d20dac200915f2482492408080fb0896421c26383eb14060f2a035c943135226fca4f8a172e5632bc980899b2e52527c32d83612b3e12c40ab899f11b208844e3863d0c760ca477c8537228a1eb4435886d10de23540dd847b1062209cbdb80cd07fe0ff426981990dd6268c46d89a7075a0fb403583ab06e6395246cc15711b228a451089710a0601b4178925a91b3055c25883610c7a18ec1948ef90a6e45143d6886b10da21bc46a81bb08f620c441397b7019a032c1ff83fd09a60664375974112d6259446c83ed075a01ac382837307555d06178817f00da268aacfc99f11de4c9c2768992a603527c4d184ad134e5ac443592a92b3e0aa447793010656266aacfc2a902ae2474ae68993064e5b32657d59f195e269ab95c9a7293e285c4d48635195e567ea4f89a2aa7312b4acf883f2a715ca637895bcadcf269c1b889a2ad9b0c741ab43ed90be15dc2b983ecab070534ac156ad8c7226dab50c3272b99560e31c90b92b0623ba439c5c110e54c060ea835ca1e30c7487849dba602276ab40c2c3063559c60ed96a2a69b141c9a6511585ee4452b35c5690ada158c2ad893eac731ab451755ff897614641b48013004a57fc234562d920e1ab4489562789925e64b3556158d5a1d02b05c1c92c0f0584a1f42e785ce273aaffd5ff27a91c3e3878a2eac030da400980251eaa5cbcaffc6d70295434609890d0ab1b56349ff55eb86d24c1c91d83711259566e8eb91f304fa48b2ac9c45306d612fc511558d89165384a6d55859eaa5914b9754b18a5a07723a0c741271252c283cc369260e3e4c83c5583826226b2a8ac4a52a294c061b4812902624c0451a554d8ac6006c10f553990d65ac2a91c6392231548649b8a35147a3d9451054dd83ae562a42ec47910b943b60e490eca9570584ba941bd8de206f48b4444388862faaa53c517098634aaa4fc44717d50eb61c58423225a05fc1d6857705e2217aa45d62d22b151a60368ffea89b1a9cafa41bda8e606f49c7542185e2618aa05c369002600947aa972f0da2052a9f1d3cd29314e7e37a9168a69f1cbc9614fe7897a1bd47f3534383ba04d2980c4bd0da211b2453d4912ab2229a962c6d121254b0e29581a11c454a5e18f872f06d2004c2b680250ab61d4c0a58f550dc14a16257988ea12712fc849526b83a615028b4c52509863f9a8aac56300364552102c25b0409154e2a990dea2ab0a8c10d50e3839e438a8a8c6f50a5605b47f3514f82524eca89dc41b2c06285a896c4ad294d44ae18f862ea24f163c2b751258a2e14f201dc5fd0075448e02682cf03fd44661c5837125894456283934f09024a12887c5972915442e073835e8f470134101438d87160e343d1510996aa2d5c1b88b5aa20f4f4cab75103828e5132880c78108e6540a87fc63922bd43ee0e79142a1f352aca3450f7846e46a2686c25f1a1a09a2878c2a306a943b60b0926aa1c70cb4b7344cf884e18e426750d9854e17a434c50bbac16235285ac8452b3d42ce19d929689b31ca426c50ab89864f7a212c38b084a18e4b509538a14f08948f150a58d8655323dac5810f69428e37a908aa12b1bd4acd5093828e11b2848c763273d1bfe15a94d705d21bfcb13508d863a0cbca4f508b8986566a81cc4210c361c8c80786392ff622fa023c04727c6053281ac2f5285d3f6e0e8965a8937130ca1584430bce4ea428a871709363f6a819c33d2fb1207640e9523030940ae21f86b8a0535ab4b2150258a5a1192811c2f50fdd406e286934c9fb70f14bd685952c2911c6972847080f3129c1b8841d071601e27e9c1931e953f460c995a9268606da0c7c18f06353f3e1758fcd84aa5daa7e2c63530a13f0e87b823f21ad3f060b298009f7f1bcc2e8871c9f7b0b44b614fb18d3257ac34b47af8f5e05ea315cff31fd2088c7ed44978a321144b8186c926d21c5c99c83690b16013c1d084970de61bbcb40856f0e5a18aa7a4c2a9039e0d726ddc31f06560d6268ac519097a1b24a054d1183aa50d2640c03122d127660ea958491531b5cb6648a7803600940b88fe6913746ac11d91a2910b0754bea48698de23d24b008766903b013c1c0481783ae596a3f7c193095658e221cc4392b611fa6b5b96c30ea11eae0ed96688e1b5b0cb0381fe8d73075c97046b78a1a560a35ac449260d14ee29d864909d2561a359c6b308465082359cd15083e3442315d2d70e9d172e1cd984b20b5171e2c3867b0c551716302867f2a411666302867f0c5909462c5956280eb19a438383a90492151a004c0a107f61fbc1394007a2aa43ac004914d0b8a001c13e9155224201442cc8207058a4ad411098a311560a0c8db825900ea171c07e8fb1205640d481c901b04a2) (ReplayFast.packedGroup 6 0x6c1ff891d0a260c343278425108e064c1b48f552e5e04a435381ab26ea1ef441a87b12aa223dca488916908f06cc9a18a0a884b006c1ff830d123a193c1b48847141628e44f789db14764dd435384252126275a423c01b07fe193cc4e484582ca12fc4ec464f9336193c4c9470f8e462022327c32b0ad2008418e82b504ee0c42212d63914710b9e18e82e6861b25e4422830d084a0ffc00d89a9123a193c50082a9255e279a327c19301761c3c7eb95ff270a193c0098025029a5b445058a2f12120c7c41ec13120391c3e387841f083a2872387c0bb2da2064c1b48847107a146474488610c9e28bc38788c3206204c40ea89088c9f193cb58486181762874abf8a1a907b0c7c05d851107a21cbc3aa861907e620f43e187a6908f282c4fe884714125e344e64845861a10944d4851728a64094b6894d10892249450089fd0176107483c430d9352006c1ff842511be23ec28b88450322514c22493f1260e0c344308329120623fc17a890e920729dc4838902921f286c3f788fe920f0da420e8a7724760dc448348619b1e288448b8a3502ae0bd4430430d91be109422491250916145c9f8801b0e5e21142ad949129b650944218301061a1d5481296d10b324784832827b238d23eea29892b124e107422495ea91bf0ffc00d8401136212bc4e386e90652593447d84d309be064c67b913b11bd23ee00d83ff084a10044d88993138e593425788fb056a0c841a081b300ee07745438fd7227614dc43687bb0b9a269c4878933125a1e9c4c24933aaca508cc2a490f924e1e9c4c048fb924223dc4f3897f22762a1c05d957f13d1193e93f87a6884b1094a16890f12ae0ffa212c9b71352006c48788fb0ad2158c327891d138e26c43818013004a12bcb09886b107e4e94212899b1346589caff958291f7243c00d89a90ad2158c499864f13c627c447d90ff126d23ee1ff801b135223ecb62807691f7145c3818013004a58040a688fb14064a5a47dca1511f6282431c81312171280e19080132c0200940a695e721fe27e24f8c5170e06283c9ff96c5252e57dc4f849e387fe0d044abc077003524ceac6890f87fe006c4ab8933121e52444d8892113e21c0c009802520266274c0289e32c0223dc0a685bd21a227a24edd47b13ad243e5018933146e21140c889db003628f428b83ff142e287c53b93f1121d285e51b801b0e06404a501c5690ac6193c4ed893312ae0ffc00d87031352280c31c8a3b20260ffc00d870306d2601451085bd247a6274b008f889407280c51d870320261c0cc02968b1441280e19489b1246a2114180922e93b724cc4ab801b135215a42b18a0f1416276c50a864f0c72283c381901313fa6014b4549dba922277a499c93313a310044e3497186421d42499c95707fe006c25789a91266109c29b886b28aa267a499c75b141e24cc450886b23321d8a4abc3ff003626a42b48563285a193c4b8891d03aa50b438180130ac6156c4e882a322aa03fc10185f123323f8c4ab49d1895e584c43592a9063e5834477497183b626c24b5c61b24950ffe1ff89433136266a4b2c49f2ab1210e17a88f687ff0ffc4d846db9086234421243ff92860ffc0e581cf0db5236e9ea82d508d1235e16482cb08dd1b6ea02801b0e06235c36d90e311b6274419689a90ad2158caac8f490cb2466492a48db865a236618e83588db715b42ad90e30db5235e0d09403091a0cb41b485690042210428f831d11ae2364b74846891b30c74166963491af0c741b4856900425ba49ea451f86d2004c012814b300e11b2270c1312a210ffe4a1899f0802271c270851f09760da41b5899b273a0ffca2f451f89c21004295801b0e06147c0b084bf03924e74380451f89c2210428f89a2908314649a7451f9352006c21196fb10d64e9441f842510ee204c437883510da4e2437484010ad2158c32c891d2cd623bc4db8507201e0bd4bd4834b0c3216dcc3244e189c24b0c390934f138626b4ae7801a89c314b428d899b03ea264a221ca15146a28fc49b9035122d1006a48899a87ff03bc07383c687db0ce439a82b50ad20084c3a42e7856a3872035c6ad0dd20b9c456401b80d6250c4df83ff0986149400d844309c2285437883ed080113861ff89bf0a3e13843e7c1db2cb5147e0ed938e89c326fc9b8844307fe622451f8a3d06d215a42ad8515145218a430d81db2cca3e248a5444387fe26fc221875b135215a42b181db2cb6193cb56915e88fb076cb32444387fe006c4df89a9140211f4210841d141e110c4fe447d80360ffc3e785151412113427f8925032626a428f851714261c8c50083d109c2214c9eb88cf108226fc23e8a0f088627f440b8f93094e624c47d447d8c72536423e95528f9f1f3c00d89bf07fe130c4d4853d0a82235c50493f10892111447d8a0f124a27f47b28a0091af26fc1ff81d728151f3e4df988907fd1c46255850d0f8e1734a26871080371f3c4df83ff0a4a266c99389a90036196c2008a29122e108446b84452816196ca9048d7922e196c0098569004a156cbc78a3f0c5224dca05814d0c36276c866401b8a4a4c9c1b480130036524448b8a3d0886428c5148a2112e2025c20e806d08924c1c7c4900c8f9f1f3c4df83ff133626a429293270026006c47789b70886428c22489a71346025c4ab88a7883a01b480847cf9352)))) (q (q (ReplayFast.packedGroup 6 0x9147904caf9382612c02283cc85c30b84a794a35946a3e72138c2711ec529de7b8845b1ed11fb613d809d14ed1dde2ce82450e0e4baa2a8c6190c0a32ba2a5c24d2ee1082e11585a1041509c613d809d0eee09c47908eff1ece0b443f68f7084e31ddc13d809d006a09c408b8efe84e315442a5827097d729dc3e8477784f602745f58777111d32be22a845303d216bc10d856f03fa0b742c78f3097d709ec04e8a770fa229647808efb05a21ddc786869b055d29de3f3826a8fdb456c3bbc7770fda09aa52cc035046e07c251fcf3f1e8a0b4478c4a3d88a2116c5458d1d02ee0fac7b74a3788a23b4c51b8ec084131dd41044a3b808a270251cc5790452167c2e44a358b4628d251bc45b07d6347251ac45508a6161caf44a2f8cfe18143294a278e0e3522510c0590411121e242848683ef089c01781771f3e07da3f5c3e50fd528762d097430b7218fa50dd1ef20ba0a0c8e049d79a12414c13d91c8938f34248f249c393860a14144827b22e9270e4e1904504f2415a4e1c27d050e40f24dfc28505123cc24dbc9a7117222b24d8c5550aae19424d6c9ed0e09269e2539430812b132404a938c9347064cbbd499f89ce10424cdc99b20fa48ec1f4923e9337266c92383e72109266e1f283eb210125e641a87b128f1250e6fe83711bc923be30188ee923b1bd4378833e91df5cfc966827090970c3cb52403b80b200ea3f5ca01074a206c42587ea8077026c01d4537a8ea14da2b1d8a91bb1156e87090db0686437221bc37f2b7e60ca0c8c01b002611040c843ad8a0a12bcb1f953a8323269c00d836d06d6104c0c8915301c2420448e80bb12f1064600d836d06d6104c06d8943002603240c889b10cb6269c21489a3075a2fac0ab89bf2f062472200d3a72a7506460c8840103b6267a200c0130802006c21e951d0a2a26b448e84ff032261fc4e381d70f5223bc4a181312f5d10060c8801b00260db41b5843d082614b41b484013082514c4d389ad13460dc40708465123a02ec83e44018036004cc3f89c7137e1ba41b5836d087a104431a855b138654ec46788d10b9a20d420089ad0d5a12a438489a70b6e0d6cb1189a28803006cc20801286b71ab4c2a419180360dac1b68013087a104431a987f138e156ca8f89d70c6626fc4e189ad0dd254ec25486ad0a16233c46885cd106a117438485b72c465b9a009c9a714360d6c00d81911346004c4d681bd887e4c1a0c8c01b06d20db493a80e73069004e4db80131386186c2ad85690c520da4ae4401388020d6c00d852706d2145c3948e230322004c378978f037a5c0ca399169086e250c4d6832702aa268c28484a7036e0dc43e385cd289a1172009c35b136e158c2ad89bf002626b450e91250982266a50ec9bf002626b41ad89b70036158c2ad84371337268c2f785bd06e22872009c35b08020da4009802509725cbc7aa86d7029649944cd4a1d86d248f250dc35b0036286c28b9668943728744db89c30c360d6c00d843f143528761ad801b087e547a2ddc37120f510064e6835b936e006c1b6856906d6158c4d8835b133e100432889d1138e104406480db0876250c4d181bb0b750d6e4d8801b06da28844a1835b087654acb0180c911de12c40ab951312390d6e2b1856900360db41b58a1d0ca2274420880f101de289c4cd832b06b5289e4db89b1134628744d397a310da4e2428189c71386186c8074a1d9346156c2b489b700360db41b589a7285a270c3148a1d0c36104420c80ef22b9287631a89b71362269cbd18871113e10bc4e1861b1b8a2872510c01b143f036c0e7832d2cfd28769b889be943726fc4db801b06d60db420885630ab65c144d390130bde490c4d14a1986524a0244ec0312e1100e601c889c92af10ac4ab4903807a240a50bc02b2ec9138625284e0942b144c8074a0b836652c203cc50900f128260b2954691a707544694a038956624a500c57d2f7127f6142917893e3140ca8a49e984fa5d32362c1d30d89171e30285c693c7019c7db47138956618234fc69f0e25276e283979693af145cb1741358e7604d24e8d5dd003527368b6801a87bb02c41ee49a9abfa006a4c9d0670035261696e855f261518ee31d8e549303498cbf5497f8e6a386a416c5211059255e2548e46927f12a452c49378a1e5462499c4212705239628488e4925b024cb4a492b863a579a493c2cf009a052a492c6f30b523d5a487cac102622dea484c7372ad9241e7de8e9c92071614aeb81de91ff012c76296912ba1014e07180e900a523de1438289204118aec46862b11ee435a315c22d045618aa47dd5d5240523de11b90f28caf23dc47d8657048a090c7f548fb91ee3fa48d18247235523de47b88fb045a08bc7ff48fb91ee3fcc11a91e291ef08ac11982311fed226e44d88f7208208ac119917c913723ec44d8237047e469a47dd16522c609148b548f7844608a485348dfa002089c8c348c38c164c82430c57f2e31211e84092470516465a421d419093e4f82327c08f2af515b604d80cd2789110e0eb8d0487ff0544013816325550c36097803708bd006e2ad85630ada15a4186893f07fe2474327801b133e613c4e84425851e51aa00dc30d0ad215b42b1855b127e006c327899e8037006c1ff830d123a193c212884710865244221925f26ea0bd4b164843908623dca1789e8908f) (q (ReplayFast.packedGroup 6 0x53a4dfc99b19b9268e2c682590be119dec16807f081e103434185a301da0324146832701d25b6406d86771ad62ffc4d18b5c9267266c30293da8cef5a8ca8f92e1306a150cc0e85171266266c33b493397fa2fdc6008bf91806220460246779b0a2a746c696f316ad01fe34185a30b6e18d407680c9051a194c2ab89bf00fe36946c989331b0d01fe2d186830ca6155c517863500fe0aac0718259133636246c18cdd084e211a03fc5b701920a3407482a301c617c42f9899b098e01fc33b4a35898e0f1a510c42722a526fea8f8545098217ba33bcd891b06109c33b498b849e5c923edc05711160ea401687da92fb09f44f4962b0535230e2839795034d0fce26e84df27360fca448c6d927b9113e2279385094a12ac581434fa2420d3c8f9487b89725a6243cc5f72451217e0069534903f12f43d286cd0e291f860ff94c689e713cca0647a58b1616249ea477989f613a425e93390e3a168c958477783aa50022efc1dd228516d61a1920c8aa360c463144f58de2130cafa84f38b121c72247d437030d114e0479770879f029c1d841c182c207340e043c1802e087a138c71d1eae130c0ee420b8b264a2a0fec47105d907e619481f3ad82540a0f7c661142905f66948d230c7234b209cc49109260ba208bcf81022e09c47a681390606230c16e4139841605f40fc81171a1204e40f781f10fb21dfc7d281fd0afe0a342288f9d1f5607cc17c839b2ffa3e52105c1f90272318a0fec4511f563e942bf86610bfa0be43118f9507d2162cbda8f9683df045c79b4139822e0a1479b41179f0204e41388f4d05a207bc08b81fd0c16164c1e041fd84163e6208bc1ef090a04e416884910e3609c47a681f902fa11442478117256a33040fe859309ea080c43f85b483fb3c247d1845b1f19045e0f782d104e23d34181813902fa07f47cc8f091f423d847d18f6f022e15d43bb88830f6e3b720fec1fd04e23d3430583c1864218c2105cfa30e0e3dba0f7c4512aee0a2430c848502720b44248871b04e23d3418181f902fa0f040f783eb0bbe3e3c7c58f5f1f223da42fe859d0ae6079434d87071316217a0f7cc63090a124438d81ef08a234746908a77079e3ea47cd8f910cc217f42ce857310f2188c1d3888d1daa4b6c126820b147d0f3e38384f287831214248871b1e0e37147868eff0e0e348209cc1f902fa09c47a68493090a0f042a88f8106060b44bc5818b02720a24631824f079e3c2c7608f051b8a19842fe8453103d0f3e248849305d61de476783cf1ed11de622883eb1a3a2a2422d8a7702ee3b5209cc4850926062c2a884511e123b4c7c68f611f463dbc019845b02ee04e453f87a5049e423c7a145df87d619847c744538056223444892db0f2a046c0608efd0136093c2d492dd1dd10f062c681f904e23d340f5845508a6182c27a978b078217542ef8687256a18c41908ecd1ef23dec1d283e719510f3e0bb8a84878309c47a692ed06423e020fcc1f9044608ac79081f9045e08b41158ec92f163daa0fcc1f91e8d0be633085fd07d6188a0fcc22102fa09c47a6845103f200cc1e787792f8216a417c89bf0fc208dc11c8ec907823dbc43d897d0fae3bd47c7879501360fac060497d88a20f042bf887b0cc217f43ec877f0c460fac7b447e18b520be44df82212f8211447998eeb0fc2224479886610bfa25f479483c11d86090c790497d92fa207e2be862285f307ac22a845305f11f8604d803303d611542298795103e1f84794897d25ce030479a89bf0b1e182c2b7497d87ce0fac7958f310d0e201630593228fc31e7c04d84510782162c7618055019e0fecbda8f2a8ef30f3c3bc823704763daa3bcccf71e590f3e1e7854b04e23d341e784f504421de43f08ed31daa0a2495a8a371d9d1f863bc82711e9a0f3c27a81f90442124c2428243256a3dc40c58f6f1ed20a2451e477985a23b341218f668aa31144abb44f583d61154229860b0b2615ba1e7c5a9079e090c1238f6a89e7116c7c543cf8b520f3c76882451d910f3e11085552f1107e60fc85a91e0e091477f41f984e23d340fc854b1d82090c77f41f9844207ac22a845308a2342477d8285047608e47838ec12f8216a41e08ee91e0a026c2c281f90fae1e540608dc505f3182ca4e41e1845e5ce20becf7304e23d3430881eb0922124c5f581ef03c20a24a9887e105f209dc17f830b002a02647808f7f1dda3df47ad8551006609140f281171e7e0bac02c9739133205f217ccbeb09ea13cc17c82d105960c5217cc2711e9a0784a9882890ef208ac1e782f88fc3115422985a30b1a15ba1e7c7e11efe3bcc7848fa3060628847b087dd022e0f3c76e47e19f5a07ac51a42f984563bdc7c3834314420be440287e08ef31de416d8f3f056a22623bcc3031bb23d1a0f0cbeb04e23d347c0830305a254c46ec849109260bac1388f4d05fe0c7466c83431e823bc47818f851eba078404d805900664bcc08b880112fa1de26ecc491092637626e2cf0907d63c125f5c2711e9a18440f5849109262fac18182dd1b8a376644c82ff05d1371652c828d04c2226c2488493058e0bac6344beb84e23d3430881eb051a0b5c16f82b51132296416282851e49296622a84532bf50b16130889b18c509c67b982711f020b1479b827b013a2fac52c4d09806a00cc77d4caf88a2123c2428cae99ef) (ReplayFast.packedGroup 6 0x400411b8ff89e5f08f4aed4f2d951e175412f81e928ae52ea795c5490c7d3ca68eb982123e53c761b5836d0822006a68dc2a91a363c1607d835e9a370aa41af82a90d0e02c413e83411e3a173a41ec1e71e0a0802058c0b1107a076c68d4f1386d60db400d84411e4102c60588f1297732ee45634f23863e0d7a76ec0a71db902c6a9f80b116a13c8676d84109e2b4fd4a624edbaa6257e42094ed9ac66080a67dc6c10add20f618f9434873b23dc1ce40b1863e3c5431280b1088e11041ee883d0962141c20d853110da173443590e32a7e0aa467d92a906ae0c9c13b830b2cba003400e814d05b61a9c3898c2499f70d041af827709de173c006963b2d7920f639785192f1a3c8413b40b1a1c63c54a9f82a9016220f467d8be0907b189415484ef0a325e34228872f04ee00340d2963b1e5d02c68718f150c4a54fc15483411e463ca41ab8277001a0074055814d021a173c0588c13107a303a058c27701620c2c87182db0e96308c05d8ed90262309276ccedb1db2212a41ec0bb10793ca62778f149e470aa467dccfb06ad3c5678a8f1d8a323c72790c00d015e217c24386e49e3b0c7cb1e4f19863e1d4278ac31f2a7e0aa41af81cf0ea21a9c78a84e118493c563a886a71aae055c389884f06ae4aa4b504f13aa7e2a5a692cabd0bce2ac268dd53f1ab1344e28489a68e571a542d186988d83146439586c10ea51ace3598d251a3610a46894f0da34209e48d240098c060022778c36b1de2006a785c0110046053465f401f803e3c72784c71326da597243ec6cb10f93c1e8f8907504f64752782c5d50e593c0e781822f045a3ee2781cfb3048e4132780cfb5209208d482f4a1b94363bfe13d90769dfb13dcb7f872c94373fc48e398ab217d09f650d827d1dfa09ec8384efda3a609f6144827d20a93bceb438ef32c753bee00e800f018d3b7601f80c68743053c1d08edc9def0cacbea4ef588a2614a1cecc63224243f41ce822f26e645621cec39d22413bce02181069de311042094eed8022008c0a84eeb888e518a774d2832b293b7639694589dab132c7df93591e2633ca4afc95f014e23da768c1ff22461f7a1f8c42b06e20fc24afc0071da2257c88e4ed38d22111cbce4ed1800e44324afc27921cd23de4af88f721ce0a1481b495fa1b6257c81349c3b0be350a0cac9c30329275e0a7965e88df146423749c793ae271a767d6c326e61c5a764d02927a93b0e13c828520b13a2674491809c63181433d9312832b0654761828b1c613b0e81f828120a13b0626586a728193a268e2827f20c5395614590629c8f0034b5c4e23814e4caa70ed047230209ec8bb48ab8b1a22aa70dc5972be5376612793729b8b010c0ff4d75851a5afc1438285210934a68ae835323fd348e2d497711a4528261998a08846708cc7e190f2846708cc897822521c908ce114823321b91bfeafb81650dfd348e0b294cf250e17da68ecd1d05c93486a6b984d056a34762d78a7e9a13051c0c24cf7999e16f46584ce7ae42081438b4a7f8432086c37e95b494fb29f41b88a7e8fbf075404281848d4b1cd49b1457b857a1a9223bc57b0fbd07e619495030dd61bb423b87230a42144c0c99375119607e4c1c87c7271220bc50a85ff0af60a241f187de83f3064c0fc4cc18aee1c12654d2c105b91da639a8768887710ec3294beb86562c0e0ea88d89513357ca398d609503552c5fd49d9a44e075c262808f13b20a8ca6e816302be343402696a302a20b3c1af4a77865a3d2251fc42d29c928f604994d4946f07449c74a218dea33ca4abc4bd2781215642a8956832f144c9e68f76832b270c8bf91c304fe4182034c1a7035605e40158197032a01a49e249cf8a161c8c17a86e90d5a52d44e74811868e202c40889bfa74a4f4c88049a588e20baa0d2c2772bf2069427e4491b142627a0cdc4910335268e7a787169343144ca7f499bae5e507c9884971887a547a4a0d2832ac924ce26593b491df15f401b83768ef31a0c34283cc8cef15e41208fde8be3015c11380728a4f1554791440d846a01fa1a6c09d044e09fc47743018d761a9206cd153229a0f9c81d407f80566062029c0f101c660b434182ab305a014c2c5868301da09642cc8f1500fe03642328ce51442337a06cd53101b101fea9880db00fe036466c8bdd080e339a03fc0db2a62162c19385ed00fe0e14027958b01b211945ee8a8129462cfa06cc007206e443413f90e680ff036c48e807f0a4e54c40c8933b26721de423180ad06024a9466a407f802226744a084072ab626ea029c6830b4601fc206840f01d25b64029834d054654c406c8a35024e17cc2c392a5137d03661a686830b46268c2f893250aae4a94328833319ad014e076807f081e1034b6c80db00a603644cd856b8b0e166206ccd8b1aca101c5fc405380fe103c33b80e9081a5b6451a80530b461a0c09385c71265014e03f80530c96103c0748a350cee168c0c8970301b21a9c9ac89ab134227c44d240d980fe103c2d1868301d228d409380530c960362093c58d04b217ca06cc339032234e419093ab05b22a3c0f6856e80a701fc20780e9146a03b40c88677081a5b6406d86830b46194419f85570ad61814a6785f304b224ccb818053146e25c40a7405381aa0364029959925ee4b240934933926636246ba8cdd085e211a51bd7030d96))) (q (ReplayFast.packedGroup 6 0x75437f8d569a0b07646824cb389965d449da8d190a4e53ec79f8c7894ab187c67440d982861f7a01ecb5b007a0cac6ab403d81b25f540ed803c8f571cac32c470f83261c3a06cc03d01b2145ca1681db0f56295206cc03d01b2076cb328d331d191beebf3861f1d69036601e86fb0736076c6c280d92076569c8a68a55087e547c8a983a307ca56aa52ac65522be05f66d18f491b2103661cd81db1b0a02d405d817d087e454c06c83e914a905f632a817d22bd1bee01e81db26e20cbc39a97c3265e4dbcbe584eb09161bec2a2843f25220c5c18e8cb29e9318e46ce4dfb8de25bf47b64cb38dbe37ec65991609a67361431797e722b900f65ad8f49007a355c6cd8d851e923674216831f06564abc6998dbb01763d3e08280f92101230e05d88c29e9b073c9ce4f4995423d246ab431589ee13e418a4f499b42350c6c28d9b0f6621b47a3832b063a34ca7a3d3890f7661ca7a2d4911aad3d0e27384f70ea5234e06488d28dff0c7419586fe86630cc41ab4f4189961c6c0c58fcd05d93cd61758f35002e086a4d2d5c513493cfe04897349e6f0cccc454f3589963efcace8f0c9e6716342cb871a9e5f26ac9e14f2d865225a2786c21b2ee2002cbef4ef19b46613c6d04ea5ad7a346e2778f2899ef106400d4cd1865e22125bfd107118d1016213840492cb21b4b09432386461b2ca3f896494fb127c24685e90e3529ee9fa84e709d25bfc9e1857b0add259637a93df2c2e1b2cba8871706ae0bb426394fb2821239e4b2941889af1cd40cd44d589ae13520cdc1a10a560cecaac819b24e50c4e18981f8915f4524020487394fa29ea419ccf719a11d263a48ccf0c3e32e2416d225231a0a2c83747498c421874c3c8ea48e7b0f744254657896620b2323d2c111b5135626a94288bab05143ef45cf8a2a12e4ae087a5133516c631c87230a1e186c1e897fb106622fc39e44e3896a01b44394309aeee36da183c309060e0f7427e44cd89725a74a50899a87df13140e68161030d0d3e214923a8453191c457421fa016464c1209228843b41dc916828323ad081e79a889a82e312c4a3741259df65ad2059c03d063e3442058cf3518c500f618f953f05520874059803d00920494b0f820306be03ec07980b0824b58ecb218750816301241548697018e099c00a94f2807b0aa4058803d22f502c615480b1043a02cca9f812502e2530c01e83410cb6081c7ee821f22ce08a407d90de84530aa4bba8696843f091c974888a83f74ba4b9c403d81620aa4a9f821d016604940b88afd0c4e530c0fd8279007a0e6cab191cd07460e9c8e780f71fe100f6a9f821d016604940b881fb04f20aa405894c30cb600f42238697045208ec2bc8a3911064b6cb9c909b01be3fc40178214807b087415480b12a7e02cc0928171298607ec11d82790af22bf4313865b2ac6473401e821f0d2e5dd4786821514723fc444180df25b65ce484d421f81f644120fdc2a901663c1415480b12a7e0874059812502e2081c7fa802f298607ec2bc8afd0c4e196c34b821f042a08a6bba8f0c8447002c00a80c6843f0e6c1d483a72ac647da10ac0570b3e59ca103c2a901e60d7a0fdc2a904520904786976f1fe905c61548c6303f6081c8fe8229048246a40b88ff8840f0aa411d8239044640540b891b883f70aa48cd9181048e08bc7f2916f02e303dc02e94f30d2d0496a9f821d055204941af40b3843a02c4a9f82a90166591c154835f058a0494bba8c630d2e0404797919b1fca091c8c0412584c209a402e94f32ecd02ce15480b30b2e049410380432a7e59140588171152a3fd4861817723c105c641e8cd6824b02cc2cb953f25a20d3c0f3821d01620aa41a081fb0dae1b0c1af85cf04fa18943a4812504ce039c03e831909f23bc497b4125aa9a15bc10a8121a5ee0c62059c34f05520874a9f875101660144ae8844701262dfc1f7810a81671d4405880b32fea0b24026978d029a0484397831881670d3cb27875103ce0874a9f82a908de0d7c38b81db039e1334059954d024a002c10a8f2d2c750496058953f055253cc10f86970b62110439793ed09c613942758471063204940b840b385520d7c3a8834f03ce087413380e7010e58ec16d80b305770db477840b385520d7c07380b105765a249f684e709d602ca1a7c7e92c3e080c005953f042e0aa410e87e92c3e080c02192b5069e195c631434f855202c441e906323d23fd48d291ed074e103210ecd1b043a079c54780b111ce0d3cb2282c90ea243e433d85d51e3a1cb43a98eff89d60c621a7c8e7043a079c54780b12a7e0d3c3ff80492da2175406380a51dfe1d44796c2db057a515a77fc1e70e5a62b21a7c2a9069e02c450dc83d23e5239e154821d069e5e2c54780b1040e57cc0268a1b23e520f677f91d6869f0aa410e835f039e079c5478341204a173c28c86c106ae0c9c473834f040220f42ea94570ea90d3e0f38a8f26124eec0a4872d0baa080a10ec0b105523cccb2390252a7e0d041af8357039e173c19388e70a321b0479a8c631e5a039c10e8341069e196c15087f10fce42848eb931913d209bc8de867b23753cd679a8f2f043a3cdc8f3822323593cde11290f69e6b461c8c0824304563f9410e916e9e6702c4154834106be5b440798f290b9e14643608f2d18c63cc679791872302090c7f24f2f9e5e) (q (ReplayFast.packedGroup 6 0x4b414483e30ada05743be495db1363002230d63708c10dce1b9832911965bcc4ae4373b13629745f8896d1e1a2f24178834b06e6202c0aa8481274a4e84193950292db626c098850d17f2186c81c900f17f6231ca6488572aca2fda33cc0231b623494011806109863cfc33c8aab0326143409884ab035625b463b467980462aac0c986f50a1a04c425586b71fa6055c0d586a70f7a1efc987871b0f62214c44f8d810b6e52640bd8a0306860e9433c8cea9e7f626c603496d8f7a0bc44b64d259a4a357a6aac3290326625c3e6812902aa4ee2692c0610a1a349469b88cb1f0a356a69bcd5b17e61ea46aa90391aa534960118d6080c3008c03049a594e60bc45ec406180c2269469283290d6e34dc92e984f10da1eecad48aa90252352c757c2b513ad34de6d48aa31d824dd2692cd4d00c2269415a8dab26a6497443687bb2b5204a455589d78dea132c0b282eb2af660dc492c9252ee126962868d610652269450c984f1ab625a467449a5b02e232c71d469b8dea0594ae282e88b1337246e1984f1b8d0b16c278acc80c301841628bf117e61bd47f6816514420ad42c486a705d6249479f957b025222ec5ff42c580c20d040ee9143058a2fcc15a8a5d226a44a437a845902620bc485e96d505a60b3c8b0871728fe43ac34d82eb055e16a43db821b0fa209542c18fd4858b11644eb8a5e80c30184915948328be4e7406d80ef01da19546a38459029e270c86790d50cce4312030cd39134a132c8768161307a07245df806101a6036cb03818d0036037c07494370aba15940f381eb0be6158c16249a59ab62a5c4d2850d026252146ac925d10da4e246af8a598e86186c6a949a58f7621b492e8d58930f17acc35497f8b823aba1d9c5c10765251e245849f306d241614487428e9f24143a7940e8b6b16d4909408b8286022a011d491004524ee0d383eb1b15241639a8f60920305b4a2040238046357247ecaa718064d4c6d3462b8dfa0cf47d3453ba15e44e422d9140859b556419d849f2a6d02c6877911b046a3f1a011c2cd004614ec39a95870c821924b2086f10a52116431589c908b202c4315d3a91eae33cc00d84cb02ca55d476a8a59134902c67ab86830cf6177400d83411daa0c94100862b01624cd41d8453b8a761bc47ab96412e5219ec34189932546079c0f580b1003e0652315cafd016114ee2949575264e4a8a011c2cd004618ac47e853b098657d4ac786a70b6e349455a8079156523f6c45832711fa1bc424d908b0de25564a4888eb979a30846628c228c57130c378862b1a5613a43b3832711d623f6388965c8c5718ac475c53b0036130c24d95f52b1e20a435385b7120a240403c88fc8c571bc4aac853b0036130c378849b211620a44a6893b198a253a011c0230c5611640a7834103660774b2f8a948c57524401198571811008e166862b00461a9cb9486410c8a264c9e18fd311d5008e22c93ab1326008c69b474f8c92006a315c62b05991b1e9c5878084c307a40f382a704c1008e0f680110046079c0a682dc8c575ca4324801b0de20d04aac81dd0c8a1904a48862b0e2e251c9e1462b8de24ea4b9486490036191432094912ab217742f486832eea18ac9e1897e8c57006400881e71276025c31542cd9eb60b344c34567adfa145c363874e859b0b3422c85668d4b15847b545678de21cd43b28f7b26d61bc439a8765099657d438e86e30d4a159c7b74f7b8aaa155c7b7d02b0ca53c3614a8bc8859b1bc4265871d09ea57d40eb86b927e210fc27484eb0eca4d8c79f81851ede0b349488318930f3d6c4c38f7b1f0e607c25284cb0de2143422c8d3902ca0ce4c26934905da16bc15f8533182e3c34436808f0f764e5445b4f879eb651ec6ad49879ef61294286853310ee204c3789557064e25a44c34f858526335a7bdcf7b1a893dfe69182ea9ef73d6c26586f10e321b3c38e8f7b0e6a4d8c79f98170de2555c1939491126638ec1a3880d09961c6435389a10252062c0aa8ae117fd3dee26594ab135f26bca364f77a25a033a7b9c4c32b1d3dc6b798e3a9edf0b4cafa4f6b8ace194a7add8571eb502b628d80ac9ed351347e94f63a7862424b78856e9eb73d8c7ad4f678d9657d27b1d87b28e652441938bf3032652b4a5187111ab13d6e7ad949117e53d6ec3d98672de63d16193988a9d6b0c8485286d528ae49c2714cd9f154220ac7148f451d6938a66cf8f63067605f47ad8d9b1b0a2284435883f1ece503caac86350c92127c6c88e292a6d3d9e450886d1b423d1c6704f639ec6355c0fa8d429ec705f47ad8da31b42366c28996551aae21ac436939d28be4e949c480ed01de54ec7e2900e9ec30c84b104f5f84f643027aed53b2c3a28520becd9f02fa355a7a4c1cd296d05f60be8f49007a6274a598bfc9e93355c7a4817d29062ff27a4cd9b1b0a064c450886d0f761e9c670419b8e5e145c0cd417d9542367c0be8f491eb7626c6ab4f499aae20aca488eb59b464d2c5fe417d9b3a2a846cf8d9b1b0a3ad46ab945f0192036c7a48635309a05f27a4c7b310d620fcb368d909d6b00f46cd81dd10560bd43d988771026621c01e807717c9239e0e888e690031e2c400482b807a35a2271c4e300da1e0c4154e8b8df20ba2699cd85083e10b437f8eab09920244c244cb383aa32ca37fc42d08523a2a01ec03d1a86) (ReplayFast.packedGroup 6 0x29843918d07308a308a1a1c3410a5a077422c8615029e243c56090ad054e42a460e8343294518562b48615094a14b4286895d19562aac92e886d27121eec286813126a6069ca42890517dd185619393a114fa1a9c270861514e915a62968cd284c3004c011856904c21bbc8518d448ddf004c1ce850d1e961accacb908b0d4e1b9c9bd8dc684c3008c009839d0ad2098485186ef17fe1adc55146ef86522ffa130c0130bd20e7428686b30986565c8458fbf04c21a9c35f86e71e964dec3778fd318511bbe2f4891308920a9c7d846b38d66309c7b88aca8d670ca461345698bd211642b48e050986428cacb908b1f7e112437782a721b21b8c2c997ba8ad336acacb86bf0d9e17a42618fbf0892098486c82a70c6215a47d8469bb036315475e96f316090e7600986b30d36208c0d0845921da520cc1e81a30eb2085c00d839c91f70a2c816439da1da07240b084cb031255c47768ce701d2037c76a86250739208e68c86cb0e5e068419094950ea21f543438f1d10451a6e0098fdb0d350e361f1838d04860eba34dc6b311f6116491583370d3523ee35981a3128234e400d81c902c2132ca3693b911f6582c094950b13c125066de801b09962794a3648fb8036132c4d746b380263f6c35948e99282069a3dacde7198a322a359c0130f6a143422c86b31546129492e886d0f76173447d814f11d2517c9ce80ef01c2617c22f90cf203e0f9c54e48e9a4ba21b43dd88fb30be497443687bb11d123ee0d0872f08b21b2c0fa83212c3e1f543a88625246223a422d921b06d23c541bf48e99772069a359c0130f6a143422c8131095623a40a7898d26fe497485e86a710da173422f836f13221bd4a2f94c501da03bc06d80d301c223ec867968f203e3d7c3594991a4ba21b43dd813126fe1a9c9db8d532a163ebc67f498d8f6a3514474c13103421cbc00983410d9607d419083012b2e1d44b0f87d508d61894474925d10da1eec0d380bb13ce21f4a2b48e9826238bc05d81a70f7a214cab289ef1e2a389a403c3410d96565c23583210ea2189430c961f291214342558e3d100e14c420d88e9017658144fc8a7b1c7123a620d86cb06421d44312961f291228a49fa8a7b298a3a0a403c13110da1eec0d380bb1c6d1ed601187b51a962a54403850d026212ac6a2878110da1eec2e69389034e280c50a83eb1a7d201e6db8ac1121e14342558e050f0221b43dd85cd271252140d38a030e860fac6f747b5804648ac6af922b1ac22a5c25581312456143431b878110da1eec2e69389034e280c50a83eb1aa518de9158d5880c35304270401380c2004c31b985b1a8d18de030801300464dacbc7843f0caa616c6a68459029e617c86a86391a81068e06d983c8027004c6d28d4700c2068c6009353154a53dc6ad41a380c207d46ad401391d2201c51e80611a8a34e4aba801309961cec0118d4d1a72059492e886b0a1a26444c68bf10326616499690910376515439387250c6a18dc0648d410f6a04a40d18189031602140809692947b23a4a4188071a7123b61939466900f23b4011806111d253dc51e873b1e8205cc4034f4b86824ef45f94807900e2fca7a0c341067e2a22476c0610e5e0c840d087d511da23a2786c6f52fc928f60308a3d11d13aa637a81651e8128f6a7b8d5891db004cc1d48e991d22a544748a3d1a8a4d4c5f848e99e1a018451e8ea900462aac19086cb0e76143452e88e911da064c30a932d21222a5c39387250c6e0ad4a2d87b49e1b2a8c754c061147a008c75483210d9613b428684591e1a49749a9886d17e6173437a82b514062fe416d82d906e201345fb814d098e4c3c22b81691e7f25fc1754f0d82621434bd78bfe9d5336ac9a98c06947b28f454a8023147a35346a28d3928be036c92e886d0f7604c42869485269a1374b7b8d40947b01840fa8a9700c207d409886cb0a1a356492e886d10ee17344098a0328420dbc6348a3d1aa2542c6a94ea7851e32aa669ccd3159d3a5e094935c900f497443687bb10d64aa4252850d03260ca4a2a81bb035a32ac9d895cd01360a540ae82fb019e1e7c403416382c601ec0c643018e5e1bbc15e83009a4b4e8c6074d0797c24d4c6834cd39c7a4d4c6154c618652625a087c6cb021d07be39187b90f8607ba588d48d05ad25fe25093332fb525b62868f4b29fa1c4a3dad25d10da173425288bb0f6a117a4aecb111d7a4d4c630490d88b2053c48790bc8cf33b049c841efa74a23240f7876086e71c6497c871c80c3008c22c806109863494c4d83730cf205940eb9227031a4ecca1f877d00ce04a4193890d12ba36bc452989692bb3afc7548cd312fe3a5a486cc59188e2f644bf8c408cf30dcc0118db70cf20ca435b8aa892171adc55f467980c23494c4d8c0506e70184692989b0986008c286845906e605940eb9227031a4ecca1f806702521df41938679121630040c981ab0f724aa49d281f292174ecc0948165031a019c37a890b26ea232c35382950e364c547bf490b97f22fdc4bf8bc88cf3143433c8c5b1d4e3a4c0c988afa6ce559233cc50d0cf2064c0d587bb101a0d1c14a8c768efb059437a93a1115d19e66248bdb12fe310a1b9cd2500c2143422686790a421c8c1b9895d03260ca446598392de6243448581f9119e23543dd9389105e4d5c0d58a15013e17fc0dc81b70266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbee0098d4884eb13ac9fd41bb86e235f204fcb1105b101a6011806900260e3416293b10a1a1294655827524ba21b43dd886b2552027c15a83211806064cc4881bb2b9a56a40d6809b02aa05740ad8129026623f44dc89bd06c21dcc3b782db1afa1e7440186a7019e0bec4f8828f0ad90e3604f81f504eb004c034802304ea0d0e601984f1b650b161948c0284eb01a4011809f24ba21b43dd8013290609d426f8723269a2c3213ad25d10da4e242e687bb002614345538db30262280c49d8742813f004c6ae40698026369a011c013004636d2009c01300d2205c162802300260e74034827506860ca404f8d452122497431a886b255206ecae680c902aa0e3426584590dea55d4510959d1f7e1a9c35d83c126fe0afc0948041031603fc08082bb28ae1a521c6c2c50652424431a801304ea01a44e589c924ba21ac95495cd02aa21b43dd84a50996143465595a9051a04a476a818b031218940808694813f0d0c04f834fb09e352a04fc4cb0b121bd40c985210cb614342268e0313a627549ba88cb0e46497cc1c81f90d4e1aac35888cf11a2531438d87bb271220bc4138ddf0b6e17a40d5900f0bfe027c2538c8308b60e321a1c4cb08b20d0c1108d390dea05949d48a210d4e0f0415f80412b7e30549bf8129031634946078c0d02020d3a1e0c4cb1f7e059437a8f3486cf024422397ac86870d0c37a959d17950d0e5e5959d093e132c7df85e908b20a9c047826904ce062c02683c102a109d60348013102e004c03482c5073a17741b384ed264e09d40b284cb0dea0ad4175897f14421a9c0c9850d08ee49741a188bb10da04a43dd8117035911de51086a726ea18521b3c2c500260e7403485dd0652064c23b865b0a1a0d9c30a84a524ba4ec465589f313ea21ac436886f255206ec3dd88272b9a56a40d6815502ba056c09481330136193cabd83610ee632540338e2b0f3a09147bb461588ee36a21b3c32903261484286844d309e4dd446587230d6260e44f589ed03f2233c46a87bb271220bc9ab81ab201e027c2ff83fd026604b414483e30c4615b41b3888c8bbb2fcc276932704ea132c0b286f5056a0bac4bf8a2113ae0b4c7c042c580d20e740098023058915a617f830305d10b161628d4d08ef1cbc36589331a320c84a4485dd292a1d4427586250d0e1f5478e93f4858b353440b8d6102ca1bd415a82eb09da4c9c60384cb04ea25fc1628db6868712940b293a1064e143465542c582ca4e841938dab03261434252878112b621b43dd95a9035a04a408b427582ca1bd415a82eb177e55d426585e901160844109864f0e364bdc0138f6305a61b3c13a928e84c34fd4b98417992fe0bb2034c013073a008c2868459068201a40bc94a703ba553c0a782610dea4ea457182c50652597c1a186a72b2e11ac53c8ea715710d0e55c8ab113e22aca162c341294e0774aa782610dea4ea422c814f058a1a9c38b85dd06fe297c22c81311a4a42c2162ca5f026222ec60a426188b2053c1a081dd2cbe2ab20bcc17904c21bd49d4827115821ed46f742718d960c8415a961f21f109861308915122e2b04365887d06420c04a2b875084c337244fb985b100d05e61a085e92b46372437a8271121901a6009839d004609841a1856900d20b1452e86f524ba21bc3d8813109c21a9ca628477134a31045ec806d02f111de286925d10da1734501836309c204c49c487bb10d64e94252865b0e46403c35581a707d6185419393cf102250743b082f105121bb42fe893908ed18561a0852d03ba18541788bd08c2b04c422c8d27215a05549d0814e80d3497443b881310de1ec443693890b9a1eec2868615185229844a28949179a403c0988a0305e20d2c0d383eb051201a22b4c02300260e7413083430a1a15a437a869b0986126c6958fbf0e3a1c6427385b70d4e1acc19493751e12244c572891115e2269c03c884f157e2bd495493c3087a0ff432180c908291ace28686b314e6299c4db8a648d671c4c42988c5115a31045ec8cc5188d1a6e37a869b06522a8cb7987ef05e2332a34dc34103ba11646298a6d17aa04c44b682f1215a1a9cb6a94c5187e59d40368fc88ad3008c009839d04c20d0c359849b0ad20ca454b96f30fde0bc464a456991d629821a1c3430d3615a4375935315551bae53a8bdb05e2307469393af02aa0c9c9d0469b86861bd422c85250986126c695871d0e3213942db85dd0d4e2f7c34d8fd3122a245c5798ac115ce01e4b988af7087a551424e8f3e8d3729d45ed8c49198a310a2b4c50d199a315458282f1032604c425593e2868715a4615869b09362b3c64b8e37198a38b2162d84f31222aa2130c39d0026008c1308343058a1bac377984f12151bbe1ce8bf08dd70ca45f84615b09e624456642c584c2008c009839d0686497443693890442196c28682c50c2a1bac377984f15511bbe92e886d271221ac9d284a50a1a29cc47188e1276250743919347201e1aac35882fb0dda1d842fe94088dd7497443693890b9a1eec43593a5094a1434098989109c2280c65581a7290a1d843af86ed0dd61bbc50a8c048ddf0d8c2fe83eb051224f423b4615864e0ca49d08c050ff229f2162c2610046004c1ce834324ba21b49c4852d0c2a1bbc1628a608ddf497443693890f76143409898911852204480781a705122f8230ac3291852) (ReplayFast.packedGroup 6 0xad487c410fa6d2052425e86cb2782556cb81410d830653dc1a7810d03065244177810f07db6244550410f9602043ca5142ef989e2f4c535810f05dd0d3e086818329ee52442838d850d964c3c37f853510ee204c43687bb069e064c3d38d2d31222a2a1a7cc4f021e25a45f2410f864e043a0c1c10d0306355a177c7b3052a0bc49d6418397e6060c6ad85072946064c7f08a8712d22a120c1c73b064e0ca4544410d9ab2259c6cd40ad815a043417783ed03060d3c6a24183830635321f6c17905de2fc21b3c4bd0d9a4f62182c41d2a490bbe0568967015a05e4086818305de051c96289db06de0c141f6836707ea10247218c951c560ca42568cab051e33a2204d84f1c5a38dc256878110da3d1c68743f5985230ac611872307de2f821b3c0910bce56041b343ef8c4202ec404965109ba0fd21f6c18307da309a08bc6d1022d0fb64ed865b0c2a606c0c985231c7a27ac4f68e2f0e4607e4c1c88cf11aa4e249ab8a152b9a0f8c42e4305828e12f4238983685df02b40bc810d03060bbc5f98305309e3582177c179015a04340c18c2705de1b9c99d42ef9c7638f4565872330ed060ea48933d132612f4ac7897b0d7a27249af410d815a04340c18d47097a352c69f82bf8a0e117a0c1cd45021b02b43688117021a02b40bc82bf12ce060c1778305959a624472142ef92ce613c28384bd0bfd0afe08680ad05de1b449d586f1097a0afa177cd5f1ab60bbc28384bd0ada2a72177c6d1097a12c43d98d5b10da1eec418938908ee354a15fd3c1056a0ce4a20984d05ca50ec0b785af14fe5bc412782dd02920afc275848325ed0afec268339056a1cd41f6831b2ba64a420c1cc050da2297460084bd0f6621b43dd9389106212c423b8bf8821b02b43688179021a045c1a081dd0306259caf141838da212f46ac93c1056a0ce4c2682e51a3a088412a8253049e605c7e3855b223e444cbad8582822f51fc177410d82f22ffa056c1790026045c056810d1bed050ead48fd10f7611d44b2410d982637f4c278dff1b0a1bc4b9486350c924ea42ee40ad8026045c0bc83ef1bfa355c05681650996361428386f51826613c0868eb706724d243be82ed057e0b04bf181430252060c0a895a9009e1eec43685350836107c37f8eab071e28d20a1c4530315043628386f5085a14d443693892aaa5ec2056cd57068207746098dfd1bf23bc4c26863506721cd429481931b0a141c216861b0a6a21b443887bb2712227c0d697b10ce219d405a86a70b6e0a3428d86f50e3644dc24284c72fba0c1427e80ad0812043208bc1790026050c32d8d572922045c7788bfc822f0ad437a84ed189a3ac45168a2b1d66064c2899839119607e419488cf11aa1eec9ab81ab295a06dc0948af902aa193c08b84cb1e7d050e00981791aae1bd46cd85070c6e3abc679812902861a9c699853510da26846d046379b0a0d040ee862f22ba1becbf38ce88c471e9438b4589839a4e62180c5150da24c44b97814930865472177c6d1028e4b14abd96ed0e2d07f620f86ab2cd9063e1be846c82f3004c311817903a228dc7ed96a30f5236146d085111b3a40e46c8417980261ac40bc818f03fa05840e494830346067c00d89c9255507f654a818f8b1248ac54b41798026188c17781a102e61ac4295830102f2063c19b8d3882f31ecc435883f0d6212f4228852b0c6e1bd40b6833728be128406480db071205e46cc94f91b1905e637a84bd08a21ecc43693891a061a9c0bc86f5097a114498781fc8c6f34e4180c6b10c6e21041804637a456357c91587b310da4e2443593a50962141c3588a150c3218dc63482f10f6621dc409834b18d20a3c66b46378e4648ac36884bd08e218dc2f482a70e361b9ca0e875d064e18d4a9b926101de1a4a31bc72314b2356a238c49f26750bbe00986230c6e06840b986b10a56370c19b82ef031f12f4228872f0a321b2427e969b062a0c6c0c7929e85df517c9ce80e701ae034c06d80ef05de1a6c6d442ef8dea05b419b82ef0a563f9c25e845105e252f41768c83057e11c4a9980268d374e74a2f80ef01c203b406d80d301ae1bd40b6833705de039c25e852b08a21bac34d897f1b0e364c63892d9114e35e2375c6eb302a0d2c8fd9063101a4e246c383e914291bae25e84510dea1284af086b3a8e20e62358cd432456355a2ebc1d12d450c0639781a106421f542958519034211449b49703009e1b2425e83012b22574496b94a127ea175c2b74623b0ae188c6a646abaae614d234dc16d0a561bd425083370bd252f41768269057e11c498180510791188e9158d6088bf10b422f85348bff363c5678e431ab61ecc216845f90da1eec418938908bd17766c895391aed16260b081c9028e4ee22b6c42d0a6a21b43dd883127122aa422fd7b10d4e186c22f87428a6f537c9674477885a186c29b845fb0da52141b7935a87df004c6cd43c1897a1b244bd42fb895a2a6a0ddc50d115d01a69d295028027004c17d40238c725aba009c3c107de008c194819300d21314009850d03ae35740b2935d287e04a40d587b90f7a4aa442981b708ea117c0dd8d8a87df0f040098c0300d21ea400d84c5002626eca36438d83ae05840cf87a900360e321e0c02300260f0419486b7154d0f0603480131aba626c601439d83a242b21c6d437004e050c1f7406980d2)) (q (ReplayFast.packedGroup 6 0x65418383b0821f004c38185150b9e13340878655038e316475f934b1611071e184920124a2493208fd4df2b09043e983841b023e2aec08781c71581043e0878a74823f0ab460b811f1c150ab6009930708360ab408f8def2cc225aa156cc1d181e16c46084197a922357ca4881d1152e144c0098d5b05ea12dc5f9819302ae065c46081291aa60c9c988861b0d4e61a4b3b41f98e6a12e436997112b0a09a20f7c1cd26c9060e28a84d68027004c0c141c78a26064c19493750e461a9c98881292681047e28997af055a4dd2009c0ad0026367c0568305038e047c05682c51b66300c4dc89bd0a26064c9ba86a7262204a40d587b903de07e2162c5d7023d071e05680131b3e0b1408f80ad038e36d436b972f29e2052428b88a927f25742162c11f067a02b41a382c5154e300c6c58193295a14443e387bb068606aa1a3d89b023d0d0e09494f11a910cf6936811e862753d41b54305a92236d208fc0ad023e35220bcc3d10609047e0bc8313150e0d1c056833d0686047a1a3c0ad1b6a05e4a3d8182867b13b40bc80ad067a1d6c18984bf034205845df81c92906067c3ac96f50e020d1a19ec0ad067a36d21b5c1610392067c247433db03e05e2189c0ad0026367a0bcc0ad154e0cf418980ad02f26244601433d862605e40568c510326055c19495cd0f8e1eec75087a71a610c4e19e831282f302b45538183273a0cdc0d0945f01b603bc076811f02f207d40e341798f6621b49c4833d02f2071c05682b506ce36d430c80ad142a36ca1b3c72b0d2a1964308873906350d1e4dd802686030dac1b68cf6857f1cd44284179838e05e408f80ad1b5a02b4009817d150e12fc6d982bf1b1505e60bc833d023e02b41808c03312236d219ed491030505e60bc81c7815a35220bcc179002602b4bc6817c82f305e408f81c706010c4e0568db4860302b455341c7815a1ecc4358d5d28be032406d8dad1b6a36cc6cb84272ad1060e0568d5c82f302b46ae816d20660cf442884fb0e66071c06d86530b5e18aa08fc0ad1b4d043e53385b114d102b60098179015a043c40b84c30d6a529c180811f0dea425424d87190d4e2ff41948182823f0c0435a94a7184a047c35393751b41047e08f8da086031ad46d183470602130c69584e90d6a3614c3f8f451326561c31a86410c8a3cbc24d831315410d1e35a95f51b450c0635a8bfc83074dd457f8cc31d1a055cb2e82f124dd047e92f8ac92b2e0bc4647410f815a05e40878183068e047c1df86a70d920c049ba8daf0d4e4dd43649227114a075c6aa4301874236c436483a11b6e0d1cb7783a10d4e064c0eb914f0601047e0bc80ad021e060c1a3811f06ce1a9c36886c9078252446d843c1a6ea38220fcd3a503f1047e087811f077e1b443648d4a877f043c05683670305047e0bc80ad021e060c1a3811f0d4e1b449ba94911a990c0628981ab0f862324bd88dee823f144c08780ad281605e40c1834703261454261852526225cbcafa8129009e06ac3dc81ef25522714180887b2d36047cbf78327295a2aaa180c9090dea11449e087a52ab60f042f9928d0ade0efc0b7830125910f062d285a902aa5a84a6b4347868e30021d0c525264e55d4aa44347868e0d9c3648c0486cf1bd41a7c51527f2207c4cd43478a2a4c1c9fc843f2922301c5fb8bfb26ee2fe2180d2f707b5060e056810f03060bbe28a93f0830702b408782ef0602125c6ad83471a96060c35393751b91060e988972f02520dbc0c143479b8e14549fc988b064e4a4c98380fb020a1bc440f8f6d08a210fc292873d0a260d1c0948f55258206546764347a4f22a52180c10f060202b20c1c1930a2606ac3df87bb0f8607bc41c880d11922b3c71b94210c36325cc3684210856060a0f7c32903de232a177c17917e5043e05681790026043c177978f21564dac28b93f9087e36145fe8df9292237fc1948ab71be218e4189c193295a1f2c6ee90b51be10bbe00980ad021e616c6e0410f8026368400980ad021e05e41898bfd069e1494993957502ca1bd4261954905de3adc9ba86a71bf24f0415a81d7244e3dfa177c513032614b41778347101a075c3dd949327650d3e29293272aea0c9c19487471b450c4e5fe852d29224fcc6d0834f032628cc5188afb1d6e0c4ca56434f85de232c570815716010bbe1498464821f004c6ab410d8a223612056c179015a043408784bd0a321b249b49703280e51dc1b4804f05de1bd49ef8a2106ce5314adc83a085df4da409483ed05de0f041a789f707e90bbe1778a8718110fd6b8183691a290fb61778a871b850bbebc68496821f02b4086801302f20bbc1f68a210dea4ea41fa81931b3636140878ddd095a584c43687bb0f4e33ba1f6c3f51b360bbc087949107d90fd60878c1285df3704087d5a304e2355a086c0ad02f2004c08682ef07ea4da409483c10812043c229892f0285114e2838453065228644b48cd488a7141c9b481292b521eec4368535085a37ba087cc0126d204a41a0845308d6043c6074453897a1b2437a871b26d25c0c027955a88130fd40868e0117fe0f049b481291c0a33d41498c6087eb04346a143ed87da37fa177c179015a004c0868d571ab22fcc9b4812905de0d3e194814285df0f046e441839c5a532471c410f885a230a086c6cb0306043425e851927821e9408786cb0642) (q (ReplayFast.packedGroup 6 0x56c0ae87632f561eec636859d035a15d4019809b13aa274c382457b93d626b22b6c2f31905071e0e382c4880b55e4c23439d80d62ffc1a4c197069210141ce45619eba004a202c8ed0ac22efc0d08013080a0bcc0b09527032215b40fa8997175631a22b6d4831abd1586a418d38880b0f0443b881328ce0c9c1a2439d832e520c162438d8036036c15d89d08693065ca41981f1ac10c162e18e8e838f52440e342c580d63562109c06b1a89071e0358daa83371c8c64e419780d6004c1a0819703ba071a0cbc19b0426065c1e0886b152e517c06480db153e0ace31c8404842701ac1a0821303ba004c03b8a5c842706840cd875b032e141c1e0886d27122a5c19b939d28be036c07680ef154a2a5415a9487155260fc1b341c7880e29720cdd87b1555065e551806b858a01aa087c6a7287101ae0cb810f015a004c1a0989d1c5201ac194819b0a1a064c8128293038e526c34e843f0c7202ec57441c78336004c0cb806b06920ca43748407021e02b41a0989d1c5214340c9852d204a0a4c4b4949b18c25dec3e6869d1016203c31c8133025a11fc0ae80b701764e9441a8827019e54b43ce87a10e4a1ff43c4884d056601bc0e38431202203fc8f991df05fa47d2035c34100d6004c0cb8517313a066c54a865b015a0c84109949127f22b1426c96c684270d040cb8013313a2aaa0cdc10f015a004c1a0819700d66274714819303360ca42b68305154a0c8439783410a2e6274a298d2b27de1d54245848d2dba1a9c312921b026e0bcc7858873071a0ad4175819104263ad21c6cac506e22b1a182c06b021e02b40098341032e6274714819b065215b40c98abb28a62ac4559985f0375066e162806b0e5e004c1a081970a2e6274087819b06420c14a2984491a56587c9f796dd09161b0c90d94ef292226a447a9824860b356ca488b0a858b043c05680130682065cc4e8e290a1a064c09893cd0ac1066e560949115590436286810c832f01ac28b8305098a075c29f843f0f8a004c0cd8197058a2fdc5408bf8860b065c1628013060a40940cd865b015a043c0be8197058a621c40687bb14ba04c40d380bb17f1066e0cd8443032e0b14600419b832e0b141c68c01021e02b47148197058a01aca298a65033630321c6c39b021e02b47148197058a01ac812838d06e202ec474813114be0c84b6e921a871b043c0568e29032e0b140358c0f0336299a162c06b258e01ac28b9295058a626c6a842c5821e02b47148013071a0bd409887a9058a626c6ad85bd127e505c36d8d82871b626c54b42c59a2e01aa0cdc2c50d4e4fba0cbc06b0a2e4fc4009819703360e34035851727f202b426c810f02fa297417a82c50d4e483c9f785f8871b301c0cdc1d100d642cc08780ad032e05f41c6801300d607d40cd81d12a510e360878013029e243c72b839c83f304c40dd4197821e02b4035943d03ae38a422491250916345c0cb872930fe264ca6d86450c8207e4a29851727de0c8436a8755129e25442e5894c83f352446044197821e02b4035943d03ae38a468b851714ea065c0988d8f03f223a2162c50d0af6004a0cdc2f5159e066c530406b871a01ac08a801306826274194810f015a160c71441c189521ab4230406b80d630140e8939d1abd01ae009838d021e02b428985a5098a075c035817d09521ab42308e971a6d01ae2d281d7098a004c08784490a7e13ac162922700d61ea40e0801b064e572c4d5946d1a8501ae0098bfd00d60bcc5e442c5858a572c193933f1e950b165fe8449098a075c29f84eb0eb226ac1628d428b4b043c0568e2908e2169c54b45838ada2aa20e3c4a90b7a54bc0e3456da046004a1c6c38d10c60e346af4561802612a40989870871b004c2b68341313a15b41c685612922160a2b0c013068262742b0456d8ada0e34a4885a48b4f626c52e45a588e216947a481d70886004c3568c231ab65ec446388c510ae20d4c3e870b0252562c5e645a591ce29722bdc13105ea15ea2c1c471152d15ee9bc848128c115b62b6838d021e004c05686ad180e13140b081cd22c2450ca0d86de8adb0e346db856188e22aaa1c6c10f015a05f42218e28858b2efc1c641f99b1e02ec812410f85de07e4bc6810e83f307e428a93f883f315840098a9505ea07e41628bf083f3004c54a82f50d6a043c25c8515015a35349a884d90a7a0414080920f03f231f22b0d89b1a71156e2d0863e89f70a9c4c344f38d9e5bc226bc0310fd5133637a84f280d701ac0094497a246241a247c66324cd120e017867688f30fac47744778e6e15ea165c2cb2f7d11c681a801288bf1434501445380622802204c57913f90fd601e8b9287c7012ca7643c19142004a056c703015906ae32286410c92006c2b741158e46144c00983292a0a233c9c487430782148c0c986e924d211e441783e3119623549ab81b90f7606ac0198289013661dc08a95cb0ef50336066863a87db5e6c4c043db8ac25f8a1e0c51330710efe18e971a875f08c484743a1acae1d421b6c58f0e990d1e03385a686871074ae3433d97da004a184d89d18090c1e2df8832821f043cb51430585ea2972162c013096e064cbfb83290d4e51249e442ad87f62872087c6b503ae043a0e3c5bd09660eba0cbd3f91885043e0cb93070a2a12e4292845103a24fe421f810501f6043c323862f204a) (ReplayFast.packedGroup 6 0x1fea108c4651b56022c56096c503b208449cc803d1c2237bc23e8d050c42379c40e862f2b910846b628e110422383a1a2d3452a350cf60ea835e861b2154ab242f3816a234a162d6c515290af6c4e8dd68427004c55741c18e461ba40e084a90d5a04a43a0989518f90846b38847d1a0a37bc01e8de71102382a0f2c1650dea56ccae28fcf1fd9071e0eb9398838b4ddc70b41b79586627470f40cd82e603320cbc6f50d920d3a0bfcd6d0c72359a066c0cd007905c6b38803c82bb004c6b4415b802635c209bc4210b6104ce00993771c2904b63748639025a0e2c26a412d8dd214842de86db0716557208ac0131ad9043e0098d6e8173004c6b540b79ce6186c72d40ad8a2650ca045c0131ae501f60098d3a80d7186c56940339532004e009807d00d600cc0b98341010f06cc05c407d802601ac0198173068201f40ee988280fb02dc08783c110ee204c019801305ea068408a9887275e0c9c043873512024f9c6ad874f010e1cd4019801305ea04549d78327034224040b593e7078221dc409834b03220a34212886f0f6220d425b8173015a31a46af807d08e2099c0458e28810f04541e08877102600cc00982f506960a349d78327310e0684437883510da4e2443593a50a0e021c0fa82b528be4e7407080d301de036c0968db11b5e28541449068825b0d9cb47861906361c843a18db70dd21d74a2297a8810f0f0443b88130066004c17a93af064e621c212886f10da173428384ed02e602b4043872f06420c5cafc8ef51c5204c422f941702e2356c634836f074e593c6a84087878221dc409803300260bd4c438d611ab6021c6af4115822a240466b408b81161bdc15e8a92822b0f0443b881310de20d443693890a0e00cc00982f519d61ba4bd48cd703ea33a41a5900f010e19ac672410f8066004c17a806b058a517c9ce80e101a603bc076846523ce605cb47906904f6472a05bd86f04262fc4009803305ea0f0443b88131a72517c06d8cd5310e1094069886f106a12dc05b8c671a8e353437495f12f521a9c08783c110da1734009850700660bd40b980ad1c52270c22f817106de0e9cb278d3c821f1cbc0d0852b08a21464a3e40b7878221dc409801300660bd41a58d3928be4e741a080e101de034c07683251a9602dcb478087107a33aa066c14f019704c486440b780260f0443593a52922517c06d8d472d3e3532043c01300660bd41e0887710260d2c146886f106a21b49c4886b274a1ba42b085b72f5101f6033808700fa05fc0e281551199022e2db84050dce5ea2019c10f032e00cc1e0808b032621b43dd80b728f6335c3d38d52816f043c08a8321032e2a1c186819100660f0443592a90116064c43b881310de209c43685cd0f76004c28384af015a04dc0b282b526aa032c0be809f1eea0c9c0db83fd08fe056c0ae80c9019a25a419e81ad240a26cc4da8133016e529444740cda74a3394675950f0ec6337c31a980919b616f4a548cdc819704dc04581930066043c0cb830d02ca0f0443592a9056a4d5408a8321150e08840c8886f106a21b42e687bb0026141c25780cb0f4e0cf40d68d85025204b405b809f28263dd43538327193e1c240db8363113a05746c7847b0ec61c9c392859d042207940478ffa8197022c08a8137032600cc0878197061a05941e0886b25520ad49aa83212d9e4294543886d0b9a1eec0098507095e33ac4bb897312ea3384194847b0ec65eac0db87270e4a0324153815b02ba023c0e38cdf019618f410886a70d5e504c17980cc826f043c08a832101160d241a0833f1ac20ca49094115821e065c1868033078221ac954808b10da1734009811528f61cd46af833d0252023c09b84bf0992355c6a8835b1aa5045601983c10116064c43687bb073a1e9c6c781151b190c36186808b032600cc1e0886d0f76004c1a0846b084a1e9c637430d832e043c18681650116064c019801328820d14212839d99d60454674434598ea53a463b430d806631a4009842519ad0bce094830c84230f04437883510da173400984af26fe1c2464f81331981071e15d82292a82071a045c345021e065c1ce8033078221b49c487bb06920bcc0b282b5093e0c9ca1d94d72fba0644108808b25ee521c6028bdd30e62fe224fc033078221b43dd886b274a004c1a4952d09be2f743d38bf8880b5e9c2f081ab0ed90e76019834900262f242128bdc868b043c1a4819705e651ec60342f386922fca087c10f032600cc1e0886d0f7633543d38d3e838f1104459810b1162560209bc18b02aa127cab595cc821f0d245f8403384260b1415a8033032e071c1ce858306422a1c04782210652064c03580ad021e05f4c0b900b240a1434630977b0d3a223c4008a16821f1194047858306420ad4b678a870326004c374806b026e1434202837f05e60d142208d79021e361a1a2c06b1b250bce009834100ee01ac6bc8d8706e2416c05d80fb20d5043e1b881bb242a400c09483a9021e504a09bc06b1b3500ce009803305e601ac6384033838e0e742b6858300260ca40c986e900d64e5c1a295ad12de04dc26887270e4a202c406847502b6057409486a70ec65eac3dd8c6d035a15d42ce80330136570c2bd4583822a01ac6d4456d873a071c009806b0ada0ca40c980130dd201ac9cb83452b5a25bc09b84d10e4e1c94405880d08ea)))) (q (q (ReplayFast.packedGroup 6 0xac97e98291145173e83b900b0b220e6c2e785d3a326402c13f859923ae48bc30597170ff662e4850865b2452087c2bc859d2e6e59bc2e445cfa0ee0a3c8c9802b017a1e4c9598789090648a42e790a1262e17c48d945cfa32641dc2a69736800b1e2c05e800500e5172e2c991b68b6310242c4c7d70f2a4bf407590a08b070e6c1f5922d0b26079c01b836f24460f241f380c50f261e3c40d87e706ee15242c092312e0e475c30596eb0c62174c2f589830daa5ada1f5c03705120fac23c92b7018914de147836f0736488c1e484d50d120964c1385810c5e5e84365923089ab0f9cb8e446ba326077c11bc237241910d60809142877b488c01580090a5a0a242be83eb018a1e4c3c7879710361e643bf8c8105f248a4917868108960fe420590a100aa026c06742e1848e3b1c8eb860b074e15dcba388890f165cdc98590a0852b0e8c1f385772e390a3e04e809b0a6e475a136d6a92445088e2c8956281870ea41d2922904a2486a023d0a101c2450a01cc0ff228500b61f483e7245a62dc90d400996ba0a5432d844908864c1c911826d27f2599427484eb018603e407980e123e6402c85080550446011c864802d23ae5a5c18c8009245e0b848d9822d0fb625f4914867b245900b61369665018603cc805829508924c1c2218047219200b407090a101f247cc1cd80a72f22031c8c9804b0472486c45180390f0d030e136966503b60e6c14a844924464c1c32d907708d603fc04980e7077a47cc8508435171e2cc404d8849051e1e44061446ba0ee0a54224900b005611ac8f9810b08f6475c41e858888f702acb4744718b0e18c2235c26d2cca0a542249223260e0a9c07690a124f62d5c1f483e7245a486c33f86892aee48bc10f83fb166509b6136900b0b4a0a54224846a84db0a542249223260e110c13690772b4e486c1d28a4d008e43240bb920c84db0a542249223260e160c1368b9d07520e94914921b0bc20dfa235c47120ed0a5623591f308f613549fc9665088a024c28a81db01e6488c83b83bd175a2e3c14a8b3089ab11ec26a90770b4b03cc8a1447b88f6402c26a907708d647cc2d285a781f6450a2d2d3072446569c90d83a5174219bc333866d245248bc91685870b466074302978f0c51162604e80bd0fda1e3a26ac471087e2d7cabe84d488e309b45ab446b8b1203fc08180e901ea5a8cb3285452a3e488c2a19077091a11ac28b950116362ebc1e0840708e116262c4847ba7f2145c23d458988f6145c3978753204a4fc43aa858f0ff6475c2c4919304fe41dc07c80fd0a851626293900b25825914093920d219248a40bb979f1499160e35c826d173a293c0368b30877b0ef41f3922d1476486a1dec3e907d6488c1de921a8af70fa45ab454d847a4832136d30708d6488a135d2db0fce58c4135826d214200142a68603041e48bcb9291b28aeb13bc7778f288adb4b0490d4561a14209bc8d9446b87d20f9c2354537ae2e4282290cb5716b210745aa4227844e318a289c7c9173513b6bcf922889ab195491784d1aee62d9224fce7f1d0a10ac74c447f972e1ab41fa447b8c5e0e749164471971e2e645ca83f5171a186c1b8846ba45a612c90d44258a1e403a202cc2f0c3630ea1e0c1db22850e761ce8b4b175a18845e1439d86c6409430f8bb086c71874aef41e583ca3aec52a8ea283cb0794697861b1a3d0b3e16882cf14490d3e37487232c290d2600985110a263972192c0131cda36143878c32858b39e403b8c3a857b5e0461741af8a1a61f442c88530f8623140d784df302107be26281ee84230a1486f40cda27e23ec86f40cba0ca460c145920a8107032c04181d3019a59c46a240cb83a6020c0b984650026374c08f814f0196374208fc11f0972145498396a3089203ec082834883cb18743108e9e83a7074c18f807c83a707940418d45064a00f4098817303a507966a2967106490766151835c83a7053c0ed90bc8107020c6a241c79b8a07fc026818483835b0c29b81fe82cf1564c524083842211940e382c50106059c26281d903824e6401e81e508fa341440e8dc70c5e3b846f48de10c4257220e0c1d9098a064cbaf803d021a11f4682862f03a633c40e08e0d1bda379405d89430856552c6fa843f20fe569c91c41c18e4607044048dea83a738240e08e0682cf064c55f872310122aca041c0832d8a1b1452f4083810613140ec975f02ce07940e58c0882cf059c01e81cb1832306c607888108fa30320b3c1cb1a0a305a041c2bd01061f3c31781db22ba0d8c584862115d9020e01e850d03a60d3c55f88f1157a23cc52f8ab3157633c439186e90d5a12a405680bb11021d0441d8327156216dc2df8ab502ce38940418a7886c7187430f8af0869f00f4b2c8abf157a2acc558893705df22e41ad41d383a6297a15ec4b90a2a49ac52e41c788ca0bbc0e382bd26d6084a0e3c013064a0af41a7862f06ce071c10981d71b9a02ec6dc90711df601020e3c1c704250d3e0098817155d0af600982bd00650bbe23282ef00664dac1b1801318160c942618013102e27343178367073a02ec1a79070873b004c6e6436786ce187430f8e5c86cf39d43108e5886c7004c2c48bf485df0bbc019434b9c960dc472c42efa4da0bbc009832519c61b7c1a59140869f007c77d812506d50d2e00981cd18150d261d896472942) (ReplayFast.packedGroup 6 0x402c2bd8c6a8aa348b48eb9193050215422d2c005245a475c8c98013050233622cdcd6b00262d722c5c06324411626a4897748b0716b4209456d86a2154a2b0c00b0bfd14de29b92170752400a29bc3a3074a401a21ac43524490f961f2921e89ab1e2444b446ba13e40641459096842f085c10c80151e4d10d68c6828123a10fae90f918b051641b21f2d1cf0502462a130c1e704c10f0e00a800d012d0ef62d185ab0e390ee63ff81ff04061b3c38b42e38a52097c68682e325c90d36a48889885c3168c2c685f4855b4b24175429b8bfa0ab2122d2d50235090e122900704864822122c247048a3ff2001c003019d08ee1cd8382845703841af40c58c223b6205ec1e30fba135cb9f409980aa033a03ad31b0b52094c0f485870d12182c9ed96491dbe4d64484404581ce450a01ac22b241900b61fc8652801347cc2da835719b1001600480390009002600280750012164c021802d0126080a016c09920ee011491180352452002400292c1005a486c1d18b9c8133011401a8009000a01d4777809305c1011621a8004806b0024bc58004801347cc00280751f023e0c8c9800924460a6c83b96bd006a031490d83692dda164451d98b7008a48a425d839b077215e4337840904765c543eb87d9245e1e54433860525fa02f451c85c9214202648d9859b03d206c42b786f92fd903168c9803507ce03143c992b308d50b869119229000a01d4c5b921b07462d5214dc5a5000900268c991f3000a03dc83b96bd006a00241e185b1245100268c9800500ea03dc83b80352d7a47ccc5b921b0b1211aa002c0752016001400480c320ee0b8491183bd073614dc90d92b504b2092c914840d23650a56abb930929bd030e2c98599245e5e4477794eb01fa475c0718221049648a49118603214246cc33182ac80130014805807523260b84911800920ee0a3c14a922901860e6c2e7921b0b0a135214ad00b05c2488c0049077000a01d4147919307520a5414d921b0b22174a061c6890b0e50443fd91b323ae0d349e8922e80130b84911900b232600bc002807501c6428402a80c307360024914821f079201cc02585910f0a031c2cc8865014e48bc24791d680134284911807500121a249e8922f24ee0fec5d4842d1765030e03a800505c2488c805800901862e742168ba10d120a9c10f8b2e85c35aa4002429b805e594c2414005a01601d400491f3000a0a6c83b82e124460ef42b083c906d255dc25d938d079a0e441f583e50c1620f22b0c29b05c201d48f9810b0ac25c5c41e456185c2488c8f9807527a248bc333900b000a0a6c83b83bd0b062d2c503921a877b4b0490d83e7074a2e72170d00b23e60a6c83b802b000a01d4170839b077a48a412384472dd6286c2b6455b8c1e43221ded07700ea1a1cb7591d71436027405e878f0fce5c1ca8485fb245e168c21d42e1a01647cc14d9077005601d400285932582486c1de92290c7a48bc33282e0877b41dc03a80090a5a1a1cb75844b23ae286c04e80bd0f1e1f9ca84922f0e3e102c110824f0ac10a6e00291f3201601d4bc880492d0e3bbc8eb96d10146428414d85a724460ef41e488ff2aee0e441f586050c0e1a5c984862e87d7164c0f38cfb0c610f965a2841f168d0ef69e8824f245e46cc333860307f6156a14dd00b0b4e0f949114005a3e6402c8c9823905360e6c1de90772d7a00143eb9722877b402c14d91f300ea346c1cd9193047200bc0f887d70f16162a14dd00b077a488c1f596bd20ee47cc8c98239001217745ce8005085a1fdc14d45dd801210a45a243eb877a488c80583e581862d521dec075077a5af483b900b23e6464c11c802f07ca07c21ded00b04460394850862b0c7648a203ac075245a41dc1de83ea8b7303b48a143bdad520ef22bdc2492419135e118920c877b01d483b922d077a0fae2bd9222877b0ef421a900a877b106c03a9077245a47cc14484d7077a0e6c1f5921b077648a4123856d86f2177485043bd80ea41dc91683bd0ad9135e83b802b245a47cc144919304725c4c1f2c7d70f2a4bf4850837981de450a03ad22d0b7203f407180f52446428480580752f2253ac8eb92290ae619a41d483792366092c95a921b07920f945ce4075a016464c03a828123ae029c95680c7245e012c26b921a8b7316948f9922d201617c4bc891d70b4e488c33685b92452091c4be80468b7347cc80585b90c93090c90645b9a45a47cc80585f12f22475cacd85a7244619b44be90a10c92262c8d980570b720a6c1cd87f50fe21e243f3807300065df2324d22d23e6488c336869516bd17c680591f3245a464c0178239050e21843eb878b0b4e17c41cd858a8c8f19bc0fd4645aa12000c7ef46418c0a1a5a2bbd00b24365e7c2bb463d8cfa559a2bbc0310aee228cb3797468c77464c2bc900b00aa47cc11c802f24365e7c4518f510f1a3ca443397470c6f4cd4917462ba32647cc2c3868707c618b4ab3921b0c1648bc2c291d71e525dfca8b4629848a483230ac669244517fe2aa821a8b734b04061921b00625c2c229455b823616e42ad45f1a446030c2c5c8a3008d153632e974480eb464c80585f124361534805802f10c21f5c3ec878b10ce17fc2c58595245248c403a920c8bff402cab1839b00e601542fcc0e3214117c68c9900b074a0f942a68902800b00ac3ca80048bbb)) (q (ReplayFast.packedGroup 6 0x18c03291f30cd648a404ec24f0a9d0196031802b0cb648b47c18f81006a092c2a7826d2451018e015865b23ae0014009922d006a464c140806323e619b4335866119b2488c914922f00ca08841ab83e321424bd4199974a80cb08dc631406380ca0a8c2d2405da326018c01a4045800a004c66c402ba3ae0014009922d006a011412e822100ba092c12691f32b36402c1af83e32142038483b809d00560a843f9879101820fa4077922280bb09741108045245a475c0028013006a464c140857f054647cc14c922f056209a402e8357065653ca158c0050026475c110922d050215fc15891f285330a643fa87f125661f9c32243b9800a004c158c2550b4e402a135c7f52566545a12ec2b123ae47ccacd80050026097491483b9053209ac3f843b98c5247ca12ec03500ca09747c18f810a9d0976158959b00ca475c01a91f3245a0014009825d256a486c91686910ffe22d483b42b1806a011403282a905620ee4639454f8b1a13c61048ede8773483448c92290492402c8db85ab0b2e60bc69a42b1a45a475c154828320ee53ac02484f107724834c178dac80cb475c8c9922d050200d46318063a41a08f411f8062808b00140098035008a1694125806484bb5c94850976d13d10116022800500260196acd8cd880c748a4bb5900a808b169401a825d0b5e5d3c10d821900ca018c906900b000a004c7c18f810a9e328402282b08a9f402c00280130d061a14914922304920ea4a328c9884bb16948eb8005002609746b642b1849248a212ed22d000a004c12e90770506336212ed4eb01fa1a3a121c24323da47841248ff484575c942c4810b08825cb2113c32b113108262d4976900ca162a0efc5af0b124cc202cc5af2309011e2aa85571e36086a022c58d244100d601a8221000a48b48d98013008a011c8f981df045641dc1448059245219ac2d890a12216089a02cd22d23e641dc14480050026088402c90a10412096c80583570b9e48bc2d1832f2662196c2f586810542488c96087f52436206c1d28478841348b48f990770512001400991932e2654c43e9922f0fe6198414c405985120014009822100b20a5c10487f4845746cc916822b044246cc8f992290cd6097485080df04cd0976002801303f508ae8f9922d0456198431b422ba3e617e411590a083bf011c8f98005002648b401a822123ae566c30081df20ee0274b8641df808e011401a822106be0f8c07090a0808f01141518034808b0014009922d008e47cc02281de844f00140098227201501160229229245a011c8f9866b000a004c8d980350442097406f81fb21410976022804704ce00d2023d22d000a004c01a804720ee0ac412b825c856346cc0229229245a0ac401a426d8cd209b2158d00b0442153c136425d84ba464a023c045245a00d407a92290ae646cc11080e32142011c15886690be10ac62cf82b10b92475c441933525b65d0c9174047a0160ea42f84045800a004c916804523e6077c916804523e6011c33692230cc248bc01a8221266a174c1f1d1f3000a004c91691d72b361804b934047806a011c2f48038808f0014009804523e648b402381dfa0ee0a2466c4047808a47cc0028013245a00d411080470cb61984336922f2446168c1f1921b03be096c80592a10736174c018857d11461e1c3c588190fee0ddc30f829683bf0f8c90d91f3000a004c91680350442464c143889303bd011e8f991b3245a011c2fcc005002608842fc919304b6402c4be91d7053e1fd43ba811b0c6d17e60028013050e15fc14c87f525665c640ef900b2dda486a022c005002648b401a82592326011414dd07704bb0a2c66c4045a36600d414d80e304b2464c12e900b245a0884850804523ae4cd4917865f0be303f491140458502011214dc5f9006a46cc916822100721a343419223053648ba2d6d2e9023509be13792ee845f1e643c2404584de1f444304039822a2d7a01ac039236600d491485ad045e47cc916866b25a60114850422f807246cc01a92290b5a47cc916822f0086566c14482032bde41da117d1f3045e48b48c9828718c516b68f9822f0b5a318c8f9922d2b360a242eec13b20ed16b6805922d0ae647cc33585ac806b00e401a91b28ba7039485045cf8cc209122d8d2d503c116b6002801323260a1c2d3c02f25fd00d68f9922d006a318c2a8c289050e41dc3ff9192806b00d48f943d380865f4a113d2d5111500e6113922d20ee00e42d383d30b9e464c63185510b5a187463a45ada0ee001463180bb196d169e01c80050026089c83b91b3245a0f4c2e985a7194216c480585ad0206185491445a7a0ee48b40028c63050602ec8eb85a722860d44a6b8c8c8b6300140098ca30b6216d43c3881908f24ad490d45d38072089c83b922d2326173e1458c628b6b015cb7c45b1800a004c1cd93f710f100e68d984d70072402a2d6c58d236d0f4e0028013044e41dc15483d28b5746dcbc585970e2d160eafc8655266254c42c145a7840207fc2ab96328aa31d4436587e8844f15441139335245a48bc07180fd2142488cafc83fb0cbe10546ca422781c603f407a922d2366475c85092232016089c8c994eb256a48a42b982350cd25e7c15842278502089a2a8c551266a0014917801301c603f415490a1244657e41fd84151acd15462a894eb000a48a400980f50552) (q (ReplayFast.packedGroup 6 0x402c0028013001219f433d922324520ea4906835f2e2e038483b883d05421fd4443881b0f12151cc598001305e486c0bb855a82370884029865b23e60114805800500260024850811b2452083c91786970aee0a7c3fa92b30f120da48c9802f0812228c83b837b8736088a1b4c4472581083e85091f3023648a4110865b000a004c004867d24460ea410791d709de41dcb9b828f8f161fdc14f420fa14247cc00480550442196c002801301420a7c3f88799019e0fe4be2929c82370884004867b023648ba0d8c7fb0011014e8f9900b00a648a402280050012083c0d8922f051e488c1d486650b3a091c009829f1b4a1fd43f8888710ca5d1c2a4863f083e3622147c379041d0976b8b91d6836306c41ab420fa3e6402c0299229048e001400990a1041e48bc2ce86650aee0a7c3fa87f1110e219412e922307520fec795974684bb47cc12380090b221fec8f980050026475c050973d1e0a20f2107d00b2142014c02285af001218148f980552452091c329865107f20d34031d1f3000a004c00491d70142033c3cc87f1052e5b947944053a3e6402c32480450b52402c0298063041e4b74122c045049e0e82107d1f3245e488c33380090b0e16a485083fb023632f493b85f280c7018c1f190a080c7014c91780090b0e16a48f980050026046c2f980310f161fdc14b854f1dde18b43058062823747cc00280130012093c8c9806309de41dcb5e9763052d018e8f980050026475c794973a80a700241ab832f1c61011602282a9008a196c8d9900b000a004c8f9822d00a616b49174053a366402c02291f300a648a42cf822d0cb6015c0028013001207ec8508063041d014e11680050026002433d8687245e09bc9114045a366011408d80532452402c12280f1244608d46398c71085a31ba122d00b046a015c85081e124460ea42a8837b0f09078600480fd20ee0a3c805823500ae222c03f87e307361e7c05ec0cf07f2112a029c11b008a402c8d98009048a5c5c8eb8053245e180c0719077051e02f2029c0090b0e402cb6981e11c62135c205825d06d2014c4aa8868848b00242c3811b2366402c8508245245e5aa491184d707f6015c004973f0fc61e7c06780a1093f1fec8eb42458012161c2cc811a83c3168c517411b808a46cc8058005002600248f9822d03c2127c91785a1023609bc3f2922310ce15fc9148665048a15d42b885912f3e5d1a2bfd1f3045a015c00280130012161c107857581ca153e2a78008893f46cc02281e1201647cc004849f2452167c031822d00ae0014009820fa5e2083a031d5311e52018c41e455180125be40399077005e3bbc8c941e1a01647cc11680050026002485081e12452161c24f922f023609bc3f192230f1600c429385f28a9f286c11396bc83c347cc805822d000a004c00481e10fc64b6c3c587f1052e15d429bd00b20ee5af4b9b92b52f3d127e00485872acd10ee9e88008808b0a8c110900b23660014009800923e6082c022922307d309bc91795670011011602283e381de0d7a022c2a3214208848d9900b000a004c00491f304160114911826f245e191c9148e31285a5c12137c6670b59011685091b323e6402c004820b04420f8c022826f245e046c3f1878b0062149cc0e403187360eec4518031243509be30285a3087617ba022d1b323e606441f182210012176412f979b06be011407d826e808b182c02243e3a36647cc110800904c6018cb75826e808b0114976426f800a004c8eb883d04dd0ee612592dd0552149a1d0ca91300506c630285af0ca20ccc0d842378a6e08da17cc605263d0ac62aa855f0c610a6e2d786050ca25dd4a66862e8533426c13f9096808b01149ac89a2849b1154398824d0ecd0a067398013178109b67438e8f1d3e1074756425d8c0a168c38f8653081e28d2126c529109508de90e9005074e4852115ce7d093d030630580c0844f182c76c41df8b0e182c0f585e90ba24fd4b5b856f278611da08acf251ea60a1477140c18e5e0692031c2671ddd017680e906b08b641d2022c6bb074100d62c78a82805762c48164009806a001491680130056011496591f300ba4cd483b828919b2089c004405da45a011401a805d049e48a401592cb23e619ac002869100c60d7c1ab83271b4a0cb40ea80c11801018e022803500ba093c914922d00564b2c34891f30cd60454002405d806a00ac02292cb00ba018c548977480c701140158035245a018c91740c1a9462a92031d2cb23e6001400992b5243617742be866105120be43b8829c80bb4b2c02e85af03be152c99a822a80bb4b2c8f98005002648b491786611ada48b496591f3000a004c348855119b10116015803500ba018c02280c10b5e08dcbe29330846f089cb0740c180ba00d48c9922d0afe47cc1438063245e1984060869119c9030611083b923e501168c9922d00ba47cc143804480c7464c916805d23e60a1c6319193046e47ca02ed193005600d402e80630b5e0304152834d26610306916802b00c64cd483b828b0089018e151803504a648a4916802b000a004c153829b245e197400280132bf2038c07e90a1244610541fd8e6280bb00d40158059245a48bc031805d018248a432e82a918e5030601a802b1f063e0476f82a9008e0822032c28b20ed018e002801300ba31aa015d22d1f063e0401a802b0cb6) (ReplayFast.packedGroup 6 0x1ab425481af268e231c42b910908b9034606880eb03c64c1c28a843f088a11240718b8f07762e545c897931719038e9f880e283c7034407581e30d72110cc4e8445069a2c820f1c0d10e7603ac0718a4b1736082c1fa40d181d60344190830881a303ac19080d1173103ae2eb831d03c6604cb3380eb0141078e1bd81d131362e2c5a981f103c5120e85e98bb22c1119e369899a8897004c6dc443b9c522eea071c0e3021110ce5e280131cf110965da80131ccd102e73a80131785102661d801316450ff626f874487d314b40e943698326055c1b443e38a5a0c740e943bb8a262e521dcd5051c3d06be28581ae87570b44bc5871a81c71c8c00983ab01c629021d5c3292f9a00c20f8c01303e103460688a568743004c5c595cb170507be03188c710ae07bcc3e42738d5a09ca1bdc32116c50de60d9826a86d312ac80d81310f5d0d3617a82f911022c6a166c2cd185d07be09481ee85431c8cc2282a0860327fc009892885f330cc0098b1c85eb30b40098b1885df143cab288e510a6136c4628742826f2b7c56e8ad315aa04dc17740239cf639b47278e6700463972177cadf15ba2b4c5688ad72a462b52166cc2d1872220461942a1a01e142c6c2429f898a56ca14ec19307fa06d419396088537298c03b8ada852f0eac1c58ad4851f155cb46417f82fe35ca035c06b15b909ceb99944684df5cbc134825f077616a4953426b80262cfc522825d162a0a4c30e832902ae403c26987cc848f004c5a7421f843e091c084822d045e0976464881300262c547968b3e848f004c5b2821f048b08b411cc7a900261eb45ac422f8c361092116c01316ad087e0098b5e839b119c64d40a1839a0282107c1930e46202470a420d81062da2105cd71023604c45a941fb80ee0b146168c33185e06c639181b083e3273c5ad41e380264e7452441e180262c520d8c2ef00c506be2878d84823712a4356850b08c104260098b6481c7004c391807f2f99034617a8013178e2c8c0ab982a818704c40d740bd80262d82050c4c52ae102560098b6280ff0ca458a40759c520fd2031c50b302101160098b508063004c522402d85e2055c194980e8013004c593400580262d52001c003005a00041554003800616e40164003805a000480580050026428400191b304a648a4004922f0062488c33183a907f6392c93b8e6280635aa40164009805a000c8d982532452092c8c9900b005e428402a8221001218142d782f90ca60fe41a691d7014200c491183a900e63b2c3c24031805a001407e9077000200c2001d00b21420154110802d008a48a4031922f2e865aa43f192230f161e7c1d483fb000601ca031d0a1005a0004805800500260024031922300ea475c99a8cd90b0641dc08480bb059a07740b9889d243616443fd40758752167c02a8009041a01fc3f1907701861e2c8c9802f00e5018e85081e10059011680590a100aa0884016800104b2464c01780452446018c91783fb2e861f8c3c5879f00de03440b9914303660772031c02d0ad60022022c02d04b2464c00485870002001407e9077093e00c6009827f19b100b601691f30002402c0028013006248a41238c6a806300b4004858700623e047c184f08063402c8f991b3045a0004002801318d600b60228031244647cc914866f00020014009900b1ce200b40318e63083e3962031d22323e648a4337800500260ea472580db012a30dc5059142808b00b41108009008a093cb8b919323e6402c00280131e52224c01781f0808b00242c38031244608848f9900b000a004c1f491b280630de4016c031245247cc8508221000a004c004802d245e19942bb829f0b221fc43f381b123ae180c0508272805b011480590a1005a014e1a693fc805b16bc004860500aa08840168062808b00c491491f3214208840028013001246cc10581fb0cca559c9174031a1420884805843b0062093c0048805008900c68f990a1245e00242c3900b00aa001400991b32e8609bc3f192230f161e7c01887fb23ae028405e4045a32647cc002801323ae3ca4b9382970a9209aa000c00105520004022800900a6033c8eb8075262e0ee48c9821f01c641dc13f8c6280eb00240228053019e475c03a900b023615ec914411b80a601147c18f810012161c27840cf808e1fea03ad00b008a000402990a1019e48bc18080752452015408d92230752123c26a85508237014c0008c63000a03f483b80e5817631ba03ac0550012161ca08839b00ea475c05080e524460fec2a8822f01310396050839b01fa41dcb9b87870c06078a067c053008a0a6c004405385460006022900b000a004c00491f300a6196c00080e50472091c8c992291dde16a433d868720ee48bc91180cf21425c5c8eb883d0c065db4b8340cf8cf61a1c78e8eef0b26196c009805501360fec06787a10f3221343f8829d107a02ec0ef8433073617d2072c00100a6011407290a106be5c94be080ef0d2d039600080530cb647cc805800500260024072922f053e1fd43f892b30f121e6408d92290aee4ad48c9802f0906228c1bd85368237015400485870d0e488c1fd8551019e0e6c1d2809b2436558c83b40e580aa196c0028013001219f433d922324520ea4147855080030004917811b0442014c32d91f30012091434b825d1d8e039483b400182360884029865b23e6))))) (q (q (q (ReplayFast.packedGroup 6 0x65c381806b02fa5a8c983841b0a2a0b3c25c81830026075c9fc843f020a03ec080819d0112046c2058add1c9e109465284b702ae0bdc271408995a60734722406b80d662740c1406b895211640cb818303261c0c0198013004601ac28b93f9204a136404480bb015a187c0618ad108560dc42de83f1034e20dc21f8827052d030e0d981310d6e0c9ca2881328113004c56981c50d6d01ae0cb8183032600cc0098023018602243568fd315b201ac39f88c70f821e9c66c40898366004c56e81310d6e03441938e2127f21bf404441838e0600cc0cb8013037e05f428a82cf03064fc461b85152d464c1c3818a6327f2040408282f5033a16f45e785f705ee51a20c1c183004506fe3818033032e004c011845902e207c406b81d71e7a06fc20441f1832e004c0b88033186e298c190801308121014139417191ce008a056c01315b20d2c05640e3981e07e4559403380664092061c19300263974a218ad28067008c071937101c600cc011819703e205c40618d49088602ec39a913130fe59c401e81fb157e2ad41a1847d156107ee0c994431b8d030e0718023006605c49f480c3183105c618f80e28187065c0f8802301c600cc061844327d2297a061c17108fa030a0f8c1f11b16038c18f81970066038c0fd8443153907ee0b881f98326510c6f641f1804607e4071c197004600cca48844a8187030c0c9802d288635fa019c31d0065030e9f4851130fe04c4a68844903b613a42a2848b0eca18d406186210d5a511c42c88530f8623141fe95948187312cb578c40806700cc0618443032e004c47c81f115b5030e0198197002605cc35a80c3087628140f840c3804600cc0cb801311ce030c7e986a72bea35ba061c1970026252c0f88c388067030c0cb84430065030e0b9870301c6065c009802306421ad403a80bb018652440098e2083f34fa45fc40e3863a038a0f8c02303df61fc00d84c31051038e071819683c736143568dea838b3c7c70a41bf859a30da0ddccf1242106be1a9915c81d70dc428480ea834f16f421592372485065eabe8022826f44248a6408389721b5c233402d832607e2011c137032e069c0d78b570376008c04196a3007a0dc49c7802d0c5e0e748a541bb8046065c18e8b6a835f076c01141a781061f3c011419788fa008a0b6c193068904de29681d3063a008a016d5bf27961c5a011c02d0106008cc2d83e8804700b4011808a81af111435c4023805a14b401181d281a3004c20481af1c9d008e016801301060344011881703ae40acb328e15002638840098e13038a356a011c0d1005a004c5618083005a0344009802301ae3864368819681af004c9fc85151c31008e041802d01a2008c09b801301ae336405d816c826f004c35a849b1586004c70c813101ae04ce0098c1f035e384a06bc0131c29008e068802d0026020c06b87a92f4a0744a8f96a30836008c09b8ad88047004c09980231cc2392473693771cd5008e09980130262008c6ad861b05de384a099c0131cb2391472e81331ca5065e26185150c4652fa0b6c1310026069c3e188c91c4208bc6ad40d79fb6020a068c08309861bd438e8719058e0b4c0688165116e0bac12a892481a300b40098a99010600b406886f509861c64353834901ae004c2558fd30262118461d40d78106259c0168013064a3362068d22b010500b601680d106422da2068c083005a4e3cbc781050a2e4fe40688b670986145c69586f5032e10dc5b68b71204a2dac5ba8371052647e2068c08330b600b65b28b53005a075c221862f073a4572016c0d7005a03445c48b1706f2356a06bc02d1492020c26180d11a5613fc35a802d1e962d5cab08b63168218841508b17301a22fc17893a51656540c373908a805b091c04184c301a22d5c016839d0c5e259c37a80d7086e087c680923e81af1bd426187190d4e4fe427f8b63268e09745af402d8dea130c38c86a712ce34ac851938709fe291406b8bbd163a2cd40168b4881af035c9a388c710ae344c5978b19005a2d0a06bc4ab174a2c8c59e8d1302ae0bc4036878310b1034604184c30a4a1ea4bd281d11fb6150427284eb01a206ec37a816d037e128406b86b283772e2411c8d5a81a3020c7ed8bb1048a2eb2041c08307c60342041c0d10106043a0d7c193037502860098131155d020e068852d01060c8429680d101060c7405040ad82623ba422f40a1814203440098d8f1cf606bc73780ad15be075c22196651cee220472841af8a5a03440418013260e5a8c28a82cf088a112408081051e62067465340ad802609cc3108cd8814303441f1852d01a2020c05080ad035e075c22196a302f906be0098e29260e5a8c28a82cf089203ec082811b01c50676bf4826e8237336431786211aea47fa071c0131ac902b639183490a5a020c00984590952046c3569811069e04c405688c70b6e215c22e836f01c6075c0f7966503f5038e193801315a60d6c56884c1088a2b0caa183c481431ba406880131cba028473693072d461114224843f03a2075c7278e75026e10940d78408814303440098a111426116407181d70d7259940fd819d0141038e009820b15b9034606880e316ed03ae1c592ba81c703ac18f80eb2ce203ac0688b7b08fa038c5bc4023804639d20d7c1570cad03ae068852d048e0832068cb61063a0342071c34107ea) (ReplayFast.packedGroup 6 0x50c19383b9119e23549c493d30a62063c0318e4d08463992034c723004601d4227925d026a21b423f86ad1e8e396a016c081005a058426581c92ae204f418e899d00d100b60198a7716a600cc53b8cd901d62b5c6c2802d0f6503ae66c80eb24b906ae10c8206833b5afc6ba8e551a510656152835c83173a247618e1c818722fc4df88c6817330d40098b1e812b008c2cd40338066030c0118033063a02e2019c033063a056c5b1403380660c7401c4069833e0e34a1b4033832a1c8c01980950316288435382c71a0601a409a418b806602540ca8723063a259c0c5819d0dea0ad4a5e826a833b06741fa418b812a00cc0ca831d12ce1c8c009818b033a2b5a034cf0d117e11cc1938068812b065404a80130e46141405e83630159025618e8094834f0754a5741958102042418e816b810235ca099c31d1ae502de0c9816a806700cc0998d5b0026141405b8b410c3a0a4c80788c727a606547a58810832b004c490891f307639a452440b78e46004c2828b87016e2d02099c081021200ce18e8d5b16fa020401981330e46065408b8e19033b067466c4195810200cc0998ac303171ecc436938903363362099c1331cee30f466c8b9b032605c472f41339ae600e45a9813313ba277cc1d413399b2066c46393d30f662a62019c31d006504663d9927d033500ce04a8281172a33640198e58812b02042828d730e46336430e80ad1add020604094910089020618e8081012a04cc4c9899d2545020604a947b004635ac6b881330de2025404085290556046463584cb0e360b440d381ab113505ae30e81710e7e4e046c2411982d6020409986f117ea0aac66c85b71dbe046436882d1040e56f459686350329046604085b7012a05ac09986f117ea336408c876b0c6a171c0c58b53032b064c01c861d02e2361492e8871113e19cc1488c6a83170aac66c84cb092e06fc1818195016a2d4c2828193035a1efc44f8039147e359208cc32705fa06fc5be8cd90996046416e83ab03160554ae687c725523d1c435925d1b0906fe2658147092e0b720d5c4932fe1050e252975c823304a40a14081804635ac04a8133010207a40f38a11141a141466c861d011e5e6c132828d0b6e17b4bbc89fa8103064404a81330de23d5c04a81330de202041688cf2810304cc2f68095011e1bc426584f319b25ca42e38cf30d7e0b4cae9808102323434ac5810501f2211a0a1cc1f02862df20d3c4cb0e360b4c168957b2ede226a04ac31d01290676280861d1976497209ac5050d8d025609a8095032f0ce4690418fa37e36120c1c451097a25fa09ac0231ad604d456141718c3a02ec2168962826b05ac0b88b9908121ecc43687bb026a33620b8c16b02662df4258878110d64aa4c4583272cba307a0b5d8570265054e3688956812b524418e80231ad60c7404a8d70826b064c3d38e5c812b2a642588cd9012a04d435386bf0d9e1b440a9878110da4e2439f861d007206acb944153940a1384491413599b20254acb86f1261a12c4282878110da21c43dd9389113e054c01c861d026a1d0c2db84df0e3612f46b4934d16a504d6282861d026a1d0c31a876b064e3be45fa415389621e04438889f10da1eec435883f2b2e1bc498693ab0e6a0cec0d093e102d64f9c31a815302e216dc2f18135172a392c7358a0f269a574c26e860c82e31c6c24692612a6e03b4073826682a74c3425e871b0b6e04d45ca8f471cb104d630e89590ce104ce04a8cd881c707240b09102812b04cc07180948267038c087c31d1ae1038e08780e316c1043e08780e328f62d4208dc0ad0c422e3a087c0e3021e24045a8410f863a043c071802303ba04d458a410f81c60c745a940e380260c746b780e3095e0c74009961301d721b47a38d6481c7004c18e80231ad5035e09481472b52054c01e40d18976063a061c02316b902de30e80ad99765952044c00722b900ceb2a802d9e8e21b2011c02d00464dc4016831f006602240618e071c1a008c0cb8033005a022405b861b08fa02b435c841b2056030cb38803d2f9618d46f180eb1be502b6061802d0046065c0448735226259c401e93e90066035c0688b0d015a317206bcc57015a2c1a068c023005a02240cb8033016e186c044802d2ce2008c0a780c30066076c317936f065e122c1ae8545020642dc55e40c3804600b40448735226259c436f8dc7005a59c401e81db2cc502de6c596710dbe00f423e93e901c627642fb98791bda078c92740ad83f63522044c31d005b065c016807c8107004c5318c3705f230c47b282f480d7004c6a7402d805a020c7b38022805b01ac0198197004600b40eb93f12056035c35c96a309d2106c0448f732b0e57d427a92e305a6562a044c349002639cc72d8433016e3994726817d07a20e2c1b884a7223223944128635025217043b28947194500b60cb8023005a020c99e815c8107065c035810e805b065c041806b0026008c0168f69153100b60c980131cb62b6c35b802d06d2406c1938e4d00ce1ef426093f9088a214c274845f0ece0dbcbde408380d600cc0cb80230106022499e817105f102260098c390bae05f2041c06b0066065c009802308b235bc26186f11bf6020c21b8171186e0af4202923e81075e940cb80130046524460f406b8066065c011870300d605f428a80890e524fe404140898066)) (q (ReplayFast.packedGroup 6 0x1840318d61285a357c01e86ad016e335a04ac0631ab901d61978e4080430ad404f832b03e20efc010898880c3018401e80170a0e2fac04a8075032e316a04ac2b5094a14cc43685cd013e0efc846895280eb005c0cb8bdb18be29d40989114808b00c401e8063012a01d402240d7b12a43c40948327025e0bcc0dc4075a4ba21b42e681d510de209c03a80d72eb101d66ad8d5d1aa20c346a9404580c600f46ad8d5d132a266454b80450dd201d204ac06300c101b600b8c2880c7001c01e84a50a0e0ad419594d703e2497443685cd013e4b2c1ab40318062001c9b8803d055202cc68896cd064e0cac25285070a6621ac95493a500c6064ca518acf03e62b32031c0171856005c60284a50a0e14cc43787b1002e2974a0e8131042a018c373848102f62f34a62806d184100c6018803d094a141c92e8187031e05bc04a8d5e831f141c252925d02de001c6af8a970e5e1b2c68c975104ea528c54783271709061e01e803124ba1294283816f1ab600f4252925d10da4e24283816f030e141c01e84a524ba05bc9b88d60830f066c66b416f90da173443592a926e2001c15a832b2bee535c37a8311053a027c9d080c91e6605bc4e883bf0436157c76c415d856a0cacafb94d70dea078c09c81f90e3a133410440318062018600b8bf280634dc401e84a5002e141c15a832b00620c8c299886d0b9a4e2404f806102ba29ca030c32b056a04e40f186f529ae57dc04e806082bb29bc53a819b14b505660a6817482834e2428386ad268d0476b9083d3030903ae00b8bf0811703fc0014045a4ba21bc3d8886d0b9a1eec43592a90326129409884e102ae546c0d4845f222a0112019c15700650116354817b02b2026cb9b80370f0a1edc3b782af023901063bb8d80804b005c601401d899607540b196292aea010437a93b3003a003c0128123055a03ac10d401b8eee2fda00bc045303e022c02281a30332004c4ce801b0eb601140c78045028205740d180452c1606640228013307a519c06483271ade005c2018dca82bb01140d181cb003601140a08199002660f40c38091019205746b384cf1ada111ca7141cb8282072c0948199002605745cf8d628397006c0cc80450026061e2658161039243b4c1e946706260dac0c382fd0616003c07480df0fc105060a08013033207d20a0c38d008a05040c7c161039256ba0a0c199028201140b08013071a063c0d081c9033e1d646ed8bbf286e2bac013418f831e582c022418f8332004c6b88013033201140e588d521764f4c724818f2d4d072ea339483064e0ee20aec19902b905060a0819900f9022e0cc808a82830114265838d28d9005e0098dce8017002c00b814083873eec8348249210506660e5804483072dfc11740d383060bb2035c10107890116022807d008a06640358335039e210c50f967f0c6a03246de80d31b7d066615f806b833229dc0358199808a01f2035c1cf008a141c0d0832d143e070c064806b1a8e1ecc43580c91a9a0acc6a0406b954a2aac54f8639084e0662022c04500d60cdc12241f583ea353a122c1a1000e54f211cc2b91d1508ae84190690e0e422210fd82f2419086695a88d6842b018cacb417f8cb605fa107c01316cd0836115826c83a7001c0e9411f8046047a105c5730a9907f6003836c83f7001cb8f41f9800e2a320fbc03d05f107c600393be83d3001cb0f41e3800e3cea0e6c00705b5071600382de837f001c16c4175800e0b5a0b5c007197d052e00392de8287001c7c1414187fe052a09ec0072f0d027e003809e826708d410a411b800e3b42087c4d307e503be6918ede81d71bcc1ed40e3800e0502069c50303f9030ead18270815b130c2b34095816632ca043cf031e01020602b81f680eb1ecc43787b1104e20d443685cd10d612c428e842f0b7a50540ba803280c71a9c36884e10079011687d80078642001a019c44d0262117c42d839f02f5001e0198007021d00ce0098b63000f0c7404a80810066001c08440338102001c099402d964a004c61e4007863a001c66c8013167d001e0038723005a00cc00983292a4e030cc228b6127261a9c5108013170100ce18e87230a0a00cc022811b172d01160198007005a0c7439181931012083c18e82b502ca35bc9b086a70d5a36140a3909306c232a2019c007005a0c740198b7d0e465bbc1fa84a51d8204d2019c7230a0a064c99683271a9e00c60b293a0805b00b40f08032800f00b40188013167e008c1a081dd0a0a078419488110186403c1438289000e0bfc817979121c100ce18e802d17e900c60168505004600c418e8cd903ba0a6c258878110da4e248078621185e021c72d40318e4600b42828023063a33640ee806314965a0c2588b7d10da04d437a93890d4e403c003947f0ad100b6040802d02120c740b5802d805a020401894670346520c193801b0066038c00983a1170d00ce009891f307500c601680330102141401884b10f0221b49c4900f0c3201140d0939d28be0cdc15a80db01a603bc076968f06361ce43d58074805b0c7466c87230a0a00b405686211ac901d69ce945f01de01a60768694805b0c746b7802d0e46141418e8cd900ea4b141b7806907de2d4a03ac31d16a6018e18e8cd900c61ecc4368f4700d30c746b24063863a2a62016c02d0e46141418e8cd900d2582ca4194670346) (q (ReplayFast.packedGroup 6 0x43c0798f3080833354020873b0232006c0d1808d09461e0443693891e8e58446f7819b1bd1023619582a306ae0cac04680d1a9be04d427484eb01a211b442f892724ae048cc3a40d1afae0b2cc51963306350236b08832b287618bc28f82a3021e03cc07d80e104d2097c2d493e51df606642f2928d011a11b4484969901a20edcaf684e7018e029c20986550c2d023622897d70d3e035ca2e82e9078e023424c84632609066612f82690b525fa40cc41a380820cac0ec4135a9be3b22020ccd500820cac282852d026a0d5c0d1848b091a128c95c85690f0221b43dd9389035207fc2b082008353062c05a80f3035a3cc426f8193193a2f5a09ac0ff0269068e0e0873b00820cac317810f01e603ec7988c7f299632120b8c30300b20b92020c119003605c425d804082e3070439d80410c5e022402f80a72c324f9406397d701a104d61a98002823312fcb1481a7003607543bb804080cb48b40329192821f06741ab405fa1d64574145903a808317dc06991588037017c37a801b26721a9c4b39611270e010408781350e462dea087c4b1095a2932036c1d51ded017e37a801b26721a9c4b39611008235349c387231a06231c9e987b305f604d2020c32b0dea12f484a8fbf02ca0bb40ea8fc080373d3403a8f370346006c0208cd5035201d479b81a30082006c08c404180363cdc0d181711e6e043c036401b80ea3cdc0d1801b0082339419586f500be1a9c7548129036a56a202fc1b9038a21b402f89a083731c8c09a84ad0eee35ea020ccd50656141430e81b9310a403c3538ea9025256a43dd886d0a5e010200dcc0117ba3cdc282861d003614bc4369389201e301a0dac19302ca14143dc87bb0f864aa49d2886d1192584cab781c5201e11d423984ad0c4206d4aa98e8107f64bec74d41c5ac2612b43bb8e928373231c3e095a900bf04a402f417194de2fa43d9886d1e8e3112036cbef00da2f8a087c61d1e6e06e46248171017610b408741b98336231c9e987b300da299a0d4c07503521ecc4368f471bd106a60c98f3716161c8c4048aec8233064c0b88f371bde046455941a396be068c59f861d16ca141480788c727a614bc3bb8b5483472d7c59f861d16ca141480788c727a65a0c5224199a54e11b20cbc2072ede3cc20c7cb31085a2ce20c3c5cd0f7606a41f0845e82d3115c0b482b71e7d060e7988c6682f746b47f7823d22dd05be1128fe482d7466c907823d2029054e0118358829b0bdc5bb411d8996047438b8719040a31e20a0c02306bd04e60119142825f053c241412b882610541ca9330822f100445040eb9992007459d40d785961a841f640d398fa321c70385c11bc5022e37a80d2806700740308147312a00cc030801d028e05ac25f80b70db2022c19789930ed1022e00e8061022e00cc00e81470326141c15481d52eb2440c1ae8155064e5d54ae692a910d659543c084ad1d2900ce030801d011600cc39a832f022e051c25f800701b20754c4a97591a120d74ad2931d2c9602dc07a876b0db21714101823318c620b43a4913e81170074030814712562c0c193808a816f071405b81cc8117064c28397551ac10186045819300c20c9c5f38a96816f0b2474e409d85ee2eda04ac32b11b1022e19580618a5a001c030407586560ad417281e308a21b440a9809d037d017e0ea944e8067051c25f88b702ca114429495930dfa0ccc504805f04724ccc10d854b10ea071436c803280db10b40c14063802e2fe2019c52902d60ccc37e8a23141222dc02f85b322e20e62018c0071a210096195835c803b009469c806301660aa401e803124ba21b43dd8193004a141ca48832b003a00cc0ea816506b256a40d68129016a6254ad2811b0ad2158c674814119f900ce019890f250a3842019d25d10de1ec443685cd10d6129428e86e900da59eca23845f05ee00cc1b79685191101b60a08abe803b009400e8d4880c7009469c8075063e018c01e803124ba21b43dd802500da56a419581d506aa0a8c3bb8165007a04a40c287df03125694bee82ed05825dc42aa83850dc214ea03ac063007a49744378827004a01b43bb8075007a33e4018407583aa1b7c2528129312a06140e380670116205422d80751c1a3794183812a811717dc89990e922ae31f411f8c8680eb129440a845b0d5a378c643842f076501b601e803124ba21b41ef802530ba00f2031c01d004a34e200ec52d0656007418f806186b20d5c07f8000803b00f40188025003a4974436985d07bd011618f852d255e022c6dd403181d6009602280310552001cbe2803d004a4974437883510d64aa40c980b30552001c252806300c207545f5809506aa0c9cae68155090250fc0368c971c8638b435685c30e1101b695493a503e6357a030c063016600f4283806124ba21b42e68d5f288e2a5a031c03d004a497443593a52552064c05982a9000e018c0ea8beb06aa0c9c03a81f31c7d018e05985071aba01861958060804b0aa400397c501660aa40038017004a018c0ea8beb06aa0c9c61580172a4e3012031c025007a005c0318327065601b435684e12a4e29d2031c025007a005c283806100da1ab42708a5c80c300f425282b52bee535c0f181390a6621b42e68021013e56ec17396d5009a086c0a6816926650116022803100c601846ad409583aa064c06b4061812a) (ReplayFast.packedGroup 6 0x26c2037c0950b321fec20a820d2d9501b6110806f01de05ac036823f04824002036d48f230d011600c8028806308847ec8bc10b822e8a010c1d506be088408d8025032d0066036803100320aa40a5888480330114154822103aa02540108018808b0aa411081d5012a0534022814d013a0aa4110815d09de029c99a811d04ed05761548159ad7a02520a6c2a903aa0bfc1ae411d9da65a3a04ec2a903aa088404e811d09963efc0d5414b84420cac0cb414984ee027a0a2d2ad013d04b661780131635048e035856d01290486265871a823300740e941179e723b9c1428f58815f0d4c0578094821f420c8cd827f23b1034e2b1809480df05ec46f823102dd014e1938059012900de06680948053043c0038095063e351c67880d3225606bc01b8fbd314608840148043022e4214908827b23b601bc925826700a6494208bc007063e33c46944037a256034c0038d47021e001c04a831f19e206bca6f91ff247e42149298291006e09ec8ed921100de492c38b87071bd602ec5bb406f800e08146ec88ab202e46ec869830300ae05dc903806f075e1e12087c19101a6052c0038e1b2be6155c2ac858d063e351c678912b131e484492989a3144e492a069d12b01a644ac0038d47021e045c003831f19e202540038023233a47fc13c91db1c46029c86980c71dba1f7c80b81771572006c5564117800e0c7c6a38cf1225606ba087d12b000e351c003831f0375041e12984f081c7008c9e340afa22243ac13f903a810f004c48d407d83d6079cb23809480d72bf404a40418aaa0d92015c07d169d0066b5b81ff009202c2005c0e3012a0c7c0438041054607540e3800b0056263c00c402b81ea00aa00cc1910e5e006c18f8185169e0074360814520860482005c01900f6002c0c24041810e006c05981d503d60054035809100f602140c8872f2bf207ac97b8b4f003a2dcc77a85f7008101ae3978087063e07540578b4f00d60072057d5f9030202bc39781851c8e12fcb878ef481c70754791401583aa0a8cc4a808f0016038c00a8d0c810f351428b96c526d613140eb8f3d287a14fc3e2841b087e021c0098b7b16ee2dac5b78b6d2a962dd200ad7c72329002e0c880150015038e13391b504bd035e50d809481a70254069835300bd034e0ce809481a3061c3e340b184fa025204fd2a5012902760039434812b119459f801319b2006c66b408d884e10b46c1408b941a004c49840879b9637546ed8dcf025a375a004c00918d501d61a3901080d714643aa4059a1d6451c13c9110808b37140ff96b726e60124035401b803602cc022404181a63c4200dc0410232006c6a54041803601041548b63003a33a46a5815d00b101ae13e8107130a02c40438289227d010603a801b00d60cac1ab8007011a5b0cb5b937330d61c5c644804103821c3425184ff0a66022c437408d86560d5c003835d00ea006c6748c89011a3cc408080f3031605c430584710d2d022e7068abf12f2379203ac01b00d633a4195807506ae001c644804101163714b5b9373029607040e1848b091a15a44e38095029a295a04ac0bb1bd9022e195808a80eb01ac03a8ecf00ea0cac00d8ce91912022e317808c80eb1bd419582b52bee07c4a6b81e300ea011c43f816904060562035c06b05460092035c01b004a0aa40ea8beb038e1ddc03585f7226a4564875823f18e901ae0ea816506561df478b808a808300745bc4021ad6e01aa00dc32b003600f4252850524ba21b42e68041056a07c4a6b8021257a027a020c01b003a2d3a00dc041012a001c19581f1284e006c78980e2803703446318095000e01041548331034e006c19582b52896035c0ba8129021e2d34589809d1485043e39d803317b9035e06782192fb903460208095000e0cacb0780070656512c15a81e303e21cecafb8451019e06fc0ba86d902920aa406887390c2618c41e740d1a60a069430583b0812b33547a68b4f00820254152832b2c22006c39d811701ae583c08780d109464ae43c0824f10da1a643488f47083618d46f783ad1bd5043ea6f85050c325fd40fe812308da21b4251853281af045c06b832b012a50ec02082a52c22006c39d8183021e13ec07080fb12c20aec34a872b0bc24cd494693e504a20654251878110da3d1c69f419588da11a436e84eb05820c6a0c1c5050c32048c43687b311422c3c538870f15dd048e9c48f47201e37ba08bc8450129035e1958095032a010204ac32b0082006c154809501ae0d5c1ae8b29148e053408b81c12d6e052cbee8303138d045e8f38f31230e03cc142906881af01b4020402583aa009204ac04105520cacb088505012a07046e281ff26e6128cbee80490f0221b49c48f471bde403c63f82430606070c14482832389025602082a906560d5c06b804105520cacb08801b012a043c04680fb19161a546438635022d025639d8095031603cc0c140d786565f5402040958606182c17280470c6101ae0a5849080833d34020811901ae010400d8c63000e114419595f729ae078c04a82b52896033ca2e81bf03f60d5c36c820901fe01ac632816a81af010406b8119865607e206bc01b00b20102035c06b0795033e95a88da80b3001c19595f729ae07c404a82b500b22614a2e831508320d5c07c80ff020a033c9658847037e07eca5c8e86808301045a7408d86ba)))) (q (q (ReplayFast.packedGroup 6 0x54b5b963b054a010c00781111de6110406e400f82c202cc003963b001e164c0b386310c0e0cb40d0939d2d01058604a8029002a286c04a80290c5e0054b6482a30099005600a80f301ea014e012835e802b014c777802505460054000405389de02540af802501f2014a0afc0251e51014e029835882bb0a6480c41538c5e18247a1858f0c5905460b397d0829b182c2c986308297091c5b4402b80563ca20a4c181001a58ea068c19301a25972015d59b2d0e286a00dc01b1a8a091c00c8d3a803700ac00d8d38828f517c073939c80ff01fc5a940cf819e04d203dc1eb00f50176011805c828314540fb406d8ab201b2090c6f70499018e268809c80b301642618fdb1a56018c08484eb09d21d6c1a0813d0055018e3ad8fdb00fe112498384c300260d0424d8521221248cc91d891d086d0166009802300b2112498381e103a2151424697a5033e048488480628243612cabb95a706fe155c0a4406383a2453202cc0bd26960ca40d98013080e04840098449260e110c52988dd149e1d6c1a080230282145ca29912503d25b74526848906e248ec20e8a510212018caa2875300b204f427c96fe8283004c52995cb14ad04fe2748efe82730ec404a412589ce22f208ec4890a890426084843d2bf23c84244811d01da151208ec43d08f6042608e801316c61ea404a843d2bf21054084987f00fe18d43918761119e4e24c22822c821361fc084407f802601fc5b24123887a044a090c1d7148d047621e91250226122476d411ba22e08448164113882e1054244961a81df044c82740e5a0764574144912080f7168c03d40d9ae2e042a012c023004a001c6a24025800e039469d8007169e00949b88095063e001c06c800b157a2afcb2a886d1e8e2aca06cc0ef01b2064c04a87b310da1eec3d380071a7d009607780d90036025418f800700162d9c6e38dc903261c8c404802482330e24a7c40ef802e001c5a740e58682001c01540d9800e2fc2066c2b1253502dea508630814f055ca4b409d8072027400d8d5a813b00646d2405d8a2e1d5a026c04d0b2e5e2418f8001063e0f02026c09d256a3c642c98203009a11bc0068eef063e025401e818100b9027695a8f190b26080c026846f063e1cbc01e809d0a760d44b6d409d9e32164c113405d9e0e5b8c02e827b217e116c8e64085a27e437c143911680f71844010406f8322077a036c19104c1018e0c88efc80c306449fa405983221b52022c1910e8d00de0c892f680670644396403183224f0a013c191251d00860c8856e803b006400e80210032361a010c00b004a009c0108b1a804f002c031802580362e040308dbc8043005c5ab401d9d46006c71a401983b604e200ac1db0281002e005808f05465e6c0ea835f000e009400a400b83aa450c18f803103aa002c00e84bf006617540b181d5005218bc00c8354803b002c0ea803702a60074010400b80160cac0139671007a2cac23e967103aa2074018862f00460cf435c80fd0089009e195800b164e009c00e8d58804f00c431785d50066075425f8163006200a4013403383da079c4c7814702e900c60ea97d50062002c668832b1a2204645954031855200c401984bf03aa071c06c8147016e1b64101403383aa02544af88f700da4cac3ef403183aa0aa40188eeb097e3414059800b00de1f7c0c281890dca513cae8815f02c213a4275846d0b1e5e2402c8c9118ea00cc5e440598b1e18c43058167012a0b0c18d832700b101be0a38ba703aa0254442832700b20aa417f833c80db02544af80c711ed00c6682800b166e006c595402780320cf2010c00b18e1006600c802101fa1ae40184021803200f415482a3001607540108129006211f440e80451662009c1ce8b2f083610fc47283d11665011615482a3001602540228ccf2fc232da022c47d0546002c04a80450c3a03948384045997232c430f80bb0b7500c6151800b006200de0058b26806300746384027967a2cc459c8b2f0c365c02010c03d05520a8c00581d5030a5694bac810300624afc101978b0b2e048401b80eb004e00740108fd92439009e01381e5248900de0ea818502061ae2018c1d5006d009e6568cb50856331a00cc19100320aa415181d5012a59c468484bf028e440c048810301ea02dc24e815f0db2009cbc483d9041a0faa00cc191054607540e3801901ea061401884bf027e56cc01392f7014e048c351403183aa03d40c2807b02520a8c005803d02a2057c0c684cb01d6352c9428c82804300740c7401983aa025415181c70199002e005802103aa132c0c2822118f200c400c806c80633ccc3d14021810a03640058045003208840ea806d0406163491481d5044200640108085001601b495a80d904061634b3e8d09012a00c4037829f0d7203f40e180bb30f238ca042c00b003208840ea81c700d901eeb38812480df00c400e806f0b8216fc748400b804203a4042809100f6040c07a8045003208840ea809506b21ae400580cd256a46dcb5d85970286424c3a8851b315e06440f595f925ee0cbc187812b09fa08347cb406f860a3ae2005c191008a0064bf996570c5e149c0058609224e3d0a005c021003218bc2e581030d720754022835901d2024407a806f0b1e027418581bf00150276022802102061ae40ea835901d2024407a8019012a5b2c1068415065e) (q (ReplayFast.packedGroup 6 0x140ba417b8d96006a0bac0011ac500deb3c803680130004004413b8d0e014a057c19f032a0e940e040ad800202b2029c1c702420e940b0404d800207ea023c0011a9d00f600082aa803b03e409f40198002166a003cb530003006404a803d00020134023800702220aa41a8809d07ee0072023c189008e05ea000c03d015e04ec151805301e6006400040af812a001c057800702e900f601e813f01f2001c0fe403d807a059c04a417782d6059e0b38177035d07f6032809481171ffc088404d800e022c0fe804c808f03fc02341fd84ae0002012c025046d07ee01285de82bb00940ae4047804a011a08ac0250229046e012811a83f3009423541f7804a10d20fac02507c907ce01284ec828b00940a2407d804a01f20f7c025043d07b6012829483d7009418a41e9804a286a0f2c025105902c601280b083c700948b94139804a04e20f0c0252985077e01296ca81af009406b41db804a412a0ecc02522cd07560128ee483a7009477141d1804a41ba0e7c0251ef9073601290748397009483541c7804a486a0e2c0252005070e01291cc838300948f441bf804a485a0ddc025235d06e60128f78836b00943aa41b3804a41ca0d7c025232506b60129190835700948c4409f804a027a035c02500d506a60128f0e834f009476641a3804a0c5a0d0c02523d9067e01291ea833b0094836419b804a40b20ccc0252131065e01290f4832b00947fa4191804a42720c7c025212d063601290188317009418c4189804a0d620c3c0252451061601291b283070094850417b804a0d5a0bbc2870101022e012808b012905d6012959b012904be07c812e82e300947c1416f804a5b22001c025000505ae0128ea4800300940004169804a48ba0b3c02523e502661fd809882cb0e941f396b32e6d058e6c984211b0d04d601285191dea121c0a181351dad0586012922282b300946494155804a44f20a9c0251f95053e012959a829700943a8413f804a450a09bc0252f9102160128084825f00942a9412788825a3a090c025201501960128064823f009410e4111804a022a075c1050111038e079808881bb122cadb40d38e5e038a065c445070502e623b80208117022c8f940b3808658ea057c0f9011102b66b5801716a5028605c842d0259022e0418087804a41da041c28901030094916407586ce004c1ce40458d320b8434a4041a33e477413f908680730e9c444878b0b69009e07c85448047008c0434011804e00640084027abea1b4408f80948023615ca488011004e130c21f853d09d2561c32695f50c9600c4272951f00ea022c6fd80810de2008c27a9481027e00e409c80f301c20b8c93d8372807357d40088027098610fc29e84e92b0e193432580310de21c7427280810a5255dcbc88205306a042c20784a102aa052c013902b0022130c21f853d09d2561c32695f50c9600c40a78045064e01d40458dfb002600e461b81f7080a0af405090ca8073004cae682130e223742013c4c300ea022c6fd80812bea0044378802300724fc427595bd0d4a010438e83bd00f601ac887802680731cd401c8013098601d40458dfb010257d435380232b0e1a9402086e3015a04b45318c37186207dc202808307a2108409884ab2a1a111486680b505aa04e2056c013008a0c9c54c965d0e2235a2022c011008900e62618075011602b46fd8b5700722d8c30d9823248d02b626186f1088a10dc09b84c300ea022c6fd80812bea1bc4011853901f604e4058859707ba02b435f871d00f656f2056c08b2bea048499b408b80ea1bc401187290a2e02b4ac495672f9d02062618075010237ec9c781052f1d02060118081010f145cbe74081abea01d437884c30046021c983951f0a7a03b407c84e709d213acac380812a561a94020871d00f6027c887831881031bc40439307098610dc29e84e92b0e547c07c80ff03b61ae4afa801100ea008c27a871d077a50440938095013e524495680cb0c225b5c018820f06ce46c48639009231e48642c28080810f01d437884c3004603f40828445087e4a4c27495870d4a010438e83bd00f6049c04f401180ea130c01181e703d6263c0088f671bf6027c03580f92cc900464c781eb03ce01d426180231ece00446fd806a8023008c2618075131e3d9c057808713f602cc04581eb03ce00442ae86f11bf60e0cc408301013e281430d842b06e203f491c40b3926a004c50840af8aca1bc4151837280eb006c261802303de07b40f5813f1a55011e0ed8000806b0964155402b80262ec200ac6872dd5002e0128f80800f002c00a8035000e0d4c0ed80950002172cb644007800e00d4012802b0129001e00a8035000e035a01ec015006a062c04a40358016076c30580750b0e163c01a8047007a0c7c10f403d8c1600f403a40358c1600d403ac62d016618c2023c03d016650b4005831f0b22163c2c38593002a054c0ac9717054603fc0828047079204ac9f6820d0a3201d4075403d802a18bc1548593012a00a601296bc801f00340c0400b804a003c305800b0c6218bc00a82a90b2602ba005c00f0c1602cc316858f005216440698519007a002c09740d3801e02cc305862d0b1e4fb2014c00f0c1602cc316858f2dd600a41ac830b037d02be08d8094801f003c1af82a902c1003e069800f002a02ba069c00f002a034a007c00702c2) (ReplayFast.packedGroup 6 0x163412c80c500561a34043818502d2058401d807b030500ae01a801e8047007c965802301d6007c007891900d1008e00f824b001e00f448c868b00d1000e001862f2ff2034a007c00f003e008c15392b50056012ca7381368057007c01182a7256a003c0324023801e007c04e8023009603f407c80030c66014c1c3808103c64cd40fa866903ed008e00780230296003c040809d0c3e18740154023801e020404e861d0c3e00ac2ca802329be014436b96e101aa5682011c00f005e008c001404f820a017a017c00f013e165404e800302f602f40178655087e160a017c09f0102013c03588470cbe00ba035c44501960a3cb19404f83ca078c2de8033888a0012017c1b3051606b2007c0330b22003c31680a7014a00bc035809d0152013c1be9369000a0a3c05e85bd021d02a600780a702160354ae84033814e164400797f30a4e00cc0f640a7801e18ba031c063002605fa052c591001e1fea017c59106fe0294007c06b003e1a2c3448caf005e003cabb816e805f1a2c344802f030e05c40b081210752001406e84bb054e07f41e6406b803e088c03580a50d161a2447f40a58c5e042c06a406b9d8a1144111804b0b22007c24a839307220edc1da806b0c5e5fcc0858033260901ae01782a70435007e055811300d6012c11185911d8a12ec00f80c729ce029405480e9014e02bc24a8391076e03d477a810881d318bc2938033026902be055811300d6088c76284bb014e24b447f87ff02d5029e055811300d6111c111406b80d6029c001408d811a058a053c06b022618bc03581130a4e029cbc7811300d6042c03493f93039029e053806b013a044c05580fb088a18bc9c78527000a02f4c0e85bd09de0782053c52500d6044c05581e70092164c05380fb088a18bc9c785270c5a031c002810b00660a3c0749258814f02ac0898eef00d6027403481150bb6168c00280a7015d0456034806b0226045426084c330390456089806b224a18ba035c113015601ac002844702ee01a4b2787fe822702ac0bb9791029d02ae0558110805700ac102410b8a2e000a084c6410c6103d62748607006602da055c0ab03d103a60d381b9074e073a055c0ab2dd600a2055c0ab01d2111c0028177258201aa074c10b2a621a5a06ad3f9000502ae2c3860b2e2e042c343862c814f058433381688143522c0a9402f805e00140c381210752058204bc187024208d40c2402f873601a432d82a7256a061c0d78121005e0612007c00f138101f61cd92c103e500be2bc802f026501ee076813e80db0084214801880d704ec0f940698792044a02ec4470009016e09880a680a718ccabb404581ae045c08a80c080870e3c00240378e12186402e402789820012012ca4f00260802010c22d0349003621e8053004200340128edd2bf204e479080ff0239009603580f5013d003601b8027308200940108053087a010c99a8683012a00140a281e5108e00341d483a307020712021c053004a009c0109335027100de01398410042014c21e838f098260d4a698779009604e2013c053087a009c273841500d2009c2738439000a145c3d48025021261fc4b880bd00ee0824096802d03620502013c053087a009401095f908221054244853f01da038409c40258042014c04f806b025e0252010c0430042014c21e8025054e02c408580ab024d009621e80270042014c01280b10d321a54022858d00f6190c261806d0035009601b84e70086009c00285152aee10f402d80ed004a105202dc043004e001401b85152aee10f40c580258d060092021c03709ce10f402d8413072e010a02dc05b0087010c0138053087a01f4221809680fb096c12b8698804f00dc28a957709ce10f4260955f306a039c2a240218092028c01b979109ce10f42098489004e10f401b84e7082a190c3d496ff09d613a40f3805330fe1a642c68020806f00dc06a96df006e01f4029843d01420a9c07492b52532044e01280048143044c34940018002028201ac001006901d6000807482b700040ad412d800204b203fc00100fd00b6000802c82ff00040bf420980020b12103c001069108160008366836f00040db41dd80020772101c001185d08060008ad283ff000456f41a5800235920d1c0011ad5067e0008a98827b00045fa4123800235ca01bc07d00a610f434c843d30fe048ca1592c1000a002c03e85250f520a9c01b8043004900de00081e7040607fc2ab81a5027a13e401b412389ee067a03ec07d03460f5c27c84f72856163421e951d03ce61fc3d482290bea0a9c12d810b2f2200860918020834710f40cfd625082501f621e805300fa1a0c2a180e1022754c4058407d887a014c34a80ed0a85014e21e807d0cf6062c08980e7087a01f433d9899000a4c1cc25805280fb10f403e9299000a4c1cc258024831715142a18489133d048e000818b03460b0419f40df912a098c004407d81be10f403e8593012a048c08980e90d2d048e33f816a80fb10f498396231476067c07380ff024608a403e80d70c0a008422a86310a4a145c060419f887a04960cf800481bf10f406f80f30a8a04942a141fd893a25fa0fdc0011acd06d60f780bc81230244002419fa2b2454c1d1914c817b02f40ba4195832a3d3cb554195a242454c07e903a83131cbc0da4077800201da0bac0011add0176353805c800b))) (q (ReplayFast.packedGroup 6 0x5c0008003004600bc07f80f300720054020801100761a640248696802b1454067816701ae182c0254013801a002c00481d7002e004c04a80010006081c03380f3020200541018025007a064c0ab84b5097214549be95d902523d54448823a802b02ec20e819c801b002c00481d70026067c0168015002e002c009813d001e20ac21f850d02620034064816c801b017c005800d0026005c09e81230e46011c0148327009e0692014c2b503e207ac0954015801600240eb8011017a00540178029032600b4a218e28805b002c0de800e8053005c01a40098016002421f800f0016010c0178013005200b479e819e805b00a40058009006600841e88449013a010c017938f017a16f420d8017002600c401681ff098a2a1c0be8c7b036d00c631c80308053002c00480330042112404e8043005e4e3c21f841b02e63d9471484b926a200a2021c013034a002c0048449083600cc21f809d0016004c0078029002202f4bc98635309a011a004c0170016004c319810d027a06944158045005e013402180670016004c006965b001e02f4356805b033e023c048800900a601e2026c003012901160058517287a014404e842b22a5010e0118094808302f40018067007a38a405d86210d5a020402081cc807b004c101802506d23612014c00f07a202740058013024600a49bb802f271e00c405e4017802e004c02340238016011402b4017b136002e00981a5002e004c0cf81a3009a106c2168429083e024404e8023001e010c01e800506de00ec0ba800b10560f5402fc015005d013600981a30a0e02b429a886d0f7604f40c987a70129005e00c801702e6013202ec03b01390146013805080af00fc040405580ba0272029c5c30b8202f4b2d809c80a300cc29f402b800200aa027c52301a1012e00080b6809300040664045800201d2020c00102a1002e00b800a807f00043174005879a001201ec3c7000900ee2f380048073024c0024037898e0012005c013008e00d40058095005e064c009949102461c8c40481a4806b004c09e40318dd20e2c2de84b30db650a4a8388350e4200da014c06301390056000809480175e3400d4001805200040798002800300740058001008a0052005c0030016149400a801d00520004080853d090a00e2005c031002a00a40ee852b001500c600a8593006a000a014c031011200c4014801d2f220212018c029000603dc01f94e70062164c7778093003a5e2cb888124806300740af4029803a0394014801d000200c4c5381a90181002e00e8001001600e606081e8806b023cbc44031828602cc0014029803a046a00ac1890003007401a8519005255dc00a8001006200e4002803b0746072c04181c08077068404181d08073005401a80010006139c28b803101ca039c20d952b011a1a6404e4031806a00a4001979101c5000600a8517000201b4002400180525e2c01a85192aee005420d851709ce00e4b2793eb013a02f404695b12a56342ca988031000100e6014808b006b00a43a58015006a00740f496eb003e02f401c801d03d2106c06c40358052164c3a580150a2e139c02480a3006a007c05e800300735e2c0f7403588360274ab38415011900a600e8176802b058400a81030005005600a8029016a0442014c161002a02d43a580030052172c2c9978b03d25e24b759597036900a60818028802b005400180f702c1005601a9081022207a4014874b002a5bac00f822b017900d6146819480630384058402f82b62d8a015c177029a044200fc0950056007c365801d02ee386c088402b803e1b2c04a802b003a05dc0a481e880570254015801d02d5007e0a58095003a05dc01581e90292052c312862703ce018403787150996531400f402bad0e568c777401fab46189c3128ed90302030c00f83c3042e037a011c4c90009007e2c385d10062018405c4001813a01dc000401d812a04fc07f80038006007400f400f96b2004c0fd4003801e048401189e3005600bc01a8039007a06ac0c78003007601a40ef85872ace01041f383a5013601541fd80990f3a1e6c3d0881b0f121e44426837706ea01c405f84310b02138201dc023000600d401d801e807b00f4001c02f0056000a01ec02b003e012c01a81210072008c0ae827f001e070c2c289e3003e05940ef803b820a62d201cc02f003e5c5c01a802301da62d201ac01f006a0634076819a806b007c01a81210046003c0e5802f0056278c00f8069033a0e942c3805503a6075401e81070442076c039856b0f0a5d840d9402f80560484007802313c6007c040802f007201a44238453074a20843c6803b009e07e402a804b00e5013e98b803d03b6088402b80728077020422988210f1a0e94145803b03f24c5c01e81d9044216d201dc57d0096059201cc023009e007a01ac105033500be0e5828b035500ae0118065001e00ac00f4023801e007c017802300571a2c34480688047021c0908023001e007c0158069020a00d40cb840d02a900d600f800f007201a2017c1210046003c017801f010201a401a80390076072c0dd840d037d00ee078803b08f220843c680510322066411a85b480a311e4410878d2e6e012e110803c807703bc0e84039820a028201ac00f005e01a400f86850102008c090809700fa071c0c38087030a05a401c820a805f047c0408023003e) (q (ReplayFast.packedGroup 3 0x440ac4003827e002400280bd000e007c0e4801b0006549c02f4009801a001c29681dd003a517c07080170129001600694910012524400380050016072400180150cf200ba002c021000a0034003852d02e60774a2f80db001d0016003852d002a00bc734886b107e05cc0ee800502f20324a2f800c800b001c2968015005e39a4435883f02e6077402a803700ba0034a2f8147019204640024007800e0064009801f8012006ea48800c802f00ac0f44015803e0272009c0590139004632d803e8007000c03f400d80062d42005c003148900260018b64800f001c001c01b012a002c0098033004e00341fc800903ae) (ReplayFast.packedGroup 0 0x254000802f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36522 : (runProg 6 (evenMask 217) (s36522,get4 s36522 0) p36522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h30 h64 h72 h78 h86 h87 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R (R (R Z6847 u64 64) u92 92) u128 128),(R u1 Z3 1)⟩,⟨(R Z931 u86 86),(R Z4560 u102 102),(R (R Z7686 u64 64) u128 128),(R Z931 u86 86)⟩,⟨Z2017,(R (R Z5231 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u49 Z2688 49),(R Z5643 u26 26),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z175,Z3773,(R (R Z7026 u64 64) u128 128),Z175⟩,⟨Z1102,(R (R (R Z4952 u23 23) u86 86) u87 87),Z1102,Z1102⟩,⟨(R u43 Z2224 43),(R Z5346 u26 26),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,(R Z5792 u102 102),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z397 72),(R Z4090 u102 102),(R Z7321 u16 16),(R u72 Z397 72)⟩,⟨(R u93 Z1495 93),Z5046,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5446 u27 27) u86 86) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3047,(R Z6198 u30 30),Z3047,Z3047⟩⟩,⟨⟨(R Z591 u16 16),(R Z4336 u86 86),(R (R Z7433 u64 64) u128 128),(R Z591 u16 16)⟩,⟨(R Z1779 u102 102),(R (R (R Z5130 u27 27) u78 78) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2530 49),(R (R Z5558 u23 23) u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R (R (R Z6598 u30 30) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z6917 u16 16),(R u65 Z30 65)⟩,⟨Z989,Z4620,(R Z7784 u30 30),Z989⟩,⟨Z2052,(R Z5249 u27 27),Z2052,Z2052⟩,⟨Z2754,(R Z5670 u27 27),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R (R (R Z7144 u30 30) u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R Z1227 u8 8),(R (R Z4973 u23 23) u87 87),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2241 107),Z5378,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z5829 u102 102),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4144 u27 27) u78 78),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u93 Z1552 93),(R Z5069 u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5485 u86 86) u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R Z6310 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4386 u23 23) u87 87),(R Z7492 u30 30),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1847,(R Z5161 u78 78),Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R (R Z5575 u23 23) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3390,Z6690,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R Z6937 u30 30),(R u65 Z63 65)⟩,⟨Z1005,(R Z4904 u78 78),(R (R Z7831 u64 64) u128 128),Z1005⟩,⟨(R u72 Z2085 72),Z5283,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2815,(R Z5706 u27 27),Z2815,Z2815⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R (R Z7226 u64 64) u128 128),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R Z4990 u26 26),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2273 107),Z5405,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2978,Z5962,Z2978,Z2978⟩⟩,⟨⟨Z495,(R (R Z4198 u23 23) u87 87),(R (R Z7368 u16 16) u30 30),Z495⟩,⟨Z1625,(R (R (R Z5090 u27 27) u78 78) u86 86),Z1625,Z1625⟩,⟨(R Z2484 u128 128),(R (R (R Z5514 u23 23) u26 26) u87 87),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6370,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z773,(R (R Z4414 u23 23) u87 87),(R Z7569 u30 30),Z773⟩,⟨Z1879,(R Z5187 u78 78),Z1879,Z1879⟩,⟨Z2647,(R (R Z5592 u26 26) u27 27),Z2647,Z2647⟩,⟨Z3456,(R Z6764 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z6978,(R u65 Z126 65)⟩,⟨(R Z1037 u92 92),(R Z4925 u27 27),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2178,Z5312,Z2178,Z2178⟩,⟨Z2844,Z5768,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z381 72),Z4053,(R Z7299 u16 16),(R u72 Z381 72)⟩,⟨Z1397,Z5023,Z1397,Z1397⟩,⟨(R u45 Z2312 45),(R (R (R Z5425 u23 23) u86 86) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2996,Z6056,Z2996,Z2996⟩⟩,⟨⟨(R u107 Z545 107),Z4274,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z545 107)⟩,⟨Z1678,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2512 113),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),Z6518,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4478 u27 27),(R (R Z7643 u30 30) u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,(R (R Z5210 u27 27) u86 86),Z1950,Z1950⟩,⟨Z2667,(R Z5621 u26 26),Z2667,Z2667⟩,⟨Z3503,Z6788,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6852 u30 30),(R u1 Z18 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4568,(R (R Z7736 u30 30) u92 92),(R (R Z957 u23 23) u27 27)⟩,⟨Z2025,(R (R Z5235 u26 26) u27 27),Z2025,Z2025⟩,⟨(R u113 Z2713 113),(R Z5648 u26 26),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3799,(R (R Z7036 u64 64) u128 128),(R u72 Z180 72)⟩,⟨Z1111,(R (R Z4958 u86 86) u102 102),Z1111,Z1111⟩,⟨(R u107 Z2228 107),(R Z5350 u26 26),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,Z5802,Z2879,Z2879⟩⟩,⟨⟨(R u72 Z401 72),Z4104,(R Z7326 u16 16),(R u72 Z401 72)⟩,⟨(R u93 Z1501 93),Z5052,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2334 45),(R (R Z5450 u27 27) u86 86),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3073 u64 64),Z6218,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4352 u86 86),(R Z7454 u30 30),(R Z614 u92 92)⟩,⟨Z1784,(R (R Z5136 u27 27) u78 78),Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R (R (R Z5562 u23 23) u87 87) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R (R Z6628 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z6921 u16 16),Z35⟩,⟨Z993,(R Z4648 u102 102),(R (R (R Z7790 u30 30) u64 64) u128 128),Z993⟩,⟨Z2060,(R Z5256 u27 27),Z2060,Z2060⟩,⟨(R Z2781 u102 102),(R Z5676 u27 27),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R Z7176 u16 16),(R u65 Z227 65)⟩,⟨(R u72 Z1247 72),(R (R Z4977 u23 23) u87 87),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2245 43),(R Z5382 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2949,(R Z5837 u102 102),Z2949,Z2949⟩⟩,⟨⟨Z459,(R (R Z4158 u78 78) u102 102),(R (R (R Z7352 u16 16) u64 64) u128 128),Z459⟩,⟨Z1582,(R (R Z5075 u26 26) u78 78),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5495 u86 86),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3134 109),Z6322,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4396 u23 23) u87 87),(R (R Z7511 u64 64) u128 128),(R Z693 u16 16)⟩,⟨Z1856,(R (R Z5165 u78 78) u102 102),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z5579 u23 23) u87 87),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,Z6702,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z6947,(R u65 Z67 65)⟩,⟨Z1009,(R (R Z4909 u27 27) u78 78),(R (R Z7841 u64 64) u128 128),Z1009⟩,⟨(R u72 Z2095 72),(R Z5291 u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2821,Z5755,Z2821,Z2821⟩⟩,⟨⟨Z300,Z3879,(R (R (R Z7264 u30 30) u64 64) u128 128),Z300⟩,⟨Z1341,(R Z4996 u27 27),Z1341,Z1341⟩,⟨(R u107 Z2277 107),Z5409,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2984,(R Z5990 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z505,(R Z4207 u27 27),(R Z7377 u16 16),Z505⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5096 u78 78) u86 86),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R (R (R Z5518 u23 23) u26 26) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3189,Z6404,Z3189,Z3189⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z4422 u26 26) u27 27),(R Z7593 u92 92),(R u72 Z808 72)⟩,⟨Z1886,(R (R Z5194 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2651,(R (R Z5597 u26 26) u27 27),Z2651,Z2651⟩,⟨Z3463,(R (R Z6769 u16 16) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z149,Z3756,(R (R (R Z7000 u64 64) u92 92) u128 128),Z149⟩,⟨(R Z1041 u92 92),Z4930,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2203,(R (R (R Z5328 u23 23) u27 27) u87 87),Z2203,Z2203⟩,⟨Z2852,Z5773,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4065 u23 23) u87 87),(R Z7305 u16 16),(R u72 Z385 72)⟩,⟨(R Z1409 u92 92),(R Z5029 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R (R (R Z5429 u23 23) u86 86) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3005 43),Z6102,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4283 u102 102),Z7405,(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5117 u26 26) u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z5545 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3261 u128 128),(R Z6542 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4492 u27 27),(R Z7653 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1959,(R Z5218 u86 86),Z1959,Z1959⟩,⟨Z2672,(R (R Z5628 u26 26) u102 102),Z2672,Z2672⟩,⟨Z3519,(R Z6796 u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R (R Z6873 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z970,Z4582,(R (R (R Z7765 u64 64) u92 92) u128 128),Z970⟩,⟨Z2043,(R Z5240 u26 26),Z2043,Z2043⟩,⟨(R u113 Z2720 113),(R Z5652 u26 26),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3816,(R Z7056 u16 16),(R u72 Z185 72)⟩,⟨Z1214,(R Z4964 u86 86),Z1214,Z1214⟩,⟨(R u107 Z2233 107),(R Z5358 u27 27),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2888 u128 128),Z5808,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z405 72),Z4114,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u72 Z405 72)⟩,⟨(R u93 Z1513 93),Z5056,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2338 45),(R (R Z5473 u86 86) u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3078 u64 64),(R Z6276 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4371 u23 23) u26 26) u87 87),(R Z7458 u30 30),Z618⟩,⟨(R u107 Z1818 107),(R Z5150 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R (R Z5566 u23 23) u87 87),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,Z6646,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z6925 u16 16),(R u1 Z39 1)⟩,⟨Z997,Z4677,(R (R (R Z7796 u30 30) u64 64) u128 128),Z997⟩,⟨(R Z2071 u8 8),Z5270,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z5683 u27 27) u102 102),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7181 u16 16),(R u65 Z239 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z4982 u26 26),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2249 43),Z5388,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2963,Z5855,Z2963,Z2963⟩⟩,⟨⟨Z472,(R Z4174 u78 78),(R (R Z7358 u16 16) u92 92),Z472⟩,⟨Z1604,(R (R Z5080 u78 78) u102 102),Z1604,Z1604⟩,⟨(R Z2457 u16 16),(R Z5500 u86 86),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3143 109),Z6334,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4404 u23 23) u87 87),(R Z7535 u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1862,(R (R Z5170 u78 78) u102 102),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z5583 u23 23) u87 87),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3434,(R Z6715 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z6959,(R u65 Z71 65)⟩,⟨Z1021,(R Z4914 u78 78),(R (R Z7850 u64 64) u128 128),Z1021⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5304,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2835 u87 87),Z5760,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3883,(R (R Z7286 u64 64) u128 128),(R (R Z325 u8 8) u23 23)⟩,⟨Z1351,Z5012,Z1351,Z1351⟩,⟨(R u45 Z2300 45),Z5415,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2988,Z6010,Z2988,Z2988⟩⟩,⟨⟨(R Z510 u78 78),Z4226,(R Z7386 u16 16),(R Z510 u78 78)⟩,⟨Z1659,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2499 49),(R (R (R Z5523 u23 23) u27 27) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u128 128),(R Z6456 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4448 u26 26),(R Z7600 u30 30),(R u72 Z812 72)⟩,⟨(R u45 Z1892 45),(R Z5200 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R Z5611 u26 26),Z2659,Z2659⟩,⟨Z3488,(R Z6775 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3761,(R Z7005 u30 30),(R Z163 u8 8)⟩,⟨(R Z1067 u29 29),Z4934,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u43 Z2212 43),(R (R Z5335 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2861 u64 64),Z5779,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4070 u26 26),(R Z7309 u16 16),(R u72 Z389 72)⟩,⟨Z1430,(R Z5034 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R (R (R Z5435 u26 26) u86 86) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3031 107),Z6138,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z559,Z4312,Z7411,Z559⟩,⟨Z1742,(R (R Z5121 u26 26) u78 78),Z1742,Z1742⟩,⟨Z2522,(R (R Z5549 u23 23) u87 87),Z2522,Z2522⟩,⟨Z3318,(R Z6562 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z904 u26 26),(R Z4500 u27 27),(R Z7658 u30 30),(R Z904 u26 26)⟩,⟨Z1966,(R (R (R Z5222 u23 23) u26 26) u87 87),Z1966,Z1966⟩,⟨Z2676,(R Z5632 u26 26),Z2676,Z2676⟩,⟨Z3545,(R Z6809 u30 30),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z6892 u30 30),(R u65 Z26 65)⟩,⟨(R Z984 u87 87),Z4596,(R Z7778 u30 30),(R Z984 u87 87)⟩,⟨Z2048,(R Z5244 u26 26),Z2048,Z2048⟩,⟨Z2734,(R Z5666 u27 27),Z2734,Z2734⟩⟩,⟨⟨Z194,Z3823,(R Z7086 u30 30),Z194⟩,⟨(R Z1223 u23 23),(R (R Z4969 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2237 107),Z5373,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2892 u128 128),(R Z5818 u102 102),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4132 u78 78) u86 86),(R Z7337 u16 16),(R u1 Z420 1)⟩,⟨(R u93 Z1517 93),(R Z5064 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2361 109),(R Z5478 u86 86),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6294,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4375 u23 23) u27 27) u87 87),Z7480,(R u45 Z631 45)⟩,⟨Z1833,(R Z5155 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z5570 u23 23) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,Z6674,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z6930 u16 16),(R u1 Z43 1)⟩,⟨Z1001,Z4704,Z7819,Z1001⟩,⟨Z2081,Z5274,Z2081,Z2081⟩,⟨Z2795,(R Z5692 u27 27),Z2795,Z2795⟩⟩,⟨⟨Z256,Z3863,(R Z7185 u16 16),Z256⟩,⟨Z1284,(R Z4986 u26 26),Z1284,Z1284⟩,⟨(R u107 Z2269 107),(R Z5395 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u26 26),Z5863,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4189,(R (R Z7363 u16 16) u30 30),(R Z483 u26 26)⟩,⟨(R u93 Z1611 93),(R Z5084 u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2476,(R (R (R (R Z5509 u23 23) u26 26) u27 27) u87 87),Z2476,Z2476⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6348 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4409 u23 23) u87 87),(R (R Z7560 u64 64) u128 128),(R Z748 u16 16)⟩,⟨Z1867,(R Z5179 u78 78),Z1867,Z1867⟩,⟨Z2636,(R (R Z5588 u26 26) u27 27),Z2636,Z2636⟩,⟨Z3451,Z6726,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R Z6970 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1028,(R Z4920 u78 78),Z1028,Z1028⟩,⟨Z2155,Z5308,Z2155,Z2155⟩,⟨(R Z2839 u87 87),(R Z5764 u102 102),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z333 72),Z3910,(R Z7294 u16 16),(R u72 Z333 72)⟩,⟨(R Z1355 u92 92),Z5017,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2308 45),(R (R (R Z5421 u23 23) u86 86) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2992,Z6034,Z2992,Z2992⟩⟩,⟨⟨(R u43 Z521 43),(R Z4261 u26 26),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z521 43)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u128 128),(R (R Z6492 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z822,(R Z4464 u26 26),(R (R Z7626 u64 64) u128 128),Z822⟩,⟨(R u109 Z1931 109),Z5206,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,(R Z5615 u26 26),Z2663,Z2663⟩,⟨Z3496,Z6781,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3765,Z7016,(R Z167 u8 8)⟩,⟨Z1096,(R Z4939 u26 26),Z1096,Z1096⟩,⟨(R u43 Z2218 43),(R (R Z5340 u26 26) u27 27),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2866 u64 64),Z5786,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z393 72),Z4082,(R Z7316 u16 16),(R u72 Z393 72)⟩,⟨(R (R Z1435 u26 26) u27 27),Z5042,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u109 Z2326 109),(R (R Z5440 u26 26) u86 86),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3041 107),(R (R Z6168 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4316 u23 23) u86 86) u87 87),(R Z7424 u92 92),(R Z586 u16 16)⟩,⟨Z1755,(R (R Z5125 u26 26) u78 78),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R Z5554 u23 23) u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z6574 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z908 u26 26),(R Z4512 u27 27),(R (R Z7672 u64 64) u128 128),(R Z908 u26 26)⟩,⟨Z1996,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1996,Z1996⟩,⟨Z2680,(R Z5639 u26 26),Z2680,Z2680⟩,⟨Z3553,(R (R Z6828 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R Z6849 u30 30),(R u1 Z4 1)⟩,⟨(R Z932 u86 86),Z4565,(R (R Z7687 u64 64) u128 128),(R Z932 u86 86)⟩,⟨Z2018,(R (R Z5232 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u49 Z2694 49),(R Z5645 u26 26),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z177,Z3793,(R (R Z7030 u64 64) u128 128),Z177⟩,⟨Z1105,(R (R Z4953 u26 26) u86 86),Z1105,Z1105⟩,⟨(R u43 Z2225 43),(R Z5347 u26 26),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2873,(R Z5795 u102 102),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z398 72),(R Z4092 u102 102),(R (R Z7322 u16 16) u92 92),(R u72 Z398 72)⟩,⟨(R u93 Z1497 93),Z5048,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R (R Z5447 u27 27) u86 86),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z6202,Z3052,Z3052⟩⟩,⟨⟨Z602,(R (R Z4340 u86 86) u102 102),(R (R Z7444 u30 30) u92 92),Z602⟩,⟨(R Z1780 u102 102),(R (R Z5132 u27 27) u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2531 49),(R (R (R Z5559 u23 23) u87 87) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R (R (R Z6600 u30 30) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R Z6918 u16 16),(R u65 Z31 65)⟩,⟨Z990,(R Z4624 u102 102),(R (R (R Z7786 u30 30) u64 64) u128 128),Z990⟩,⟨Z2054,(R (R Z5250 u27 27) u102 102),Z2054,Z2054⟩,⟨Z2757,(R Z5671 u27 27),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R Z7173 u16 16),(R u65 Z221 65)⟩,⟨(R u72 Z1244 72),(R (R Z4974 u23 23) u87 87),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2242,Z5379,Z2242,Z2242⟩,⟨(R u113 Z2937 113),(R Z5830 u102 102),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4150 u78 78),(R (R Z7343 u16 16) u92 92),(R u65 Z440 65)⟩,⟨Z1558,(R Z5071 u78 78),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5488 u86 86),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),(R Z6312 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4388 u23 23) u87 87),(R Z7502 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1849,(R Z5162 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z5576 u23 23) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3403,Z6694,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,Z6939,(R u65 Z64 65)⟩,⟨Z1006,(R (R Z4906 u78 78) u86 86),Z7833,Z1006⟩,⟨Z2092,Z5284,Z2092,Z2092⟩,⟨Z2816,(R Z5707 u27 27),Z2816,Z2816⟩⟩,⟨⟨(R Z271 u8 8),Z3875,(R Z7229 u30 30),(R Z271 u8 8)⟩,⟨Z1304,(R Z4992 u27 27),Z1304,Z1304⟩,⟨(R u107 Z2274 107),Z5406,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2979,Z5970,Z2979,Z2979⟩⟩,⟨⟨Z499,(R (R Z4200 u23 23) u87 87),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z499⟩,⟨Z1630,(R (R Z5093 u78 78) u86 86),Z1630,Z1630⟩,⟨(R Z2485 u128 128),(R (R (R Z5515 u23 23) u26 26) u87 87),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6386,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z774,(R (R Z4416 u23 23) u87 87),Z7574,Z774⟩,⟨Z1882,(R Z5188 u78 78),Z1882,Z1882⟩,⟨Z2648,(R (R Z5593 u26 26) u27 27),Z2648,Z2648⟩,⟨Z3458,(R Z6765 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R (R Z6981 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1038,Z4927,Z1038,Z1038⟩,⟨Z2198,(R (R (R Z5313 u23 23) u86 86) u87 87),Z2198,Z2198⟩,⟨Z2846,Z5770,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z382 72),Z4055,(R Z7301 u16 16),(R u72 Z382 72)⟩,⟨Z1403,Z5024,Z1403,Z1403⟩,⟨(R u109 Z2313 109),(R (R (R Z5426 u23 23) u86 86) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,(R Z6066 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z547 107),Z4276,Z7399,(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z5542 u23 23) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),(R (R Z6530 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4480 u27 27),(R Z7647 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1953,(R (R Z5214 u86 86) u102 102),Z1953,Z1953⟩,⟨Z2669,(R Z5622 u26 26),Z2669,Z2669⟩,⟨Z3505,Z6790,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R (R Z6855 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4572,(R (R Z7737 u30 30) u92 92),(R (R Z958 u23 23) u27 27)⟩,⟨Z2032,(R Z5237 u26 26),Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R Z5649 u26 26),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z181,Z3800,(R Z7037 u16 16),Z181⟩,⟨Z1114,(R Z4960 u86 86),Z1114,Z1114⟩,⟨(R u107 Z2229 107),(R Z5351 u26 26),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2882,Z5803,Z2882,Z2882⟩⟩,⟨⟨(R u72 Z402 72),Z4105,(R Z7327 u16 16),(R u72 Z402 72)⟩,⟨(R u93 Z1503 93),Z5053,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2335 45),(R (R Z5451 u27 27) u86 86),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3074 u64 64),Z6222,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4359 u86 86),(R Z7455 u30 30),(R Z615 u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5137 u27 27) u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z6634,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R (R Z6922 u16 16) u92 92),(R u1 Z36 1)⟩,⟨Z994,Z4673,(R Z7791 u30 30),Z994⟩,⟨Z2061,(R Z5257 u27 27),Z2061,Z2061⟩,⟨(R Z2782 u86 86),(R Z5678 u27 27),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R Z7177 u16 16),(R u65 Z232 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R Z4978 u23 23) u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2246 43),Z5383,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2952,Z5839,Z2952,Z2952⟩⟩,⟨⟨Z460,(R (R Z4160 u78 78) u102 102),(R (R (R Z7353 u16 16) u30 30) u92 92),Z460⟩,⟨(R u93 Z1599 93),(R (R Z5076 u27 27) u78 78),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5496 u86 86),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3137 109),Z6326,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4398 u23 23) u87 87),(R Z7526 u92 92),(R (R Z694 u16 16) u30 30)⟩,⟨Z1858,(R (R Z5166 u78 78) u102 102),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3418,(R (R Z6706 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R Z6950 u30 30),(R u65 Z68 65)⟩,⟨Z1016,(R Z4911 u78 78),(R (R Z7845 u64 64) u128 128),Z1016⟩,⟨(R Z2096 u102 102),Z5296,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2827,Z5757,Z2827,Z2827⟩⟩,⟨⟨Z315,Z3880,Z7274,Z315⟩,⟨Z1342,(R Z4997 u27 27),Z1342,Z1342⟩,⟨(R u107 Z2278 107),Z5410,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2985,(R Z5992 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R Z506 u78 78),Z4214,(R Z7379 u16 16),(R Z506 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5098 u78 78) u86 86),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2492 49),(R (R (R Z5519 u23 23) u26 26) u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3201,(R Z6416 u30 30),Z3201,Z3201⟩⟩,⟨⟨Z809,(R (R Z4424 u26 26) u27 27),(R (R (R Z7596 u64 64) u92 92) u128 128),Z809⟩,⟨Z1887,(R Z5195 u26 26),Z1887,Z1887⟩,⟨Z2652,(R Z5608 u26 26),Z2652,Z2652⟩,⟨Z3464,(R (R Z6770 u16 16) u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z156,Z3758,(R Z7002 u30 30),Z156⟩,⟨(R (R Z1063 u23 23) u29 29),Z4931,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2204,(R (R Z5330 u23 23) u87 87),Z2204,Z2204⟩,⟨Z2853,Z5775,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4066 u23 23) u87 87),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u72 Z386 72)⟩,⟨(R Z1410 u92 92),(R Z5030 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),(R (R (R Z5430 u23 23) u86 86) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3011 43),Z6110,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4284 u102 102),Z7406,(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5118 u26 26) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z5546 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3262 u128 128),(R Z6550 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4493 u27 27),(R Z7654 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R Z5219 u86 86),Z1962,Z1962⟩,⟨Z2673,(R (R Z5629 u26 26) u102 102),Z2673,Z2673⟩,⟨Z3521,Z6801,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z6875,(R u65 Z23 65)⟩,⟨Z971,Z4584,(R (R (R Z7775 u30 30) u64 64) u128 128),Z971⟩,⟨Z2044,(R Z5241 u26 26),Z2044,Z2044⟩,⟨(R u113 Z2725 113),(R Z5663 u27 27),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3817,(R (R Z7058 u16 16) u92 92),(R u72 Z186 72)⟩,⟨Z1216,(R Z4965 u86 86),Z1216,Z1216⟩,⟨(R u107 Z2234 107),(R Z5359 u27 27),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2889,Z5813,Z2889,Z2889⟩⟩,⟨⟨Z406,Z4116,(R Z7332 u16 16),Z406⟩,⟨(R u93 Z1514 93),(R (R Z5058 u78 78) u86 86),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2339 45),(R Z5474 u86 86),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,(R (R (R Z6289 u16 16) u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4372 u23 23) u26 26) u87 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R u107 Z1819 107),(R Z5151 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R Z5567 u23 23) u87 87),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,Z6648,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R Z6926 u16 16),(R u1 Z40 1)⟩,⟨Z998,Z4679,(R (R Z7807 u64 64) u128 128),Z998⟩,⟨(R Z2072 u8 8),Z5271,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z5684 u27 27) u102 102),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3860,(R Z7182 u16 16),Z244⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4983 u26 26) u102 102),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2250 43),Z5389,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2968 u26 26),Z5856,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z477,(R Z4176 u78 78),(R (R Z7360 u16 16) u92 92),Z477⟩,⟨Z1605,(R Z5081 u78 78),Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5502 u86 86),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),Z6338,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z724,(R (R Z4405 u23 23) u87 87),(R (R (R Z7538 u30 30) u64 64) u128 128),Z724⟩,⟨Z1863,(R Z5174 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z5584 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3436,Z6717,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R Z6961 u92 92),Z87⟩,⟨Z1022,(R Z4915 u78 78),(R (R Z7851 u64 64) u128 128),Z1022⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5305,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R Z5761 u102 102),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z328 72),Z3884,(R (R Z7289 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1352,(R Z5013 u102 102),Z1352,Z1352⟩,⟨(R u45 Z2301 45),Z5417,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,Z6014,Z2989,Z2989⟩⟩,⟨⟨(R Z511 u78 78),Z4252,(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z511 u78 78)⟩,⟨Z1665,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1665,Z1665⟩,⟨(R u49 Z2505 49),(R (R (R (R Z5524 u23 23) u27 27) u87 87) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),(R Z6458 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z813,(R Z4449 u26 26),(R Z7601 u30 30),Z813⟩,⟨(R u45 Z1899 45),Z5202,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,(R Z5612 u26 26),Z2660,Z2660⟩,⟨Z3489,(R Z6777 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z7006 u30 30),(R Z164 u8 8)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4935,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u43 Z2213 43),(R (R Z5336 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2862 u64 64),Z5783,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4072 u26 26),(R (R Z7310 u16 16) u92 92),(R u72 Z390 72)⟩,⟨Z1431,(R Z5035 u102 102),Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R (R Z5437 u26 26) u86 86),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3033 107),Z6154,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,(R (R (R Z4313 u23 23) u86 86) u87 87),(R Z7414 u30 30),Z565⟩,⟨Z1743,(R (R Z5122 u26 26) u78 78),Z1743,Z1743⟩,⟨(R u49 Z2523 49),(R (R Z5550 u23 23) u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R (R (R Z6566 u64 64) u92 92) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z905 u26 26),(R Z4505 u27 27),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z905 u26 26)⟩,⟨Z1967,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1967,Z1967⟩,⟨Z2677,(R Z5635 u26 26),Z2677,Z2677⟩,⟨Z3546,(R Z6819 u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z6901 u16 16),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),Z4600,(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z985 u87 87)⟩,⟨Z2049,(R Z5245 u26 26),Z2049,Z2049⟩,⟨Z2748,(R Z5667 u27 27),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R Z7098 u30 30),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z4970 u23 23) u87 87),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2238 107),(R Z5374 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z5819 u102 102),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7338 u16 16),(R u1 Z423 1)⟩,⟨(R u93 Z1518 93),(R (R Z5065 u78 78) u102 102),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z5481 u86 86) u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3102 u92 92),Z6296,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4376 u23 23) u27 27) u87 87),(R (R Z7482 u64 64) u128 128),(R u45 Z633 45)⟩,⟨Z1837,(R Z5156 u78 78),Z1837,Z1837⟩,⟨Z2575,(R (R Z5572 u23 23) u87 87),Z2575,Z2575⟩,⟨Z3384,Z6682,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R (R (R Z6931 u16 16) u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1002,Z4708,(R (R Z7822 u64 64) u128 128),Z1002⟩,⟨(R u72 Z2082 72),Z5275,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2801,(R Z5700 u27 27),Z2801,Z2801⟩⟩,⟨⟨Z267,Z3866,(R Z7186 u16 16),Z267⟩,⟨(R u93 Z1286 93),(R Z4987 u26 26),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2270 107),(R Z5396 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,Z5864,Z2973,Z2973⟩⟩,⟨⟨(R Z484 u26 26),Z4190,(R (R Z7364 u16 16) u30 30),(R Z484 u26 26)⟩,⟨(R u93 Z1614 93),(R Z5085 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2479,(R (R (R Z5511 u23 23) u26 26) u87 87),Z2479,Z2479⟩,⟨Z3158,Z6356,Z3158,Z3158⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4410 u23 23) u87 87),(R (R Z7563 u64 64) u128 128),(R Z749 u16 16)⟩,⟨Z1875,(R Z5180 u78 78),Z1875,Z1875⟩,⟨Z2642,(R (R Z5589 u26 26) u27 27),Z2642,Z2642⟩,⟨Z3452,(R (R Z6730 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z6972 u92 92),(R u65 Z115 65)⟩,⟨Z1031,(R Z4922 u86 86),Z1031,Z1031⟩,⟨Z2175,Z5309,Z2175,Z2175⟩,⟨Z2840,(R Z5765 u102 102),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z3918 u23 23) u87 87),(R Z7295 u16 16),(R u72 Z335 72)⟩,⟨(R Z1356 u92 92),Z5018,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2309 45),(R (R (R Z5422 u23 23) u86 86) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,Z6036,Z2993,Z2993⟩⟩,⟨⟨(R u43 Z525 43),(R Z4262 u26 26),(R Z7393 u16 16),(R u43 Z525 43)⟩,⟨(R Z1675 u128 128),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2509 113),(R (R (R Z5528 u23 23) u27 27) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R Z6498 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u72 Z823 72),(R Z4468 u26 26),(R (R Z7629 u64 64) u128 128),(R u72 Z823 72)⟩,⟨(R u109 Z1936 109),Z5207,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,(R Z5616 u26 26),Z2664,Z2664⟩,⟨Z3498,(R Z6783 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3767,Z7018,(R u72 Z172 72)⟩,⟨Z1098,Z4943,Z1098,Z1098⟩,⟨(R u43 Z2221 43),(R Z5342 u26 26),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2867,Z5788,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z394 72),Z4084,(R Z7318 u16 16),(R u72 Z394 72)⟩,⟨(R (R Z1437 u26 26) u27 27),Z5043,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2327 109),(R (R Z5441 u26 26) u86 86),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3042 107),Z6174,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4322 u27 27) u86 86),(R Z7425 u30 30),(R Z587 u16 16)⟩,⟨Z1756,(R (R Z5126 u26 26) u78 78),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R (R Z5555 u23 23) u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R Z6578 u30 30),Z3326,Z3326⟩⟩,⟨⟨Z923,Z4554,(R (R Z7677 u64 64) u128 128),Z923⟩,⟨Z2006,(R (R Z5228 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2681,(R Z5640 u26 26),Z2681,Z2681⟩,⟨Z3555,(R Z6830 u30 30),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R Z6850 u30 30),(R u1 Z8 1)⟩,⟨Z933,Z4566,(R (R (R Z7704 u30 30) u64 64) u128 128),Z933⟩,⟨Z2020,(R (R Z5233 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2708 113),(R Z5646 u26 26),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3794,(R (R Z7033 u64 64) u128 128),(R u72 Z178 72)⟩,⟨Z1107,(R (R Z4954 u27 27) u86 86),Z1107,Z1107⟩,⟨(R u107 Z2226 107),(R Z5348 u26 26),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,Z5797,Z2876,Z2876⟩⟩,⟨⟨(R u72 Z399 72),Z4094,(R (R Z7323 u16 16) u30 30),(R u72 Z399 72)⟩,⟨(R u93 Z1498 93),Z5050,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),(R (R Z5448 u27 27) u86 86),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,Z6206,Z3056,Z3056⟩⟩,⟨⟨(R Z612 u92 92),(R Z4348 u86 86),(R Z7448 u92 92),(R Z612 u92 92)⟩,⟨Z1781,(R (R Z5133 u27 27) u78 78),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z6622,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R Z6919 u16 16),(R u65 Z32 65)⟩,⟨Z991,(R Z4632 u102 102),(R Z7787 u30 30),Z991⟩,⟨Z2055,(R Z5252 u27 27),Z2055,Z2055⟩,⟨Z2762,(R Z5673 u27 27),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R Z7174 u16 16),(R u65 Z225 65)⟩,⟨Z1245,(R (R Z4975 u23 23) u87 87),Z1245,Z1245⟩,⟨(R u43 Z2243 43),Z5380,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,(R Z5832 u102 102),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4152 u78 78),(R Z7347 u16 16),(R u65 Z446 65)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5072 u78 78),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5489 u86 86),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3117 45),(R Z6314 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4390 u23 23) u87 87) u102 102),(R Z7503 u30 30),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1850,(R Z5163 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z5577 u23 23) u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R (R Z6698 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z6942,(R u65 Z65 65)⟩,⟨Z1007,(R (R (R Z4907 u23 23) u78 78) u87 87),Z7838,Z1007⟩,⟨(R u72 Z2093 72),(R Z5288 u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2818,(R Z5753 u102 102),Z2818,Z2818⟩⟩,⟨⟨(R Z273 u8 8),Z3876,(R (R Z7237 u64 64) u128 128),(R Z273 u8 8)⟩,⟨Z1338,(R Z4993 u27 27),Z1338,Z1338⟩,⟨(R u107 Z2275 107),Z5407,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2982,Z5972,Z2982,Z2982⟩⟩,⟨⟨Z500,(R Z4205 u27 27),(R Z7372 u16 16),Z500⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5094 u78 78) u86 86) u102 102),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),(R (R (R Z5516 u23 23) u26 26) u87 87),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3183 u30 30),Z6394,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z775,(R (R Z4418 u23 23) u87 87),(R (R Z7577 u64 64) u128 128),Z775⟩,⟨Z1884,(R Z5190 u78 78),Z1884,Z1884⟩,⟨Z2649,(R (R Z5594 u26 26) u27 27),Z2649,Z2649⟩,⟨Z3460,(R Z6766 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R (R Z6992 u30 30) u92 92),(R u65 Z130 65)⟩,⟨(R Z1039 u92 92),Z4928,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2201,(R Z5324 u86 86),Z2201,Z2201⟩,⟨Z2847,Z5771,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z383 72),(R Z4062 u86 86),(R Z7302 u16 16),(R u72 Z383 72)⟩,⟨(R Z1407 u92 92),Z5027,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),(R (R (R Z5427 u23 23) u86 86) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2998,(R Z6068 u30 30),Z2998,Z2998⟩⟩,⟨⟨(R u107 Z548 107),Z4280,(R Z7401 u92 92),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),(R (R Z6532 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4482 u27 27) u102 102),(R Z7648 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,(R Z5216 u86 86),Z1955,Z1955⟩,⟨Z2670,(R Z5623 u26 26),Z2670,Z2670⟩,⟨Z3506,(R (R Z6792 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z6863,(R u65 Z20 65)⟩,⟨(R Z959 u23 23),Z4574,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z959 u23 23)⟩,⟨Z2038,(R Z5238 u26 26),Z2038,Z2038⟩,⟨(R u113 Z2718 113),(R Z5650 u26 26),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z183,Z3810,(R Z7054 u16 16),Z183⟩,⟨Z1201,(R Z4961 u86 86),Z1201,Z1201⟩,⟨(R u107 Z2230 107),(R (R Z5355 u27 27) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,Z5805,Z2885,Z2885⟩⟩,⟨⟨(R u72 Z403 72),Z4107,(R Z7328 u16 16),(R u72 Z403 72)⟩,⟨(R u93 Z1506 93),Z5054,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2336 45),(R (R Z5452 u27 27) u86 86),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3075 u64 64),Z6226,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4369 u23 23) u26 26) u87 87),(R Z7456 u30 30),(R Z616 u92 92)⟩,⟨(R u43 Z1792 43),(R Z5148 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2552 113),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,Z6638,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R (R Z6923 u16 16) u30 30),(R u1 Z37 1)⟩,⟨Z995,Z4675,(R (R (R Z7793 u30 30) u64 64) u128 128),Z995⟩,⟨Z2063,Z5268,Z2063,Z2063⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z5679 u27 27),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R (R Z7178 u16 16) u92 92),(R u65 Z233 65)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z4979 u26 26) u27 27),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2247 43),Z5385,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,Z5843,Z2958,Z2958⟩⟩,⟨⟨Z466,(R Z4168 u78 78),(R (R Z7356 u16 16) u92 92),Z466⟩,⟨(R u93 Z1601 93),(R Z5078 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2435,(R Z5498 u86 86),Z2435,Z2435⟩,⟨(R u109 Z3139 109),Z6330,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4400 u23 23) u87 87),(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R Z695 u16 16) u30 30)⟩,⟨Z1859,(R (R Z5168 u78 78) u102 102),Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z5581 u23 23) u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3432,(R (R Z6710 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,Z6954,(R u65 Z69 65)⟩,⟨Z1018,(R Z4912 u78 78),(R (R Z7847 u64 64) u128 128),Z1018⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5298,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,Z5758,Z2830,Z2830⟩⟩,⟨⟨Z318,Z3881,Z7279,Z318⟩,⟨Z1343,(R Z5000 u27 27),Z1343,Z1343⟩,⟨Z2294,Z5411,Z2294,Z2294⟩,⟨Z2986,(R Z5994 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R Z507 u78 78),Z4218,(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z507 u78 78)⟩,⟨Z1653,(R (R Z5099 u78 78) u86 86),Z1653,Z1653⟩,⟨(R u49 Z2495 49),(R (R (R Z5520 u23 23) u26 26) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3202,(R (R Z6446 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z810,(R Z4432 u26 26),(R Z7598 u30 30),Z810⟩,⟨Z1888,(R Z5196 u27 27),Z1888,Z1888⟩,⟨Z2653,(R (R Z5609 u26 26) u102 102),Z2653,Z2653⟩,⟨Z3465,(R Z6773 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3759,(R Z7003 u30 30),Z161⟩,⟨(R (R Z1064 u23 23) u29 29),Z4932,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2205,(R (R Z5331 u23 23) u87 87),Z2205,Z2205⟩,⟨Z2856,Z5777,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z4067 u23 23) u87 87),(R Z7307 u16 16),(R u72 Z387 72)⟩,⟨(R Z1411 u92 92),(R Z5032 u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),(R (R (R Z5431 u26 26) u27 27) u86 86),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3016 43),(R Z6134 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4289,Z7408,(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5119 u26 26) u78 78) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5547 u23 23) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,(R Z6552 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4495 u27 27),(R Z7655 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,(R Z5220 u86 86),Z1964,Z1964⟩,⟨Z2674,(R (R Z5630 u26 26) u102 102),Z2674,Z2674⟩,⟨Z3522,Z6803,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z6877 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z972,Z4588,(R Z7776 u30 30),Z972⟩,⟨Z2046,(R Z5242 u26 26),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R (R Z5664 u27 27) u102 102),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z187,Z3818,(R Z7066 u16 16),Z187⟩,⟨Z1219,(R (R (R Z4966 u23 23) u26 26) u87 87),Z1219,Z1219⟩,⟨(R u107 Z2235 107),(R Z5361 u27 27),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2890 u128 128),Z5815,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4118,(R (R Z7333 u16 16) u92 92),(R u1 Z408 1)⟩,⟨(R u93 Z1515 93),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2356 109),(R Z5476 u86 86),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4373 u23 23) u27 27) u87 87),Z7474,(R u45 Z625 45)⟩,⟨(R u107 Z1827 107),(R Z5153 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R (R Z5568 u23 23) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,(R (R Z6650 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z6927 u16 16),(R u1 Z41 1)⟩,⟨Z999,Z4692,(R (R Z7816 u64 64) u128 128),Z999⟩,⟨(R Z2075 u8 8),Z5272,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2787,(R (R Z5685 u27 27) u102 102),Z2787,Z2787⟩⟩,⟨⟨Z247,Z3861,(R Z7183 u16 16),Z247⟩,⟨(R u93 Z1281 93),(R Z4984 u26 26),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2251 43),(R Z5392 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u26 26),Z5858,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4182 u78 78),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z480 u26 26)⟩,⟨Z1608,(R Z5082 u78 78),Z1608,Z1608⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5503 u86 86),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6342,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4407 u23 23) u87 87),Z7552,(R Z746 u16 16)⟩,⟨Z1864,(R Z5176 u78 78),Z1864,Z1864⟩,⟨Z2626,(R (R Z5585 u23 23) u87 87),Z2626,Z2626⟩,⟨Z3437,Z6719,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z6962 u30 30),(R u1 Z89 1)⟩,⟨Z1025,(R Z4916 u78 78),(R (R Z7852 u64 64) u128 128),Z1025⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5306,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2837 u87 87),(R Z5762 u102 102),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z330 72),Z3885,(R (R Z7291 u64 64) u128 128),(R u72 Z330 72)⟩,⟨Z1353,Z5014,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R (R (R Z5418 u23 23) u26 26) u86 86) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,Z6022,Z2990,Z2990⟩⟩,⟨⟨Z512,(R (R Z4258 u23 23) u87 87),(R Z7388 u16 16),Z512⟩,⟨(R Z1672 u92 92),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2506 113),(R (R (R Z5525 u23 23) u27 27) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),(R Z6460 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4451 u26 26),(R Z7603 u30 30),(R u72 Z820 72)⟩,⟨Z1913,Z5203,Z1913,Z1913⟩,⟨Z2661,(R Z5613 u26 26),Z2661,Z2661⟩,⟨Z3491,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z165,Z3763,(R Z7007 u30 30),Z165⟩,⟨(R u93 Z1088 93),Z4936,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u43 Z2214 43),(R (R Z5338 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2864 u64 64),Z5784,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4074 u27 27),(R (R Z7311 u16 16) u30 30),(R u72 Z391 72)⟩,⟨Z1432,Z5040,Z1432,Z1432⟩,⟨(R u109 Z2324 109),(R (R Z5438 u26 26) u86 86),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3035 107),Z6158,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z573,(R (R (R Z4314 u23 23) u86 86) u87 87),Z7419,Z573⟩,⟨Z1753,(R (R Z5123 u26 26) u78 78),Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R (R (R Z5551 u23 23) u87 87) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R (R (R Z6568 u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z906,(R Z4507 u27 27),Z7661,Z906⟩,⟨Z1968,(R (R Z5225 u23 23) u87 87),Z1968,Z1968⟩,⟨Z2678,(R Z5636 u26 26),Z2678,Z2678⟩,⟨Z3547,(R Z6820 u30 30),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z6908 u30 30),(R u65 Z28 65)⟩,⟨Z986,Z4604,(R Z7782 u30 30),Z986⟩,⟨Z2050,(R Z5246 u26 26),Z2050,Z2050⟩,⟨Z2749,(R Z5668 u27 27),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R Z7140 u30 30),(R u1 Z200 1)⟩,⟨(R (R Z1225 u8 8) u23 23),(R (R (R Z4971 u23 23) u87 87) u102 102),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2239 107),Z5375,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2911 49),(R Z5822 u102 102),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z429,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7339 u16 16),Z429⟩,⟨(R u93 Z1546 93),(R Z5067 u78 78),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5482 u86 86) u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6300,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4382 u23 23) u87 87),(R (R Z7485 u64 64) u128 128),(R u109 Z657 109)⟩,⟨Z1840,(R (R Z5157 u78 78) u102 102),Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R (R Z5573 u23 23) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3385,(R (R Z6686 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,Z6933,(R u1 Z45 1)⟩,⟨Z1003,Z4720,(R (R Z7826 u64 64) u128 128),Z1003⟩,⟨Z2083,Z5276,Z2083,Z2083⟩,⟨Z2804,(R Z5701 u27 27),Z2804,Z2804⟩⟩,⟨⟨(R Z268 u8 8),Z3868,(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4988 u26 26),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2271 107),Z5399,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,Z5868,Z2975,Z2975⟩⟩,⟨⟨Z488,(R Z4193 u86 86),(R (R Z7365 u16 16) u30 30),Z488⟩,⟨Z1617,(R Z5086 u78 78),Z1617,Z1617⟩,⟨(R Z2482 u128 128),(R (R (R Z5512 u23 23) u26 26) u87 87),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3179 u64 64),(R Z6364 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4411 u23 23) u87 87),(R (R Z7565 u64 64) u128 128),Z756⟩,⟨Z1876,(R Z5181 u78 78),Z1876,Z1876⟩,⟨Z2645,(R (R (R Z5590 u26 26) u27 27) u102 102),Z2645,Z2645⟩,⟨Z3454,(R Z6732 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z6973 u30 30),(R u65 Z117 65)⟩,⟨Z1034,(R (R Z4923 u23 23) u87 87),Z1034,Z1034⟩,⟨Z2176,Z5310,Z2176,Z2176⟩,⟨Z2841,(R Z5766 u102 102),Z2841,Z2841⟩⟩,⟨⟨(R Z352 u87 87),(R Z4050 u78 78),(R (R Z7297 u16 16) u92 92),(R Z352 u87 87)⟩,⟨(R Z1357 u92 92),Z5019,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2310 45),(R (R (R (R Z5423 u23 23) u86 86) u87 87) u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2994,Z6044,Z2994,Z2994⟩⟩,⟨⟨(R u43 Z530 43),(R Z4263 u26 26),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),(R (R (R Z5529 u23 23) u27 27) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),Z6502,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4474 u27 27),(R (R Z7631 u64 64) u128 128),(R Z826 u78 78)⟩,⟨(R Z1939 u102 102),(R (R (R Z5208 u23 23) u86 86) u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2665,(R Z5619 u26 26),Z2665,Z2665⟩,⟨Z3500,(R Z6784 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3769,(R (R Z7021 u64 64) u128 128),(R u72 Z173 72)⟩,⟨Z1099,(R Z4944 u102 102),Z1099,Z1099⟩,⟨(R u43 Z2222 43),(R Z5343 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,(R Z5789 u102 102),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z395 72),Z4086,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u72 Z395 72)⟩,⟨(R u93 Z1493 93),Z5044,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z5442 u26 26) u86 86),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3044 107),Z6178,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4323 u27 27) u86 86),Z7429,(R Z588 u16 16)⟩,⟨Z1772,(R (R Z5128 u27 27) u78 78),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z5556 u23 23) u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R Z6582 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z924,Z4556,(R (R Z7681 u64 64) u128 128),Z924⟩,⟨Z2012,(R (R Z5229 u23 23) u87 87),Z2012,Z2012⟩,⟨(R u49 Z2682 49),(R Z5641 u26 26),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3557,(R (R Z6839 u30 30) u92 92),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R Z6851 u30 30),(R u1 Z9 1)⟩,⟨(R Z934 u86 86),Z4567,(R (R Z7729 u64 64) u128 128),(R Z934 u86 86)⟩,⟨Z2021,(R (R Z5234 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u113 Z2712 113),(R Z5647 u26 26),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3795,(R (R Z7035 u64 64) u128 128),(R u72 Z179 72)⟩,⟨Z1108,(R Z4957 u86 86),Z1108,Z1108⟩,⟨(R u107 Z2227 107),(R Z5349 u26 26),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,Z5798,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z400 72),Z4100,(R Z7325 u16 16),(R u72 Z400 72)⟩,⟨(R u93 Z1500 93),Z5051,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2333 45),(R (R Z5449 u27 27) u86 86),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3067,Z6214,Z3067,Z3067⟩⟩,⟨⟨Z613,(R Z4350 u86 86),(R (R (R Z7452 u64 64) u92 92) u128 128),Z613⟩,⟨(R Z1782 u102 102),(R (R Z5135 u27 27) u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2549 113),(R (R (R Z5561 u23 23) u87 87) u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R (R Z6626 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R Z6920 u16 16),(R u65 Z34 65)⟩,⟨Z992,(R Z4644 u102 102),(R Z7788 u30 30),Z992⟩,⟨Z2057,(R Z5253 u27 27),Z2057,Z2057⟩,⟨Z2771,(R Z5675 u27 27),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R Z7175 u16 16),(R u65 Z226 65)⟩,⟨(R u72 Z1246 72),(R (R Z4976 u23 23) u87 87),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2244 43),Z5381,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,(R Z5834 u102 102),Z2946,Z2946⟩⟩,⟨⟨Z455,(R Z4156 u78 78),(R Z7348 u16 16),Z455⟩,⟨Z1572,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5494 u86 86),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3119 45),(R Z6316 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4392 u23 23) u87 87) u102 102),Z7507,(R (R Z692 u16 16) u30 30)⟩,⟨Z1853,(R Z5164 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z5578 u23 23) u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3415,(R (R Z6700 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R Z6945 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1008,(R (R Z4908 u26 26) u78 78),(R (R Z7839 u64 64) u128 128),Z1008⟩,⟨(R u72 Z2094 72),(R Z5290 u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2819,Z5754,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3878,(R Z7261 u30 30),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1340,(R (R Z4994 u27 27) u102 102),Z1340,Z1340⟩,⟨(R u107 Z2276 107),Z5408,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2983,Z5984,Z2983,Z2983⟩⟩,⟨⟨Z501,(R Z4206 u27 27),(R (R (R Z7376 u16 16) u64 64) u128 128),Z501⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5095 u78 78) u86 86),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R (R (R Z5517 u23 23) u26 26) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6398 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z776,(R (R Z4420 u23 23) u87 87),(R (R Z7588 u30 30) u92 92),Z776⟩,⟨Z1885,(R Z5192 u78 78),Z1885,Z1885⟩,⟨Z2650,(R (R Z5596 u26 26) u27 27),Z2650,Z2650⟩,⟨Z3462,(R Z6767 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z6997 u92 92),Z141⟩,⟨(R Z1040 u92 92),(R Z4929 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2202,(R (R (R Z5327 u23 23) u26 26) u87 87),Z2202,Z2202⟩,⟨Z2850,Z5772,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z384 72),(R Z4064 u86 86),(R Z7303 u16 16),(R u72 Z384 72)⟩,⟨(R Z1408 u92 92),Z5028,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z5428 u23 23) u86 86) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R (R Z6100 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),(R Z4281 u102 102),(R Z7402 u30 30),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5115 u26 26) u27 27) u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z5544 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3260 u128 128),(R (R Z6534 u30 30) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4484 u27 27) u102 102),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,(R Z5217 u86 86),Z1956,Z1956⟩,⟨Z2671,(R Z5624 u26 26),Z2671,Z2671⟩,⟨Z3517,Z6794,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z6869,(R u65 Z21 65)⟩,⟨(R Z960 u27 27),Z4576,(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z960 u27 27)⟩,⟨Z2041,(R (R Z5239 u26 26) u102 102),Z2041,Z2041⟩,⟨(R u113 Z2719 113),(R Z5651 u26 26),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3811,(R Z7055 u16 16),(R u72 Z184 72)⟩,⟨Z1212,(R Z4963 u86 86),Z1212,Z1212⟩,⟨(R u107 Z2232 107),(R Z5357 u27 27),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2887 u128 128),Z5807,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z404 72),Z4108,(R Z7330 u16 16),(R u72 Z404 72)⟩,⟨(R u93 Z1507 93),Z5055,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2337 45),(R (R Z5453 u27 27) u86 86),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3077 u64 64),(R (R Z6258 u16 16) u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4370 u23 23) u26 26) u87 87),(R Z7457 u30 30),(R Z617 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5149 u78 78) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,Z6642,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z6924 u16 16),(R u1 Z38 1)⟩,⟨Z996,Z4676,(R (R (R Z7795 u30 30) u64 64) u128 128),Z996⟩,⟨Z2066,(R Z5269 u102 102),Z2066,Z2066⟩,⟨(R (R Z2784 u86 86) u102 102),(R (R Z5682 u27 27) u102 102),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R (R Z7179 u16 16) u30 30),(R u65 Z237 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z4981 u26 26),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2248 43),Z5386,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2960,Z5854,Z2960,Z2960⟩⟩,⟨⟨Z470,(R Z4172 u78 78),(R (R Z7357 u16 16) u92 92),Z470⟩,⟨(R u93 Z1602 93),(R Z5079 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2456 u64 64),(R Z5499 u86 86),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6332,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4402 u23 23) u87 87),(R Z7532 u30 30),(R Z696 u30 30)⟩,⟨Z1861,(R (R Z5169 u78 78) u102 102),Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R (R Z5582 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3433,(R (R Z6712 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R (R Z6958 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1019,(R (R Z4913 u78 78) u102 102),(R (R Z7848 u64 64) u128 128),Z1019⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5299,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2834,Z5759,Z2834,Z2834⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3882,(R (R Z7282 u64 64) u128 128),(R (R Z323 u8 8) u23 23)⟩,⟨Z1350,(R Z5001 u27 27),Z1350,Z1350⟩,⟨(R u45 Z2299 45),Z5413,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,Z6002,Z2987,Z2987⟩⟩,⟨⟨(R Z508 u78 78),(R Z4222 u102 102),(R Z7383 u16 16),(R Z508 u78 78)⟩,⟨Z1654,(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),Z1654,Z1654⟩,⟨(R u49 Z2496 49),(R (R (R Z5522 u23 23) u27 27) u87 87),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3205 u128 128),(R (R Z6448 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4445 u26 26),(R Z7599 u30 30),(R u72 Z811 72)⟩,⟨Z1889,Z5198,Z1889,Z1889⟩,⟨Z2654,(R Z5610 u26 26),Z2654,Z2654⟩,⟨Z3467,(R Z6774 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3760,(R Z7004 u30 30),(R Z162 u8 8)⟩,⟨(R Z1065 u23 23),Z4933,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2206,(R (R (R Z5332 u23 23) u87 87) u102 102),Z2206,Z2206⟩,⟨Z2859,Z5778,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4068 u23 23) u87 87),(R Z7308 u16 16),(R u72 Z388 72)⟩,⟨Z1412,(R Z5033 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R (R Z5434 u26 26) u86 86),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),(R Z6136 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4291,(R (R Z7410 u64 64) u128 128),(R u107 Z558 107)⟩,⟨Z1731,(R (R Z5120 u26 26) u78 78),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R (R Z5548 u23 23) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R Z6554 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4496 u27 27),(R Z7656 u30 30),Z883⟩,⟨Z1965,(R Z5221 u86 86),Z1965,Z1965⟩,⟨Z2675,(R (R Z5631 u26 26) u102 102),Z2675,Z2675⟩,⟨Z3524,(R (R Z6805 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R (R Z6880 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z983 u87 87),(R Z4592 u102 102),(R Z7777 u30 30),(R Z983 u87 87)⟩,⟨Z2047,(R Z5243 u26 26),Z2047,Z2047⟩,⟨Z2731,(R Z5665 u27 27),Z2731,Z2731⟩⟩,⟨⟨Z191,Z3821,(R Z7073 u30 30),Z191⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R (R Z4967 u23 23) u27 27) u87 87),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2236 107),(R Z5362 u27 27),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2891 u128 128),Z5816,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R (R Z7334 u16 16) u30 30),(R u1 Z414 1)⟩,⟨(R u93 Z1516 93),(R (R Z5061 u27 27) u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2358 109),(R Z5477 u86 86),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4374 u23 23) u27 27) u87 87),(R (R Z7478 u64 64) u128 128),(R u45 Z627 45)⟩,⟨(R u107 Z1828 107),(R Z5154 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R Z5569 u23 23) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3380,(R (R Z6670 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R Z6928 u16 16),(R u1 Z42 1)⟩,⟨Z1000,Z4696,Z7818,Z1000⟩,⟨Z2080,Z5273,Z2080,Z2080⟩,⟨Z2792,(R (R Z5686 u27 27) u102 102),Z2792,Z2792⟩⟩,⟨⟨Z255,Z3862,(R Z7184 u16 16),Z255⟩,⟨Z1283,(R Z4985 u26 26),Z1283,Z1283⟩,⟨(R u43 Z2252 43),(R Z5393 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2971 u26 26),Z5859,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4188 u78 78),(R (R Z7362 u16 16) u30 30),(R Z482 u26 26)⟩,⟨(R u93 Z1610 93),(R Z5083 u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5504 u86 86),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6346 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4408 u23 23) u87 87),Z7558,(R Z747 u16 16)⟩,⟨Z1866,(R Z5178 u78 78),Z1866,Z1866⟩,⟨Z2628,(R (R Z5586 u23 23) u87 87),Z2628,Z2628⟩,⟨Z3439,Z6724,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,Z6967,(R u1 Z91 1)⟩,⟨Z1027,(R Z4919 u78 78),Z1027,Z1027⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5307,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2838 u87 87),(R Z5763 u102 102),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z331 72),Z3886,(R Z7293 u16 16),(R u72 Z331 72)⟩,⟨(R Z1354 u92 92),Z5015,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2307 45),(R (R (R (R Z5419 u23 23) u27 27) u86 86) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2991,(R (R Z6028 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4260 u23 23) u87 87),(R Z7390 u16 16),(R u43 Z519 43)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R (R (R Z5526 u23 23) u27 27) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,Z6476,Z3209,Z3209⟩⟩,⟨⟨(R u72 Z821 72),(R Z4452 u26 26),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u72 Z821 72)⟩,⟨(R u109 Z1930 109),Z5204,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,(R Z5614 u26 26),Z2662,Z2662⟩,⟨Z3495,Z6779,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3764,(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z166 u8 8)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4938 u23 23) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2217 43),(R (R Z5339 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2865 u64 64),Z5785,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4076 u27 27),(R Z7315 u16 16),(R u72 Z392 72)⟩,⟨Z1433,Z5041,Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R (R Z5439 u26 26) u86 86),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3037 107),(R (R Z6166 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z579,(R (R (R Z4315 u23 23) u86 86) u87 87),(R (R Z7422 u64 64) u128 128),Z579⟩,⟨Z1754,(R (R Z5124 u26 26) u78 78),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R (R Z5553 u23 23) u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R Z6572 u30 30),Z3324,Z3324⟩⟩,⟨⟨(R Z907 u26 26),(R Z4510 u27 27),Z7667,(R Z907 u26 26)⟩,⟨Z1969,(R (R Z5226 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2679,(R Z5638 u26 26),Z2679,Z2679⟩,⟨Z3550,Z6824,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z6916 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z988 u87 87),Z4608,(R Z7783 u30 30),(R Z988 u87 87)⟩,⟨Z2051,(R Z5248 u27 27),Z2051,Z2051⟩,⟨Z2750,(R Z5669 u27 27),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R Z7141 u30 30),(R u1 Z201 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z4972 u23 23) u87 87),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2240 107),Z5376,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2921 113),(R Z5828 u102 102),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4142 u27 27) u78 78),(R Z7341 u16 16),(R u65 Z434 65)⟩,⟨(R u93 Z1549 93),(R Z5068 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5483 u86 86) u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6304,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4384 u23 23) u87 87),(R (R Z7487 u64 64) u128 128),(R u109 Z659 109)⟩,⟨Z1841,(R Z5158 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2579 49),(R (R Z5574 u23 23) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3388,(R (R Z6688 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z6934,(R u65 Z62 65)⟩,⟨Z1004,Z4732,(R (R Z7829 u64 64) u128 128),Z1004⟩,⟨(R u72 Z2084 72),Z5280,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2810 u23 23),(R Z5705 u27 27),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z269 u8 8),Z3873,(R Z7218 u30 30),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),(R Z4989 u26 26),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2272 107),Z5404,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2976,Z5871,Z2976,Z2976⟩⟩,⟨⟨Z489,(R Z4196 u86 86),(R (R Z7366 u16 16) u30 30),Z489⟩,⟨(R Z1623 u87 87),(R (R (R (R Z5088 u23 23) u78 78) u86 86) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2483,(R (R (R (R Z5513 u23 23) u26 26) u87 87) u102 102),Z2483,Z2483⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6366 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z772,(R (R Z4412 u23 23) u87 87),(R Z7568 u92 92),Z772⟩,⟨Z1877,(R Z5182 u78 78),Z1877,Z1877⟩,⟨Z2646,(R (R Z5591 u26 26) u27 27),Z2646,Z2646⟩,⟨Z3455,(R Z6748 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,Z6977,(R u65 Z118 65)⟩,⟨(R Z1036 u92 92),(R Z4924 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2177,Z5311,Z2177,Z2177⟩,⟨Z2843,(R Z5767 u102 102),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z380 72),(R Z4052 u78 78),(R (R Z7298 u16 16) u30 30),(R u72 Z380 72)⟩,⟨(R Z1359 u92 92),Z5020,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2311 45),(R (R (R Z5424 u23 23) u86 86) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2995,Z6052,Z2995,Z2995⟩⟩,⟨⟨(R u107 Z542 107),(R Z4264 u26 26),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z542 107)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),(R (R (R Z5530 u23 23) u27 27) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),Z6506,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4476 u27 27),Z7637,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1949,(R (R Z5209 u26 26) u86 86),Z1949,Z1949⟩,⟨Z2666,(R Z5620 u26 26),Z2666,Z2666⟩,⟨Z3501,Z6786,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3771,Z7023,(R u72 Z174 72)⟩,⟨Z1101,Z4946,Z1101,Z1101⟩,⟨(R u43 Z2223 43),(R (R Z5344 u26 26) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,(R Z5791 u102 102),Z2870,Z2870⟩⟩,⟨⟨(R u72 Z396 72),Z4088,(R Z7320 u16 16),(R u72 Z396 72)⟩,⟨(R u93 Z1494 93),Z5045,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R Z5445 u27 27) u86 86),Z2329,Z2329⟩,⟨(R u107 Z3045 107),(R Z6194 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4324 u27 27) u86 86),Z7430,(R Z590 u16 16)⟩,⟨(R Z1778 u102 102),(R (R Z5129 u27 27) u78 78),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2529 49),(R (R Z5557 u23 23) u87 87),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z6586 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u86 86),(R Z4558 u102 102),(R (R Z7684 u64 64) u128 128),(R Z930 u86 86)⟩,⟨Z2015,(R (R Z5230 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u49 Z2687 49),(R Z5642 u26 26),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3559,(R Z6843 u92 92),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36522 ok36522)
