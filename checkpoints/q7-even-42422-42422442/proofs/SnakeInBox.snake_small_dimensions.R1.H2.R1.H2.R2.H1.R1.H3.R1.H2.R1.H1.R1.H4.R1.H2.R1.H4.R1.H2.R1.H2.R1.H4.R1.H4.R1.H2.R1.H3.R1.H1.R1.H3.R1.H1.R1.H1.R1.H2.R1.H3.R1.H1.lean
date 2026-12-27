import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s10432 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16443580645) (lf 1098981673104474132) (lf 1204357)) (node (lf 57727112241189) (lf 8121147495) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028272) (lf 3506497) (lf 175926223028272) (lf 175926223028272)) (node (lf 8120901717) (lf 138553498501216) (lf 8120901717) (lf 8120901717))) (node (node (lf 112159649513604) (lf 9150666052579048063144) (lf 846773498109362214) (lf 112159649513604)) (node (lf 16040583311) (lf 8389615723) (lf 16040583311) (lf 16040583311)) (node (lf 128107132035271) (lf 3473761) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007643) (lf 102265856147496) (lf 1007643) (lf 1007643))) (node (node (lf 10671546503) (lf 16175194343) (lf 10671546503) (lf 10671546503)) (node (lf 7852040213) (lf 1139548161054703836) (lf 7852040213) (lf 7852040213)) (node (lf 62127843434569) (lf 3506557) (lf 62127843434569) (lf 62127843434569)) (node (lf 6241820749) (lf 113263120072776) (lf 6241820749) (lf 6241820749))) (node (node (lf 156136825372684) (lf 8121131093) (lf 156136825372684) (lf 156136825372684)) (node (lf 35738356244511) (lf 3375389) (lf 35738356244511) (lf 35738356244511)) (node (lf 102762974726248130400632852) (lf 1835104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1827023) (lf 9298113881832055013440) (lf 1827023) (lf 1827023)))) (node (node (node (lf 13221568645) (lf 15906676933) (lf 103366039699506) (lf 13221568645)) (node (lf 57727112224777) (lf 17114783987) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 3391821) (lf 1613893) (lf 1613893)) (node (lf 15101272277) (lf 92369580261406) (lf 15101272277) (lf 15101272277))) (node (node (lf 10671480967) (lf 16175177963) (lf 1098981675117740082) (lf 10671480967)) (node (lf 62126769446953) (lf 16980599027) (lf 62126769446953) (lf 62126769446953)) (node (lf 1663051) (lf 3195235) (lf 1663051) (lf 1663051)) (node (lf 1810587) (lf 7822320299542938452008) (lf 1810587) (lf 1810587))) (node (node (lf 1319049) (lf 17114718415) (lf 1319049) (lf 1319049)) (node (lf 16644571304) (lf 9335178535360133824700) (lf 16644571304) (lf 16644571304)) (node (lf 62128917192781) (lf 3408255) (lf 62128917192781) (lf 62128917192781)) (node (lf 1024093) (lf 123159530176596) (lf 1024093) (lf 1024093))) (node (node (lf 8191210140627843104910) (lf 139104664576213) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 3522845) (lf 12953575611) (lf 12953575611)) (node (lf 9002984002601856041108) (lf 2080894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 12986944728738600517712) (lf 8855365006862502707272) (lf 12986944728738600517712) (lf 12986944728738600517712)))) (node (node (node (lf 13221666949) (lf 16040927463) (lf 16375873652) (lf 13221666949)) (node (lf 1532075) (lf 1693419988264583256) (lf 1532075) (lf 1532075)) (node (lf 117111478853765) (lf 3424597) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101272265) (lf 123155906297886) (lf 15101272265) (lf 15101272265))) (node (node (lf 1220629) (lf 139104127590605) (lf 16376103028) (lf 1220629)) (node (lf 16174686377) (lf 17114816699) (lf 16174686377) (lf 16174686377)) (node (lf 100948774286038799349235726) (lf 3449251) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056395) (lf 123157785346106) (lf 2056395) (lf 2056395))) (node (node (lf 483355) (lf 132507192107241) (lf 483355) (lf 483355)) (node (lf 9224227824150620029098) (lf 115457101795695841518534718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8855446076609906966728) (lf 138549069316126) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 14832804045) (lf 138553498501216) (lf 14832804045) (lf 14832804045))) (node (node (lf 15100813471) (lf 139104664461525) (lf 15100813471) (lf 15100813471)) (node (lf 17114341567) (lf 3309863) (lf 17114341567) (lf 17114341567)) (node (lf 974919) (lf 113263120072776) (lf 974919) (lf 974919)) (node (lf 1013431976714764496) (lf 6125057697579801018376) (lf 1013431976714764496) (lf 1013431976714764496)))) (node (node (node (lf 13490004101) (lf 15503777959) (lf 846774597486788644) (lf 13490004101)) (node (lf 16040419495) (lf 1121531563521933528) (lf 16040419495) (lf 16040419495)) (node (lf 5302198343) (lf 3318163) (lf 5302198343) (lf 5302198343)) (node (lf 2040025) (lf 9371783745845017919518) (lf 2040025) (lf 2040025))) (node (node (lf 1237139) (lf 69826572574799) (lf 1237139) (lf 1237139)) (node (lf 16241811602) (lf 1711436586065756268) (lf 16241811602) (lf 16241811602)) (node (lf 44535523156041) (lf 3375485) (lf 44535523156041) (lf 44535523156041)) (node (lf 1810525) (lf 116561118134336) (lf 1810525) (lf 1810525))) (node (node (lf 12550660251) (lf 9224480056519836713138) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 1148553160883421374) (lf 16980091067) (lf 16980091067)) (node (lf 1990867) (lf 1638472) (lf 1990867) (lf 1990867)) (node (lf 778319) (lf 139654889193596) (lf 778319) (lf 778319))) (node (node (lf 125355601207428) (lf 1135041812513980628) (lf 125355601207428) (lf 125355601207428)) (node (lf 1144019871287689374) (lf 3391803) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1630359) (lf 131955220676686) (lf 1630359) (lf 1630359)) (node (lf 1990885) (lf 846766899831537684) (lf 1990885) (lf 1990885))))) (node (node (node (node (lf 1204363) (lf 15638241477) (lf 12617678868) (lf 1204363)) (node (lf 57727649128487) (lf 16712130803) (lf 57727649128487) (lf 57727649128487)) (node (lf 21475369008) (lf 3522881) (lf 21475369008) (lf 21475369008)) (node (lf 6510288969) (lf 139653010145376) (lf 6510288969) (lf 6510288969))) (node (node (lf 1171471) (lf 8855486620552901755048) (lf 12617826342) (lf 1171471)) (node (lf 1071961176731369638) (lf 8389615675) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 128107668906181) (lf 3490145) (lf 128107668906181) (lf 128107668906181)) (node (lf 104576584825608356753915930) (lf 123156577386536) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1237141) (lf 17114734831) (lf 1237141) (lf 1237141)) (node (lf 1581225) (lf 1139548161054703804) (lf 1581225) (lf 1581225)) (node (lf 62128917192783) (lf 3539325) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389369941) (lf 123158724870216) (lf 8389369941) (lf 8389369941))) (node (node (lf 10551960982613777399830) (lf 8389566549) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 3391773) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003002018649834406084) (lf 1966192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089183) (lf 9298276011418640646208) (lf 2089183) (lf 2089183)))) (node (node (node (lf 10000375941) (lf 16443547845) (lf 130854501482606) (lf 10000375941)) (node (lf 57727649128457) (lf 17114783975) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 3359055) (lf 46734412161093) (lf 46734412161093)) (node (lf 14564368585) (lf 102265185058846) (lf 14564368585) (lf 14564368585))) (node (node (lf 13892837519) (lf 16980484331) (lf 12617924658) (lf 13892837519)) (node (lf 167133284016168) (lf 16980598971) (lf 167133284016168) (lf 167133284016168)) (node (lf 5302231115) (lf 3482023) (lf 5302231115) (lf 5302231115)) (node (lf 2056415) (lf 8265096200508301541416) (lf 2056415) (lf 2056415))) (node (node (lf 972865490509791368) (lf 1974385) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957909018) (lf 1139544861982818492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 62128917192777) (lf 3506559) (lf 62128917192777) (lf 62128917192777)) (node (lf 15101305045) (lf 136353669906516) (lf 15101305045) (lf 15101305045))) (node (node (lf 8191210140627843072142) (lf 139104933028069) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405471) (lf 3359007) (lf 106115691405471) (lf 106115691405471)) (node (lf 974937) (lf 123157785346106) (lf 974937) (lf 974937)) (node (lf 1585320401457348696) (lf 8855365009061525962828) (lf 1585320401457348696) (lf 1585320401457348696)))) (node (node (node (lf 13221798021) (lf 16577798375) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 1062952877965000868) (lf 1693419988264484952) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 125908377247941) (lf 3490133) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711950553) (lf 136350046027806) (lf 16711950553) (lf 16711950553))) (node (node (lf 696341) (lf 16980484325) (lf 696341) (lf 696341)) (node (lf 16174817457) (lf 16846315707) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465358) (lf 3473785) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663131) (lf 136351925076026) (lf 1663131) (lf 1663131))) (node (node (lf 3959676955) (lf 1085498367919587504) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 1148555360443678942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1080987069898670284) (lf 138549740404776) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980353237) (lf 139653010145376) (lf 16980353237) (lf 16980353237))) (node (node (lf 15101075617) (lf 1135043461982863588) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 3195179) (lf 12819325087) (lf 12819325087)) (node (lf 974871) (lf 131954818023496) (lf 974871) (lf 974871)) (node (lf 1013431976714764448) (lf 6493992579054663139336) (lf 1013431976714764448) (lf 1013431976714764448)))) (node (node (node (lf 2885804043) (lf 1908841) (lf 1098981674178215972) (lf 2885804043)) (node (lf 16040583339) (lf 2056315) (lf 16040583339) (lf 16040583339)) (node (lf 13490512007) (lf 3375457) (lf 13490512007) (lf 13490512007)) (node (lf 1007709) (lf 9150539910550412492830) (lf 1007709) (lf 1007709))) (node (node (lf 1302679) (lf 140203907735787) (lf 1302679) (lf 1302679)) (node (lf 3422855189) (lf 1711436586065756252) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412365) (lf 3391869) (lf 53331750412365) (lf 53331750412365)) (node (lf 6510321749) (lf 123158187999296) (lf 6510321749) (lf 6510321749))) (node (node (lf 12550627475) (lf 2007157) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 9408965512754617893054) (lf 16980123837) (lf 16980123837)) (node (lf 1728659) (lf 1671244) (lf 1728659) (lf 1728659)) (node (lf 1040479) (lf 9150539925943575281722) (lf 1040479) (lf 1040479))) (node (node (lf 1324114368224616454) (lf 1135043461982748884) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1581121) (lf 3375425) (lf 1581121) (lf 1581121)) (node (lf 9076798002143725928598) (lf 136353669906516) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 133056612319460) (lf 846767999343181844) (lf 133056612319460) (lf 133056612319460))))) (node (node (node (node (lf 80273610948740) (lf 15638241445) (lf 114359142055956) (lf 80273610948740)) (node (lf 57727112241161) (lf 17114800375) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575585) (lf 3547567) (lf 12953575585) (lf 12953575585)) (node (lf 8120967257) (lf 139654083887216) (lf 8120967257) (lf 8120967257))) (node (node (lf 1215988393071165446) (lf 9224444023324234301610) (lf 12617859114) (lf 1215988393071165446)) (node (lf 1071961176731369614) (lf 8523833403) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128107668971721) (lf 3514795) (lf 128107668971721) (lf 128107668971721)) (node (lf 1810635) (lf 136350717116456) (lf 1810635) (lf 1810635))) (node (node (lf 1319063) (lf 17114718443) (lf 1319063) (lf 1319063)) (node (lf 2040001) (lf 1139548161054572732) (lf 2040001) (lf 2040001)) (node (lf 53331750395977) (lf 3359103) (lf 53331750395977) (lf 53331750395977)) (node (lf 761941) (lf 136352864600136) (lf 761941) (lf 761941))) (node (node (lf 10551960982613777399822) (lf 139104933028083) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 3440925) (lf 69823350956063) (lf 69823350956063)) (node (lf 8117540287063797563540) (lf 2031736) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1826975) (lf 7600977402648716738632) (lf 1826975) (lf 1826975)))) (node (node (node (lf 13221601413) (lf 16443547813) (lf 134153036365940) (lf 13221601413)) (node (lf 1400875) (lf 2039929) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 3457359) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711885013) (lf 105563719991326) (lf 16711885013) (lf 16711885013))) (node (node (lf 12013707411) (lf 16175177957) (lf 12752224318) (lf 12013707411)) (node (lf 1581233) (lf 17114816755) (lf 1581233) (lf 1581233)) (node (lf 15772262603) (lf 3408249) (lf 15772262603) (lf 15772262603)) (node (lf 1826971) (lf 8855392010868080934952) (lf 1826971) (lf 1826971))) (node (node (lf 1269787) (lf 62129856716849) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 14093884496544902529118) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 132506252353741) (lf 1294366) (lf 132506252353741) (lf 132506252353741)) (node (lf 15101305037) (lf 138552693194836) (lf 15101305037) (lf 15101305037))) (node (node (lf 8191210140077751713934) (lf 139104933028053) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 3408159) (lf 140200686117051) (lf 140200686117051)) (node (lf 729111) (lf 138550948364346) (lf 729111) (lf 729111)) (node (lf 1585320401457348688) (lf 9372081032898448162936) (lf 1585320401457348688) (lf 1585320401457348688)))) (node (node (node (lf 7231862348606289805445) (lf 15638257863) (lf 846768000416923684) (lf 7231862348606289805445)) (node (lf 1062946280492531852) (lf 1693419988130267224) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1026932878649892996) (lf 3539285) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1843417) (lf 138549069316126) (lf 1843417) (lf 1843417))) (node (node (lf 14295408787) (lf 16980484301) (lf 14295408787) (lf 14295408787)) (node (lf 12483715218) (lf 16846250171) (lf 12483715218) (lf 12483715218)) (node (lf 100949364644900102929432590) (lf 3506553) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056347) (lf 138550948364346) (lf 2056347) (lf 2056347))) (node (node (lf 10671579283) (lf 16443662515) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 1148555360443547838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 696403) (lf 1523770) (lf 696403) (lf 696403)) (node (lf 16980353229) (lf 138555109113976) (lf 16980353229) (lf 16980353229))) (node (node (lf 123158188531870) (lf 1135043461982863572) (lf 123158188531870) (lf 123158188531870)) (node (lf 17114325179) (lf 3211569) (lf 17114325179) (lf 17114325179)) (node (lf 2023641) (lf 113263388508236) (lf 2023641) (lf 2023641)) (node (lf 876647) (lf 6494001586253917896712) (lf 876647) (lf 876647)))) (node (node (node (lf 9597722763) (lf 66528037642313) (lf 12617809956) (lf 9597722763)) (node (lf 16040583335) (lf 8523849851) (lf 16040583335) (lf 16040583335)) (node (lf 99135754527527676485877828) (lf 3408225) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1007691) (lf 9298113863140357341214) (lf 1007691) (lf 1007691))) (node (node (lf 1237127) (lf 16175194347) (lf 1237127) (lf 1237127)) (node (lf 7852154917) (lf 1711436586065690716) (lf 7852154917) (lf 7852154917)) (node (lf 62127843434573) (lf 3416479) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389402717) (lf 138551351017536) (lf 8389402717) (lf 8389402717))) (node (node (lf 12550627467) (lf 68727597867093) (lf 12550627467) (lf 12550627467)) (node (lf 138551351550138) (lf 3211535) (lf 138551351550138) (lf 138551351550138)) (node (lf 1744981) (lf 1687630) (lf 1744981) (lf 1744981)) (node (lf 778271) (lf 9372062984415078187066) (lf 778271) (lf 778271))) (node (node (lf 126455112851590) (lf 2023543) (lf 126455112851590) (lf 126455112851590)) (node (lf 175926223028272) (lf 3408193) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510288981) (lf 131956428636256) (lf 6510288981) (lf 6510288981)) (node (lf 7315726437) (lf 846774596413046804) (lf 7315726437) (lf 7315726437))))) (node (node (node (node (lf 10000343173) (lf 16443613413) (lf 103365100175396) (lf 10000343173)) (node (lf 57727649128485) (lf 16712130791) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194305052832) (lf 3457353) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8120901705) (lf 138555109113976) (lf 8120901705) (lf 8120901705))) (node (node (lf 10671480971) (lf 68727060930637) (lf 12617908272) (lf 10671480971)) (node (lf 1450033) (lf 17114833147) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 3539297) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056413) (lf 139649252048936) (lf 2056413) (lf 2056413))) (node (node (lf 1319061) (lf 17114718439) (lf 1319061) (lf 1319061)) (node (lf 2039977) (lf 1139548160517701820) (lf 2039977) (lf 2039977)) (node (lf 62127843418185) (lf 3383707) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389369933) (lf 136353133035596) (lf 8389369933) (lf 8389369933))) (node (node (lf 8191210140627843104918) (lf 136905641320661) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705567) (lf 3490077) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003002018649834406036) (lf 2064508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1843297) (lf 8855355999663247949896) (lf 1843297) (lf 1843297)))) (node (node (node (lf 11074183301) (lf 15369543845) (lf 1540256) (lf 11074183301)) (node (lf 163834346430474) (lf 1693419988264583272) (lf 163834346430474) (lf 163834346430474)) (node (lf 125908377215173) (lf 3391829) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777877) (lf 116558836432926) (lf 1777877) (lf 1777877))) (node (node (lf 7748434236364146507923) (lf 16980517101) (lf 1044949475376562256) (lf 7748434236364146507923)) (node (lf 1974449) (lf 17114816747) (lf 1974449) (lf 1974449)) (node (lf 100344827939109294114947140) (lf 3424633) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056403) (lf 105565599039546) (lf 2056403) (lf 2056403))) (node (node (lf 253979) (lf 62129722695729) (lf 253979) (lf 253979)) (node (lf 7010609527555859234970) (lf 14093884496544902398014) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 132506252353737) (lf 136350046027806) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980386013) (lf 136354475212896) (lf 16980386013) (lf 16980386013))) (node (node (lf 12953329823) (lf 136905641205973) (lf 12953329823) (lf 12953329823)) (node (lf 12953575583) (lf 3490079) (lf 12953575583) (lf 12953575583)) (node (lf 680007) (lf 112163608428616) (lf 680007) (lf 680007)) (node (lf 1585320401457315920) (lf 846758102933078024) (lf 1585320401457315920) (lf 1585320401457315920)))) (node (node (node (lf 2617368583) (lf 16577781927) (lf 96768029491236) (lf 2617368583)) (node (lf 16040583345) (lf 16712114409) (lf 16040583345) (lf 16040583345)) (node (lf 1630279) (lf 3359067) (lf 1630279) (lf 1630279)) (node (lf 1777865) (lf 139648580960286) (lf 1777865) (lf 1777865))) (node (node (lf 14295408773) (lf 1957999) (lf 14295408773) (lf 14295408773)) (node (lf 16241868979) (lf 2072701) (lf 16241868979) (lf 16241868979)) (node (lf 8781650092016033906830) (lf 3219847) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224371956932425629850) (lf 139650460008506) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10671579275) (lf 16577880243) (lf 10671579275) (lf 10671579275)) (node (lf 12953559227) (lf 1148555359906676926) (lf 12953559227) (lf 12953559227)) (node (lf 1745107) (lf 1572928) (lf 1745107) (lf 1745107)) (node (lf 794719) (lf 139654620758136) (lf 794719) (lf 794719))) (node (node (lf 15369314469) (lf 1117027414004498644) (lf 15369314469) (lf 15369314469)) (node (lf 17114325151) (lf 3359035) (lf 17114325151) (lf 17114325151)) (node (lf 2023623) (lf 131955086458956) (lf 2023623) (lf 2023623)) (node (lf 1594336947366314084) (lf 12617629710) (lf 1594336947366314084) (lf 1594336947366314084)))) (node (node (node (lf 1155085) (lf 66528037642281) (lf 114360215797796) (lf 1155085)) (node (lf 16040386703) (lf 8389615731) (lf 16040386703) (lf 16040386703)) (node (lf 128106595147973) (lf 3440993) (lf 128106595147973) (lf 128106595147973)) (node (lf 614427) (lf 9298275992726942973982) (lf 614427) (lf 614427))) (node (node (lf 10671546515) (lf 140203907735783) (lf 10671546515) (lf 10671546515)) (node (lf 7852154901) (lf 1711436585663037532) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 3441021) (lf 53331750412361) (lf 53331750412361)) (node (lf 794717) (lf 139650862661696) (lf 794717) (lf 794717))) (node (node (lf 156136825372692) (lf 8389599349) (lf 156136825372692) (lf 156136825372692)) (node (lf 1564735) (lf 3293455) (lf 1564735) (lf 1564735)) (node (lf 102762089264516544363790356) (lf 1736788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1843423) (lf 9150539929242110165056) (lf 1843423) (lf 1843423))) (node (node (lf 1384489) (lf 8523817079) (lf 1384489) (lf 1384489)) (node (lf 21475369022) (lf 3440961) (lf 21475369022) (lf 21475369022)) (node (lf 5973385289) (lf 136354475212896) (lf 5973385289) (lf 5973385289)) (node (lf 15906709733) (lf 1044938477575929876) (lf 15906709733) (lf 15906709733))))))
set_option maxRecDepth 524288 in
private def p10432 : Prog := (q (q (ReplayFast.packedGroup 6 0x24e04c8092859b0604166445d80661172241c1810905132604880ce898f016c05c44c581de01aa261c0d7098512f611782c2842b089c15182bc824b097c2504121824a04840bd4213842a084c0bd4409840212f2203c4070819057e13f83688217042c0af437789560dda203c409017a101a261c0e90983024406944a9837e12a225cc1bf0972077221fc43f091912fe0e284b9086912f60ff82c289770a7422844b9863a0b8c25441e984860b620ddc1bb03d112de131823e896b09fc14844b381e20b52258c04f00c512be15882da86530b8c2298328892b0d0405a81ec834704ac0d1402780da00160138029000911d61538321850a0b4a186c30d06410996123824504c9117623a8154889b090c16d438781ee0dee15882d4868f05cc14842cd891a098423a419d833a0b321a2c05900d90cf613f81da866f096c24a412d825a06da0f0c19303c10cc622e81ea865f0a740ed41b3836604da194c491057509ee07b848684eb09ec0fc8274863304ac09842eb839208fa097c37b02c10456097819d057900460088114801300c42364007800e00240b24113822611aa172c03102d10b3e0e282e483df06f422641d783ae0baa0eec1d7068901960ee806482c3075c0f7413183b204c20aac15502c107b60eb81ec83b7076c16742cd83b60b32168c1db05a104d60ec81348267076409941f7866e07da18bc331065d0c2619e830883470d1c0d142f7868e0bda16fc31905bd07de19481f683470c5c0d1406383ba018a0f4c1d703d104360c581d102190bbe01d806683e7078c1c3415b83c60bba017c15b005d07c60ef81f283c3077c0f8416582ae05920b4c15702d104de0f0813685b7078c16d42d383c60b4a16bc1e305ad01ae0f2806a80cf0794033406983ca01a216ac1e305a90b660f182d8890f0a9c243425985120962036c1e500d911461318450895b072423444a384c6128a228c15503921142255c313068105360ef814c8953013c02f44a7850a1112252c29d03920aea228c2bb00661142222c1e305621112251c1c905c907ae0eb81ea89430a8c220437183be01c41b8433b84fe0a740e4825f05220cb419e833b05751256018816281fb125407e4305864e11a4174c30505d1053e0e7814e893f077c1c3446383c6118a24ec37b0525126e0f1828508c512660df82a5088f01440738233888e05b40b5823282bf05540af449783ca073c0ca807103e5125617182fc8603063418044938066017a172c03305c9059e0ab81d302cd0c9607280fe86270c94189430b868e0c2a237c1df00e211ba245c1e3091512460d0819b00bd123e05f805e8603055c180448d82aa06040198261038a0582086c157021908660ab821888bf075c22f83448917090c16b448983aa0b02243c1e3050a0b52180c26d06010de60ee83788903120419d423383b608ca23ac475052111560ed8454890b097c22044838066071413082e489030cf4196444f84be113a173c2e7064a0d0223fc2a308fb097c15d42338466018a21bc1e3086d11ee0aa825d02c111e6018805e88ef063c2364475861e0cb2233c27f089111060eb8185037a110217cc33d05f10cae122819185120a2c0fd4167831e059a0a7c1df029e06440f84303860a0c0a186c32b061910de15382d486e7097c1484345830a06fc0f541cd843a0a4a0a6c1cd029a07c2191c05f06e60d12075c1e501d610da180c1d302cd0bae17d8301068e0c94175832308ce018a183c157060d11ce0da82c485070a1c14181fa86f30de4031447183ca11be079837084b30564156825888db055c0e8816682c7055c0b3410d821a058a235c15702c502d61928322805b00b405a446980a2017a111c1e301ee090c16c4211842207fc111446782da07aa133c26704de1196122824703f5118e12182d285cb0554172423f85460aea11dc23b047e07ea223c1db088d0d160ed8344888f07ac18d8347068b0bac1a2844685db0724176445783be115a230c43508bf03fc19183250601117618d845b868e0d1222cc03308950bb607282ec889f017c22782e688af06340e581f288ab0b3c1a2834705f603fa221c1df0885114e19e833a88a30cfc1888160889f0c941a082ba889b0aec21c843486230cc4188444b838a05540be8161087e10d2224c1db053a0ddc167833b067a0d22176c1db053a0ddc19d833d05da0d24223c06302e60b3a222c0f505a9110e0c9838685cb0584188833105ca017a220c2bb03d610e621c833a84cb099413581fa85c70cf41714387839e07ca1bdc323064a0cd21bcc0ff05d60d1c17d4377853a0aea1bac2eb06e70d1c1704371807610da10cc1d1021a059210bc219042e05ea1b7c20b04e50c1e0e581668597095405c4251831605ea111c2510445017602e805b00090b0e16181a7059501e6009820f00f10bce19b82f280f7005c03d4147868e0baa09ec209058104e609e8307028e04e41bc413d860e0dcc09e837086670dec1318386860f0dd41bb814106dd0ad6199832b060d048e0ef819303e5047e091811f02f50ace15a82b303f5015e02b8004887f0c74187c33d061d10f6188833105c910ee1718439867a0c721a5c2ab0122036406942ef85620b5a119c2cf05de0c941a540d180a2032a067c0d1036a033a115c22b046607ea21bc05900cd10d60eb817d037607aa219c02d0171) (q (ReplayFast.packedGroup 6 0x84c0178263010e00cc0bf84010786001413c8201017a031c00c809f06be021c01983a307f60fbc04283fe866f01c41a64213834e084c137820501be05c40da829b008e0b6617782bb871e021c1c8426f854e0ac407d80dd055a02dc137818d034e11ac0b182bb041e011c203426f84de0aee06f82ad08ca02f2033c03b00e2019a14bc2b106a9084e0238122841b072414d81a705c6114c02f83370575070e23282d882e30ac4119407980f208340b840bb852e084c0e180ba85e3011c0b24205854e0d9a0fdc2b1054e071a0e1c20503f506ce14282f0822707440894177838612da0a5c183029504de124803b01ee00ac09b806d02ee06ca1e6c48507950196027806486eb00c412d823f839212b41748343047d064e0778220829b064c0a64223850a088a0bfc17f094508b60e9846a845308b411442f183260a6211cc2f502d60cba045c1430472022a16fc0f50461067613f819682f301cc078817880c7013c254837500c504ce01d819d0096001203dc01700f6009416f82f08203013c0df8100811704cc04543b581b20b121c3c285070d073602781cc85cf0b9c252439f84da0e721a2c1470961076e17082e308b60c740ed816b03d50b2e01d80f306890a3e02d82ca84cb072423f41b184ca11d20bcc285051e048a09bc0f700560b6c0d881b5026e05e4036439d8996011c13b439b873a0e7c131839a873b097c130839c86670ccc130835e807300e41f1826307bd0eb6072804f053a11541bcc17306f1094612e82eb09560942198c1c50925034615180d083ff0164079834a826704cc18d40bf830a0cc40ff40bd850a0b6205dc0bb07f2106c05f8418817702ec1fe80bd080102ee06080bb08510eae03980888633107420180bb085509ce21d84ac833b00ec03784c48097063c01b804a82670c2c22d8132831707241718453095a08fc018831880d7063c0e8806b08d905c613c818b04e504be057812f04a504d60e982a7058104ce09a813302e206721d4c16b089108560df81ea822709bc0c68112824f0854093424581e2122a085c17f021507360de81cc833706f412282f480a7014c22d8147054a066a1ccc0f5095d0dbe0de847e859308d4164433d84be09841e641f7887e10d20ebc25b0969065e22a833d01fd058606c84c88203075c080414b82960582049c1f70125001e0cb8037000d0d1e23c8162867b0bf41718490842b039410a432b809e0de218cc25b04ed0a3e0d382d4840f0c7417184a882230824103846a802b0974250400f8386097411f400b851e03fa003c111000e002c007801484a3070c128430781ba103217ac1bd03d50bb60a28103049e08ea147c28f06f1071e07d81c685af03841da416582ca0dbc0b141c781ba103a08ac1c702290b1e0488094851f0bfc0b6828e857f02a408142b984c2060402782ce856b038407f429582760c6208dc30301fd00f601e811a851f0c5c1a3427783120c1a10bc0e507a506e6138816280fb085c03e411b823606e2073c3b101ce0f4a128c18108f5028e04880a2848b10e411f4229845207ea00ec0df0039012e003804a8483120411d421581c20eda093c127042a0e6211ec227028900e612f826107c100be01c802e842b038410a423b851e05ac14a423381c20d52118c2a705aa11740ba813c83830a2405c411d852a0ad408e410b8382042a10ac0e3072d07be0e38214810f098c0f74083810e020a115c04f05d9088601d849e81d700ec07541538312054a105c195082507860e781e083ff0a94071833c83e706040d641f1806612fa0e6c29d01ca08ca0ddc073099503ae03780ea8373055c12841ad8946068422841ab81e200720cdc0e703b605cc031418b831a05920a9c1cb02c9051615c819b057d04e60ca81f2825f090411e81fa825706b40d584c0824f0394071838a81570724151844681270bd4055408b82fa06ea044c19503e1020e04183e7027e0faa043c1490286052c1f24083827605141f44081831a074c136846a809307fc1038298803b036c21b828b05120a9c16b8487018608841228231048609240c581cf010200740248151027210ba024c17702ea0122040c20904160b0a00ec0db0316073c15382d70492090c1228231090e10dc144828b018608840bb8175003a01260a98126803b020415380db05ae090c05681070316073c0dc8487086e0734115809304fa030c024801d01060eac1d4812f0759020e0c0812a8103036c0568487086e0734061822b01260e94041841701021082041c0870106105200ec01d010e020c04583f0803b0074044808107e9007600e83f28443102411d822084570a2c144827704560b0a13bc20d04ed07360e981cc8463075411882c6848b10dc153832a81270a9c16b824501b610dc1458289054e0b5c0c8822b058608340568092893f01bc033449d808e041a009c1bf0025104e039849e8443102411041cd81b6062a09ec1d304e204f4235401d810a104a009c185043e12740f5400d801a0074010400f801e004c0b2412f830a052c09781cc899706240e581f08433081c139418b886e0a9c144828b04560b1a035c27304160592034c1a70352034a02bc18b0431002e005800d02c9010601f806b00d2010402b445d85aa0cae19582d6820b0414207403f80aa00fc033444b84c6112a095c26108b9026609d812b0265) (ReplayFast.packedGroup 6 0x97c0e4805f017a0ba417e832d06860bb203ac23b049e0512023c1cb008d019600b836480c703d404880d480a7083c16340438392013c072822b053a096c13b8031064500fe0c183c4806b03dc1184029816e117200bc017007e00a41a68035073e0d9a01ac035075a0da201ac28501120b4c133839c802f00a4029801706be018c1a683010062010c07280348087010c1b4406380860c040188391042e0f4c0278379032d010e040830104da06340ab81e3050a11d409a8299018e010c08f821080a700a40318053069a01e4032400984b60022029c34d07a201e40294063802e00a407d807506be0d341b0806300cb0da40e6836680c7022414281bf033203ec1b1836700c60d6c03282db0732037c06e83550202102c0de824d03d901960df8267049211b40868031040e019203cc243037101960f6814b02860f02031c1bf00f1015e06784c701a5014e1d683d2808b11941cc40358952018c171816d01a100a60148497012e00a2016c07108ad00a600b802d005200d41b0835f060200c40468354806b00a4016836106aa021c1b3402983fe005c1af836106ce0b2c011807b005203cc01d81bf031a055c0f2804506ba0d6c01a808b046e02bc063807d014501160e881130596008c03d803b031a055c02c81e5000a02641ae805702f60d6408b813f011d00b600b802d06be0da40228064805b014c01f836906c2022414280f705b6088c1aa818d06c60d9c0ae826706b6044c236802d04b21192029c38706d100d60df8363029207b418e82e30612114c0298366800b00d401b8004811f06fc0f6831b011e0c7204cc28705060acc096408f8616023c098408b8276022c04c408f82ae067c094820d036d023607181bf054a076c2344087853a06fc07181bd03b608e40438348809b06a4026834681170c340f64079829207b418e82e30612114c0294065854e0a140f28157031a09b41808081027a0a64008803b023d014e11e825b044e0af408a849102120b92024c05706ea0432022c26d054e070a01fc01706bd00ae22d832e802f005c1b2402583b2068a00dc1a908e5005e0158049011e005c0a6834d009e03940228367029e0d6c05d8358802f023c024802b002e009400d81f1004a039402781c501f600cc19882e1028e0bdc22d80f9076212c403282a502e6008c06682d1011a08dc03c80528037023c00b802b009200fc01280e50116006a01fc025007e039402283d0804b009409384610721009604d83950722009412d845881370adc0f7408b84b60092024c04903fe125c04540498092025e0388471038d014e07e846880570d8c04b80170056125c04d835506d2014419880530699026e24b83690556073c1a680e50036096c1da402b8056022e1b08435063a0b8c0d683548057005c01581fb06c100ae165802300560da41b0808b06b9025e1b3808f012e0d540718044812f0d9c024808f08de0d340728044811f005c1b4407b80560b2a024c1d506c101160e28263075212ea020c37702a900fe0e681f2802f005c1b2402581b212f200cc03f0081005e00b80fb0032126a00bc01706c5006e02780a4802f05f42538017038a0d5401980e0802f03ec00c8017050a066402481cf03c2110c16981e3036211940d982c102b2031c02281210421005e253828501f60064169816501ba026c050809d012e109c21183f7084a02a400b801b00f600940fa82dd05e6023a024c0490401029619880a5059d08060e7826b058105f61b1836102fa07ee0f8834c82fb05f41b041d583aa0d9a0d6c051066105f613d817d038a07ac1938303018e0afc0d6835283e707c41e841ef87220e540eac0330895070e11a848881c30384027805f05c60bf407f408785f2021a0b8c0ef02e106f618d831d05ee0b8c043c453010d06e6044832082ff03640bf40d1863a0852043c051010e03420dac1d3055209a41624041800a01020d7c1dd0761014e02982e0832b091c145839882ff0aac0ea82c882e308840d4804682cb0a1404482d482bb06f40f781490929044614280890965035615880d4821706fc18284348197074c0dc40bd83920ca205dc033066210f408540b7855a0abc0c881c2814b0b840b68344813f090417540898032031410282970032027c0d383ab055a0a9c0528089005d02961e4803304a20f3a04fc2050032031414d848506c902260e48031095a0ba41a1847f079d006600c8356810b04441298203040211aa03cc0a70149009e01b8035004d011e038808880330a9c15880fb01ba07ec00c804705620ab405b8085054e069c0638079063102160cc8285055a0abc0d781e30532011405d4019840a0a9c15880fb01ba00640ae82630179006604281fb0032081415382b1055a0a6c0d3809e817b09d4218409f808e03fc01782fb05fa0f6c17b82e308a6014406580878392123c17540858032081414d80ff05fa114c0e4847c805f063c0b2401981be081415382ad036a0a6c0d38171052e006401782ef0726097c22081f3047e0e441c78031032a0592017c019040a0a5c14d802f010a021c04f8033047d027e1e683c8810f097c13183ca810b0a9c15681a7031e0bc2017c171066d0066137820501be05c40da829b034e006409182d8803309bc1af82970536081415382b101f6037415680b701be09bc0b8833700a20aec01d81b500da))) (q (q (ReplayFast.packedGroup 6 0x130c14780ce800b0d9c0048125000a03140134009802e0e2c002c355018a002409280ab0052001400683d6800b00141e3400986aa00a4010818f030a00241b34021805604441d983d50052063c024803f0013066c0048020805b005c24c8392805703141eb80c5004e12641d9402986be03140f8801703ee0d3a013c0170725006624c834c802f005c00c80eb06a9009610f825f013d0066037803b032606a4012835f009603bc00c40258066042a010c27305e900360598243048a03c40f48029034e003200dc01b001e05e400b401b802e036c00b81bb04ea01cc19984108023086c097400f83ce001a006c1750109002e078801a800f003c062800d06be002c00382b9079d0036007800b000e0044073800d01b6008a006c3cf01ce0f4c00683d08023003c003800b00220082011c105085900861e980d7009e0f3c074809100d2033c00f803107a2072414e844e803f063c00f40118556074c0c780d70021007e03d8162801f003c005c00b0416005a005c0170016031400381bb06be013c00f848307a9007e027801e8017005c062801700e6001c02781bb06be09d4019800b090610341f680d7047e0f7200fc26305ce0cc200bc00106ad001e003807906c1004604880e902c20d2c095805703f2095c134817f02c608b401b803d00210056241835e800f001c00780c5001e0e440c981a900aa01741af83d307a207240198041079d003e00083ba800f005c00380c502e20e541c9838b04ca0d04189848d03760d7a005c26304c20fb2003c017002a01c40058007003e00b400780df00ce06a4091400f80020ebc00783b8803f00041de400b8002011c01c800a802f005c05680e901ae006e0398106802f11bc00ac0010719003e25d817702d600ac19c400d84be0724233400780020efa002c15d06c5000e00d834a80030004001800d0042001403e808101be001c093400d8002008402f8003064e0c0c18f8317063a114c0328185000a01f408180df024e0b5c0448373001e09f4226836280070004010805f064e0c0c18e830f00ca001407f80df024e1234003802100be0c74229800500ca0e2c1b783948003008402f83270606000c19280030002008402f804300620c7c18b8065030a02041af818f02ce032c12d8269052209f402283688003008402f800300020d8c00b831d05c606fc0278061003e010c018800d064e0c0c18f831708a6019403e80810206037c1af80a7031e003c1ec802903f201dc1638219041205a2007c25f00e9000600680b10496008400180430062017c18e82e3037e01fc18f831700ca061400b800f088a05d413e829104b60cf4026806300020702007c0650042017c193830302060c7418f831708a606141ec848506e6097c150829f0502051411d81fd0125000e010805f064e0c0c18f8317063a0c3c1718065037e061400280ff01be000c25a825b091a0cec1c78395031e01341a5400380ca008402f83270606001407f80df063a0c3c0018397091a001e118835e8007008402f8327060601940028103014e03fc06f800d063e0c5c18e82e3037e06140038017072e11140ba827d05120a4412d839b009a018c05c843302d211b4000815b00520924087820f0106054420280c1083d0006121800305120654044809104520002006c017010d0016006802100ca06140df80bf000a003c032833b06d9003e02f8065063e0c5c18e82e3037e061413f803b00fa0b3425a80df06be096c0c781d3004d0016007805f063e0c5c032818500ca09fc25a825b059a00141af400f80ca0614032833b06cd00360108369001a017c18e830f00ca123401a835e801b0da407b8137001a017c18e82e306360c2c0df803b00ca0d541b3835d00a2005400782a309420d7c1ad825b031e0094026816f00da008c14a4027809a009c0b1400d86d207fc00b8445051209f40ba82cb00b2017c1938303063e0c5c032818500c610cc148825b066605a4035800d01e6040c05380290412014a002c2cb031e074c00281628043001c1b0400180020a24017806b034a0084112809500ee0642043c0fb0191003e02f831d05c606fc234803100ca114c00784a106be096c23b4079892e0d32020c18104ba0102005c27501ba10c2003c007001602041af400b80ca001c1af82cd00160cdc09c815e8017005c003833304ea03ec03c807100160c1a03cc00700ca0d7c0e2848d09060c440d0833f08fa0d42005c00700ca0dc406f835f091a046c18a400780ca001c03c804f0466002c12d839c80f3011c1a64007800e01e40434007800e0b7c1b44087869a07fc00340818572019203ec45f00c9017e0ee8064802f0a3400b405d80de04ca021c4b900c9001e265800700f2010c02f403d807a0172003c00707b2010e0388007008501ee12a802e800f0194003808903960624146846305120bc203cc0e500ca067407f80790655001e1b1800706cd01e601882ff02da09dc18b81d6800f001c0388043869a010c1b44007800e0d9a02fc0710729001e038800703160bf415a834c800f0d54032828d00e201ec003803100bd001e0e5800703be09dc017828904aa00f403c407b80ca0a3403881cb00be00c40a98277005e042412d828900ca0e64124835900f604641ae405f80be0d3203dc35906ba08740c381410239017e027805e80f30174031405f80ca) (ReplayFast.packedGroup 3 0x1e062800b001200341eb802d000d003600183b280130024001800b0416003400380db045e0b0c12d8029037e06140da827103d60c7c18b8011047500360068017000d0036006800f0032001a007c383070a057c009400d876e007c006827f05260614003400d866a02d40d7400b835600260568009001e002400d800a801300340888009000d003600480070012000c1c08089048a003200fc21f06c500361b5837d004a0dfa004c005000703a4006800305560022001c0e9001a035c001400d801a001c01480d701d202440678069015a031424e801e801b035c07682b10122130c067805b03820dea004c0d70122)) (q (ReplayFast.packedGroup 1 0x1c00283a100a2002c0dd8014800b030c0018007000a036c00483a2801703141d240098742005c1c48499004600741d34005800e000c00280c30745) (ReplayFast.packedGroup 0 0x41ab80c30006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10432 : (runProg 5 (evenMask 217) (s10432,get4 s10432 0) p10432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h72 h76 h78 h87 h90 h91 h92 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4001 u8 8) u27 27) u72 72) u91 91)
  have u81 := (R (R (R (R Z4002 u8 8) u27 27) u72 72) u91 91)
  have u33 := (R (R (R (R Z4003 u8 8) u27 27) u72 72) u91 91)
  have u97 := (R (R (R (R Z4004 u8 8) u27 27) u72 72) u91 91)
  have u14 := (R (R (R (R (R Z4756 u8 8) u27 27) u72 72) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z4801 u8 8) u22 22) u27 27) u72 72) u91 91)
  have u26 := (R (R (R (R (R Z4826 u8 8) u27 27) u72 72) u90 90) u91 91)
  have good : Claims4 f s10432 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2550 113),(R Z7263 u30 30),(R u65 Z21 65)⟩,⟨Z993,(R u43 Z3007 43),Z993,Z993⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z3618,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u43 Z2245 43),(R (R Z4896 u8 8) u72 72),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z2676,(R Z7503 u30 30),(R (R Z295 u72 72) u78 78)⟩,⟨(R u87 Z1194 87),(R u45 Z3113 45),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1869,Z3761,Z1869,Z1869⟩,⟨(R u45 Z2311 45),(R (R Z5352 u27 27) u91 91),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u107 Z556 107),(R u87 Z2820 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1327 26),(R Z3205 u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2055,Z3878,Z2055,Z2055⟩,⟨(R u45 Z2334 45),(R (R Z5673 u27 27) u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R u26 Z2962 26),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1575,Z3451,Z1575,Z1575⟩,⟨Z2178,(R (R (R (R Z4844 u8 8) u27 27) u72 72) u91 91),Z2178,Z2178⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5777,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2554 113),(R (R Z7344 u16 16) u30 30),(R u65 Z65 65)⟩,⟨Z1005,(R u107 Z3037 107),Z1005,Z1005⟩,⟨Z1731,Z3672,Z1731,Z1731⟩,⟨(R u107 Z2269 107),(R (R Z5196 u27 27) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u87 Z343 87),(R u86 Z2764 86),(R Z7703 u30 30),(R u87 Z343 87)⟩,⟨Z1219,(R u109 Z3137 109),Z1219,Z1219⟩,⟨Z1890,Z3767,Z1890,Z1890⟩,⟨(R u109 Z2317 109),Z5384,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R u87 Z2833 87),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 (R (R Z1461 u90 90) u91 91) 92),Z3209,(R u92 (R (R Z1461 u90 90) u91 91) 92),(R u92 (R (R Z1461 u90 90) u91 91) 92)⟩,⟨Z2063,Z3882,Z2063,Z2063⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5693 u27 27) u91 91),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z774,Z2978,Z774,Z774⟩,⟨(R u87 Z1600 87),Z3458,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2205,(R (R (R (R Z4848 u8 8) u27 27) u72 72) u91 91),Z2205,Z2205⟩,⟨(R Z2457 u16 16),Z5798,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2602 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R (R Z3075 u28 28) u64 64),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1772,Z3710,Z1772,Z1772⟩,⟨(R u107 Z2273 107),(R (R Z5253 u27 27) u91 91),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z459,Z2777,(R (R (R Z7796 u30 30) u64 64) u128 128),Z459⟩,⟨(R u87 Z1234 87),(R u109 Z3147 109),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2018,Z3861,Z2018,Z2018⟩,⟨(R u109 Z2325 109),(R (R Z5658 u27 27) u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z2867,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1514,Z3237,Z1514,Z1514⟩,⟨Z2096,(R (R Z4782 u8 8) u72 72),Z2096,Z2096⟩,⟨(R u109 Z2360 109),(R (R Z5700 u27 27) u91 91),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u76 Z810 76),Z2989,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u87 Z1607 87),Z3505,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u43 Z2222 43),(R (R Z4869 u8 8) u72 72),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2482 u128 128),Z6779,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R u113 Z2617 113),(R Z7435 u30 30),(R u76 Z182 76)⟩,⟨(R u87 Z1187 87),(R Z3099 u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z1789 43),Z3756,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5267,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z2795,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R Z3180 u30 30) u64 64),(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,⟨Z2050,Z3873,Z2050,Z2050⟩,⟨Z2329,(R (R Z5666 u27 27) u91 91),Z2329,Z2329⟩⟩,⟨⟨(R u109 Z660 109),Z2942,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u86 Z1554 86),(R Z3262 u128 128),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z4840 u8 8) u27 27) u72 72) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5707 u27 27) u91 91),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z2997 u90 90),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1621 u91 91),Z3591,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u107 Z2239 107),(R (R Z4885 u8 8) u72 72),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2508 113),(R Z7193 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u113 Z2551 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z996,(R u107 Z3028 107),Z996,Z996⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z3619,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2247 43),(R (R Z4897 u8 8) u72 72),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z300,Z2677,(R (R (R Z7538 u30 30) u64 64) u128 128),Z300⟩,⟨(R u87 Z1196 87),(R u45 Z3115 45),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1877,Z3762,Z1877,Z1877⟩,⟨(R u45 Z2312 45),(R (R Z5358 u27 27) u91 91),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R u87 Z2822 87),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z3206 u128 128),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨Z2057,Z3879,Z2057,Z2057⟩,⟨(R u45 Z2335 45),(R (R Z5675 u27 27) u91 91),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z747 u16 16),(R u26 Z2965 26),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,Z3452,Z1576,Z1576⟩,⟨Z2202,(R (R (R (R Z4845 u8 8) u27 27) u72 72) u91 91),Z2202,Z2202⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5786,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2556 113),(R (R Z7367 u16 16) u30 30),(R u65 Z66 65)⟩,⟨Z1008,(R u107 Z3042 107),Z1008,Z1008⟩,⟨Z1742,Z3680,Z1742,Z1742⟩,⟨(R u107 Z2270 107),(R (R Z5247 u27 27) u91 91),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u87 Z346 87),(R u86 Z2769 86),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u87 Z346 87)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R u109 Z3141 109),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u45 Z1892 45),Z3830,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u109 Z2320 109),Z5403,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u76 Z613 76),Z2840,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1489 u30 30),(R Z3210 u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2066,Z3885,Z2066,Z2066⟩,⟨(R u109 Z2356 109),(R (R Z5695 u27 27) u91 91),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z775,Z2983,Z775,Z775⟩,⟨Z1601,Z3460,Z1601,Z1601⟩,⟨(R u43 Z2213 43),(R (R Z4854 u8 8) u72 72),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5819,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2603 113),Z7399,(R u65 Z71 65)⟩,⟨(R u86 Z1143 86),(R (R Z3077 u28 28) u64 64),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1774,Z3713,Z1774,Z1774⟩,⟨(R u107 Z2274 107),(R (R Z5255 u27 27) u91 91),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(R u86 Z2778 86),(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u87 Z1236 87),(R u109 Z3150 109),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2020,Z3862,Z2020,Z2020⟩,⟨(R u109 Z2326 109),(R (R Z5660 u27 27) u91 91),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u45 Z634 45),(R Z2888 u128 128),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,(R Z3258 u128 128),Z1516,Z1516⟩,⟨(R Z2099 u72 72),(R (R Z4797 u8 8) u72 72),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u109 Z2361 109),(R (R Z5701 u27 27) u91 91),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u76 Z822 76),(R Z2994 u90 90),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u87 Z1612 87),Z3519,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u43 Z2224 43),(R (R Z4872 u8 8) u72 72),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2484 u128 128),Z6781,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z2628,(R Z7459 u30 30),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),Z3105,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z1819 107),Z3758,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u45 Z2300 45),Z5300,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z2815,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u26 Z1315 26),(R (R Z3181 u30 30) u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2051,Z3874,Z2051,Z2051⟩,⟨(R u45 Z2330 45),(R (R Z5667 u27 27) u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u109 Z663 109),Z2946,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u86 Z1560 86),Z3263,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R (R Z4841 u8 8) u27 27) u72 72) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5740,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z2998 u90 90),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1625,Z3614,Z1625,Z1625⟩,⟨(R u107 Z2241 107),(R (R Z4891 u8 8) u72 72),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7206 u30 30),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u113 Z2552 113),(R (R Z7282 u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z999,(R u107 Z3031 107),Z999,Z999⟩,⟨(R u92 Z1657 92),Z3620,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u43 Z2248 43),(R (R Z4900 u8 8) u72 72),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z2731,(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1198 87),(R u45 Z3121 45),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1880,Z3763,Z1880,Z1880⟩,⟨(R u109 Z2315 109),(R (R Z5360 u27 27) u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R u87 Z2828 87),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z3207 u128 128),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨Z2060,Z3880,Z2060,Z2060⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5677 u27 27) u91 91),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z2973,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,Z3454,Z1582,Z1582⟩,⟨Z2203,(R (R (R (R Z4846 u8 8) u27 27) u72 72) u91 91),Z2203,Z2203⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5789,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2557 113),(R (R Z7368 u16 16) u30 30),(R u65 Z68 65)⟩,⟨Z1042,Z3052,Z1042,Z1042⟩,⟨Z1768,Z3684,Z1768,Z1768⟩,⟨(R u107 Z2271 107),(R (R Z5248 u27 27) u91 91),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z440 65),(R u86 Z2773 86),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u87 (R u86 Z1229 86) 87),(R u109 Z3143 109),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨(R u109 Z1924 109),Z3859,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u109 Z2321 109),Z5404,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z618,Z2850,Z618,Z618⟩,⟨(R Z1490 u30 30),(R Z3232 u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2089,(R (R (R (R Z4772 u8 8) u27 27) u72 72) u91 91),Z2089,Z2089⟩,⟨(R u109 Z2357 109),(R (R Z5696 u27 27) u91 91),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z776,Z2984,Z776,Z776⟩,⟨Z1602,Z3462,Z1602,Z1602⟩,⟨(R u43 Z2214 43),(R (R Z4857 u8 8) u72 72),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5872,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R u113 Z2604 113),(R Z7402 u30 30),Z87⟩,⟨(R u86 Z1144 86),(R (R Z3078 u28 28) u64 64),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R Z1780 u97 97),Z3715,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z5256 u27 27) u91 91),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩⟩,⟨⟨(R u76 Z489 76),(R u86 Z2780 86),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),(R u109 Z3151 109),(R (R (R Z1301 u81 81) u90 90) u91 91),(R (R (R Z1301 u81 81) u90 90) u91 91)⟩,⟨Z2021,Z3863,Z2021,Z2021⟩,⟨(R u109 Z2327 109),(R (R Z5661 u27 27) u91 91),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u109 Z657 109),(R u113 Z2928 113),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z3260 u128 128),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R (R Z4838 u8 8) u27 27) u72 72) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z2363 109),(R (R Z5705 u27 27) u91 91),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z2995 u90 90),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u87 Z1613 87),Z3546,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u107 Z2229 107),(R (R Z4876 u8 8) u72 72),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2495 49),Z6794,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2645,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u87 Z1192 87),(R u45 Z3108 45),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1858,Z3759,Z1858,Z1858⟩,⟨(R u45 Z2309 45),Z5301,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R u87 Z2817 87),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u26 Z1316 26),(R (R Z3182 u30 30) u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2052,Z3875,Z2052,Z2052⟩,⟨(R u45 Z2332 45),(R (R Z5670 u27 27) u91 91),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u109 Z664 109),Z2958,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1568 u78 78) u90 90),Z3384,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨Z2155,(R (R (R (R Z4842 u8 8) u27 27) u72 72) u91 91),Z2155,Z2155⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5751,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z2999,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z3615,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u43 Z2243 43),(R (R Z4894 u8 8) u72 72),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2523 49),(R Z7239 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u113 Z2553 113),(R (R Z7298 u16 16) u30 30),(R u65 Z63 65)⟩,⟨Z1002,(R u107 Z3033 107),Z1002,Z1002⟩,⟨(R Z1675 u128 128),Z3656,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u43 Z2250 43),(R (R Z4901 u8 8) u72 72),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u87 Z340 87),Z2748,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u87 Z340 87)⟩,⟨Z1201,(R u109 Z3134 109),Z1201,Z1201⟩,⟨Z1884,Z3764,Z1884,Z1884⟩,⟨(R u109 Z2316 109),(R (R Z5362 u27 27) u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R u87 Z2831 87),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z3208 u128 128),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨Z2061,Z3881,Z2061,Z2061⟩,⟨(R u45 Z2337 45),(R (R Z5684 u27 27) u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z773,Z2975,Z773,Z773⟩,⟨Z1588,Z3456,Z1588,Z1588⟩,⟨Z2204,(R (R (R (R Z4847 u8 8) u27 27) u72 72) u91 91),Z2204,Z2204⟩,⟨Z2435,Z5792,Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2558 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R Z3074 u28 28) u64 64),(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z1771,Z3708,Z1771,Z1771⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z5252 u27 27) u91 91),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩⟩,⟨⟨Z455,(R u86 Z2775 86),(R Z7782 u30 30),Z455⟩,⟨(R u87 (R u86 Z1231 86) 87),(R u109 Z3145 109),(R u87 (R u86 Z1231 86) 87),(R u87 (R u86 Z1231 86) 87)⟩,⟨Z1964,Z3860,Z1964,Z1964⟩,⟨(R u109 Z2323 109),(R (R Z5653 u27 27) u91 91),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z2853,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1513,(R Z3234 u64 64),Z1513,Z1513⟩,⟨Z2092,(R (R Z4781 u8 8) u72 72),Z2092,Z2092⟩,⟨(R u109 Z2358 109),(R (R Z5699 u27 27) u91 91),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u76 Z809 76),Z2986,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u87 Z1606 87),Z3465,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u43 Z2216 43),(R (R Z4868 u8 8) u72 72),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6755 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2616 113),(R (R Z7433 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u87 Z1183 87),(R u92 Z3093 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1784,Z3733,Z1784,Z1784⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z5257 u27 27) u91 91),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨(R u76 Z500 76),Z2787,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),Z3158,(R (R (R Z1302 u81 81) u90 90) u91 91),(R (R (R Z1302 u81 81) u90 90) u91 91)⟩,⟨Z2048,Z3868,Z2048,Z2048⟩,⟨(R u109 Z2328 109),(R (R Z5662 u27 27) u91 91),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u109 Z659 109),(R u113 Z2934 113),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u86 Z1547 86),(R Z3261 u128 128),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R (R Z4839 u8 8) u27 27) u72 72) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5706 u27 27) u91 91),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u86 Z922 86),(R Z2996 u90 90),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u87 Z1618 87),Z3589,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u107 Z2238 107),(R (R Z4879 u8 8) u72 72),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩⟩,⟨⟨⟨Z247,Z2646,(R (R Z7478 u64 64) u128 128),Z247⟩,⟨(R u87 Z1193 87),(R u45 Z3111 45),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1866,Z3760,Z1866,Z1866⟩,⟨(R u45 Z2310 45),Z5310,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u107 Z551 107),Z2818,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1317 26),(R (R Z3184 u30 30) u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,Z3876,Z2054,Z2054⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5671 u27 27) u91 91),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u26 Z2959 26),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1572,Z3388,Z1572,Z1572⟩,⟨Z2177,(R (R (R (R Z4843 u8 8) u27 27) u72 72) u91 91),Z2177,Z2177⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5776,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z989,(R u43 Z3005 43),Z989,Z989⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z3616,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2244 43),(R (R Z4895 u8 8) u72 72),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2549 113),(R Z7260 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10432 ok10432)
