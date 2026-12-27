import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599019) (lf 1071961172301299772) (lf 57349)) (node (lf 2751782921) (lf 136352529055840) (lf 2751782921) (lf 2751782921)) (node (lf 17181450430) (lf 112156629106716) (lf 17181450430) (lf 17181450430)) (node (lf 1892581) (lf 747672308692598792) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3260681) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449600047) (lf 13422362652) (lf 7449600047) (lf 7449600047)) (node (lf 13893214411) (lf 7084369475098456277038) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 855760899175579660) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973577) (lf 3457353) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286613) (lf 131953610063926) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192783) (lf 954868680561950784) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 140747420925972) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85837127663780156267462668) (lf 3441023) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 927828389891653660) (lf 35738222026781) (lf 35738222026781)) (node (lf 1630359) (lf 950357389318963242) (lf 1630359) (lf 1630359)) (node (lf 112434528969722038816768052) (lf 8707664936990316838954) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1089541) (lf 139104664527069) (lf 1099008059235991612) (lf 1089541)) (node (lf 128104447402149) (lf 116557896908816) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 1135043453861691420) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 140746615619592) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3391773) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 819754094670823476) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 9003074034455920082956) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 3391835) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517749035156) (lf 113262583201856) (lf 99517749035156) (lf 99517749035156)) (node (lf 132505178595473) (lf 1080976068271931468) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762365821102) (lf 8560054952304818077732) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6510092319) (lf 13087653934) (lf 6510092319) (lf 6510092319)) (node (lf 68723570810909) (lf 918829986595848220) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007699) (lf 116010422599730) (lf 1007699) (lf 1007699)) (node (lf 139104664330421) (lf 140748897353770) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074117765) (lf 141304358953199) (lf 1153051262549065832) (lf 11074117765)) (node (lf 15704875146) (lf 1116971880478375952) (lf 15704875146) (lf 15704875146)) (node (lf 15503843527) (lf 86867861520414) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 8707502790911056789516) (lf 7449927719) (lf 7449927719))) (node (node (lf 112159649513604) (lf 3326247) (lf 112159649513604) (lf 112159649513604)) (node (lf 532497) (lf 98967723868206) (lf 532497) (lf 532497)) (node (lf 8707854109071898132676) (lf 1135007169977778230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 78069352562702) (lf 8389533805) (lf 8389533805))) (node (node (lf 46731190509573) (lf 3211625) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407757334) (lf 13690994764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1004384090159480844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 1044925280483246116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 98967322140804) (lf 16913031292) (lf 98967322140804) (lf 98967322140804)) (node (lf 34638576082975) (lf 900819985864507420) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 129749620613180) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 9003083058147849257002) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208351879) (lf 141304224751809) (lf 11208351879) (lf 11208351879)) (node (lf 892989) (lf 864770299735310352) (lf 892989) (lf 892989)) (node (lf 128107132035271) (lf 1144001175227203614) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 8707610877302113878028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 3178809) (lf 113811198713999) (lf 113811198713999)) (node (lf 133053122248883) (lf 109963242962996) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405532717255) (lf 138546787385402) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598604) (lf 9002749779680795328532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12282159251) (lf 3375481) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 16107044960) (lf 66524816023605) (lf 66524816023605)) (node (lf 680007) (lf 116008409333780) (lf 680007) (lf 680007)) (node (lf 16577896691) (lf 8781415882289246978086) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005875314855) (lf 1116999920575774750) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 918839882200645660) (lf 140200551768223) (lf 140200551768223)) (node (lf 138553297895628) (lf 6272523563778688778248) (lf 138553297895628) (lf 138553297895628)) (node (lf 141303956283609) (lf 104457765879864) (lf 141303956283609) (lf 141303956283609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 1062957271447273532) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 954876376337989660) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 786460) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 95663954542638) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 1062926485121630220) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957193) (lf 3359055) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864341) (lf 12885426234) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 1144019866924875840) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 9002866873271107174420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421577519247) (lf 107212047613968) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 1134993975837704220) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288981) (lf 950363986388828202) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320629) (lf 855777391849963562) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630585349) (lf 1153060609606910172) (lf 1153035866567475262) (lf 4630585349)) (node (lf 127554691580068) (lf 138548129792016) (lf 127554691580068) (lf 127554691580068)) (node (lf 7822338331541218279556) (lf 783713200473751582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1044909887320457224) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3244321) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071952929991475342) (lf 131951999451166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 864790090944610356) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 6272559595874242691086) (lf 16846266603) (lf 16846266603))) (node (node (lf 114358941237384) (lf 3408225) (lf 114358941237384) (lf 114358941237384)) (node (lf 134152566636692) (lf 136352327729216) (lf 134152566636692) (lf 134152566636692)) (node (lf 132505178546321) (lf 1144027563506270286) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946281) (lf 801730897383931940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092305) (lf 12885426211) (lf 6510092305) (lf 6510092305)) (node (lf 35738356244527) (lf 1080959575597105180) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 127557509644344) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618382004) (lf 7674728333653995716650) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13221798021) (lf 9445881521099734106334) (lf 1153055660864077932) (lf 13221798021)) (node (lf 352269) (lf 711647912404434960) (lf 352269) (lf 352269)) (node (lf 1646665) (lf 7379562407478526738462) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8707529812508821061644) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3178801) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583834129) (lf 109962840309806) (lf 7583834129) (lf 7583834129)) (node (lf 8707854107422429315212) (lf 1135012667535654970) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 936826793187835918) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 139651667968076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771093) (lf 1004396184787566604) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363537) (lf 140748494700580) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 125356406513796) (lf 13086703644) (lf 125356406513796) (lf 125356406513796)) (node (lf 69823216672815) (lf 100062001020956) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 134154579509308) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 1098976173398360114) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7305658333200028598407) (lf 1157564759124410560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315169293) (lf 7600977371862391160848) (lf 7315169293) (lf 7315169293)) (node (lf 128107668906181) (lf 864783491727310888) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820840) (lf 7231889365801174908940) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113811198828687) (lf 3359035) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 12080382004) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 7527172407557188288576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 765693304540315668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 819742003734659206) (lf 3506553) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308769138242388008) (lf 136355548954736) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1777875) (lf 1004396186398179364) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 140748628885542) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005338427527) (lf 116561319460922) (lf 127005338427527) (lf 127005338427527)) (node (lf 1144019871287591070) (lf 1080969471201902620) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778271) (lf 8707493781512778776584) (lf 778271) (lf 778271)) (node (lf 1153058410315284712) (lf 129749620326456) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 1597573) (lf 14020088513050138345532) (lf 1062963868517138492) (lf 1597573)) (node (lf 31338833158153) (lf 95667175669776) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 1144027563506122780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 7231889363602151653384) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3260687) (lf 2885804043) (lf 2885804043)) (node (lf 105015105904807) (lf 17046683676) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928820162629) (lf 7822284274044454305838) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 8707745985290935238668) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5435957261) (lf 3375445) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 14227767354) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 918844281589432392) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411798191) (lf 747687701855387684) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 999903581552459918) (lf 107212048171024) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 918826688060915740) (lf 4362575925) (lf 4362575925)) (node (lf 8120901705) (lf 1004417077522071594) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028069) (lf 1098971775351849002) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483200005) (lf 14093884496544902529118) (lf 1153055658179723332) (lf 2483200005)) (node (lf 1400875) (lf 783705503086903312) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9371729702649489375262) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167620109) (lf 3260709) (lf 5167620109) (lf 5167620109)) (node (lf 532527) (lf 95668786282536) (lf 532527) (lf 532527)) (node (lf 114912724033677) (lf 864791188308705334) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 8707610878401625505806) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 116561655005256) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823225868432) (lf 1144046255204073568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584211049) (lf 90163980468260) (lf 7584211049) (lf 7584211049))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 864790088797028380) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 116011630624828) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 8560226092389193351210) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 9408965512754617893054) (lf 2617368583) (lf 2617368583)) (node (lf 7315218469) (lf 7084306408210998558736) (lf 7315218469) (lf 7315218469)) (node (lf 48933166948361) (lf 8855301933377975222302) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7010501415318493364236) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3195187) (lf 87420906365067) (lf 87420906365067)) (node (lf 32439284424723) (lf 11677728814) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028331806735) (lf 1080973869248479290) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 1098956382189092878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116560313360530) (lf 3375473) (lf 116560313360530) (lf 116560313360530)) (node (lf 1107989974220062870) (lf 136353267253326) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8117540287063797563540) (lf 1062965519932293132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 8560226089090658467876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88858040197222780681601030) (lf 13087014940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 105557411708956) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 17180647484) (lf 8389369941) (lf 8389369941)) (node (lf 66527500640313) (lf 1071954575231516722) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1143993478645809168) (lf 3154468903) (lf 3154468903)) (node (lf 8560262142083443769540) (lf 8855301938875533361192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 8781415867995595816972) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842271574581174410) (lf 3522875) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325255864371) (lf 139650057355316) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092016033906830) (lf 7600977398250670227520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 801722101559345172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3959676955) (lf 3391869) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 139654620758136) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 1044951123033391140) (lf 1777815) (lf 1777815)) (node (lf 68727597867123) (lf 1062940778772791334) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1035927981128999046) (lf 1080971125838446656) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 532543) (lf 918844280247222300) (lf 532543) (lf 532543)) (node (lf 6510321745) (lf 6125057697579801018376) (lf 6510321745) (lf 6510321745)) (node (lf 1153058410180968664) (lf 1062953972912341048) (lf 1153058410180968664) (lf 1153058410180968664))))) (node (node (node (node (lf 1204363) (lf 139105067245805) (lf 1062977062656868412) (lf 1204363)) (node (lf 7046897705) (lf 105562780467216) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 136347495694364) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1153014972222357512) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3293461) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746027) (lf 100066161770526) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947140) (lf 918829987938271278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 1153035863212032012) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 16912449594) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 954873078608461896) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773255855) (lf 765702100364902436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4362330141) (lf 548892) (lf 4362330141) (lf 4362330141)) (node (lf 8389140541) (lf 819750793317302300) (lf 8389140541) (lf 8389140541)) (node (lf 136354006204616) (lf 1071979318270083114) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905641205941) (lf 1044928579018129450) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 1153051260938453072) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 918813493921284112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302181895) (lf 7084369466302363254814) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 1153051256106614792) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174300680324) (lf 3211559) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583834159) (lf 116559507521576) (lf 7583834159) (lf 7583834159)) (node (lf 130306960629957) (lf 7600923349557583544374) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 8707628892800135020558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 138551887888456) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 116007603994632) (lf 1990867) (lf 1990867)) (node (lf 7584194641) (lf 140748494667812) (lf 7584194641) (lf 7584194641))) (node (node (lf 3557105701) (lf 786499) (lf 3557105701) (lf 3557105701)) (node (lf 69823350956063) (lf 1135006070465789980) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 127557509644348) (lf 2056403) (lf 2056403)) (node (lf 16712130803) (lf 9003056036550084984874) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10134560903) (lf 141304358969585) (lf 10134560903) (lf 10134560903)) (node (lf 499749) (lf 7084333429808762830864) (lf 499749) (lf 499749)) (node (lf 99135164195684672269221896) (lf 927828391100006430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 3506485) (lf 96216999387271) (lf 96216999387271)) (node (lf 100617462112403) (lf 139649654702126) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 1080977167783411770) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167116) (lf 8781713106670514438158) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691241495) (lf 3178869) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136309) (lf 131955623329876) (lf 66524279136309) (lf 66524279136309)) (node (lf 729171) (lf 950352989393338382) (lf 729171) (lf 729171)) (node (lf 1153054011731804368) (lf 9003074047650059616292) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 100617059377319) (lf 139651063988252) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117023) (lf 136347495383068) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369885) (lf 1071972723750453328) (lf 8389369885) (lf 8389369885)) (node (lf 141303956300021) (lf 1153025970157371442) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 92918464454791) (lf 3350935) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228243495) (lf 12080021532) (lf 4228243495) (lf 4228243495)) (node (lf 8560262142083443769480) (lf 1080956277062631464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 76969840934924) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9346855575561) (lf 3227973) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 112162400469046) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 7822347334334842257472) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332299202606) (lf 1153019371074240532) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1946329101) (lf 3539325) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550600218) (lf 86865311154204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 116009617293350) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 8707800042780114944038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31338833174565) (lf 1117004870861127756) (lf 31338833174565) (lf 31338833174565)) (node (lf 532537) (lf 1080973869248479260) (lf 532537) (lf 532537)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)) (node (lf 8523833403) (lf 882809985133166652) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 90117) (lf 17114816755) (lf 140750239547452) (lf 90117)) (node (lf 7046766631) (lf 138551552344160) (lf 7046766631) (lf 7046766631)) (node (lf 2097345) (lf 1117004865827602460) (lf 2097345) (lf 2097345)) (node (lf 1925349) (lf 747672308961034248) (lf 1925349) (lf 1925349))) (node (node (lf 110512261177481) (lf 3293449) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468943) (lf 13690830876) (lf 7449468943) (lf 7449468943)) (node (lf 15772262603) (lf 819750796135940142) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 882782497342455820) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898505) (lf 3375437) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524332597) (lf 136351656640566) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434513) (lf 1080969471202164800) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 1062930883168141332) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 86867861291036) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 116009885696042) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 8781451913285289263146) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 872488965) (lf 9445872513900345131228) (lf 140753326932028) (lf 872488965)) (node (lf 128104447402121) (lf 9664462864) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 1144050653250650140) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 855758700152324104) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3490077) (lf 13624500363) (lf 13624500363)) (node (lf 131404458745999) (lf 113260301500446) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323595) (lf 864790088797077556) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 1153051256375050252) (lf 7315742763) (lf 7315742763))) (node (node (lf 936828446616682632) (lf 3490139) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152566751396) (lf 116561118134336) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178579145) (lf 1144026463994642508) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762097385646) (lf 8707628904894762926116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362313745) (lf 13087703092) (lf 4362313745) (lf 4362313745)) (node (lf 8389107741) (lf 927837185984806940) (lf 8389107741) (lf 8389107741)) (node (lf 1007691) (lf 1062965522482430002) (lf 1007691) (lf 1007691)) (node (lf 134705544077493) (lf 8707718980185845383210) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221601413) (lf 141304358953151) (lf 1153052362060709992) (lf 13221601413)) (node (lf 128654538793098) (lf 1134986279256293392) (lf 128654538793098) (lf 128654538793098)) (node (lf 13893165191) (lf 1116979577060016158) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 1152999579327774732) (lf 6912794663) (lf 6912794663))) (node (node (lf 112159850864772) (lf 3195179) (lf 112159850864772) (lf 112159850864772)) (node (lf 925761) (lf 100067235512366) (lf 925761) (lf 925761)) (node (lf 8117504253868195217548) (lf 1144014369366736950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 1071934784022183950) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 131955086458956) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 950349690724188172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 1062939679261163556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125356406538405) (lf 17047249022) (lf 125356406538405) (lf 125356406538405)) (node (lf 69823216705583) (lf 918834384642424860) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956932425629850) (lf 129757338239036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577880247) (lf 97860561862706) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355835527) (lf 141304224686273) (lf 13355835527) (lf 13355835527)) (node (lf 892941) (lf 8855301925681393827856) (lf 892941) (lf 892941)) (node (lf 128106595147913) (lf 7084333443002902364200) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 765688906225369100) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911371) (lf 3211577) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089971177462849682) (lf 112162266251316) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 113813078204559) (lf 139646433230906) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399366860) (lf 1153011674492731412) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 66524279119913) (lf 16643981408) (lf 66524279119913) (lf 66524279119913)) (node (lf 974919) (lf 122605479100436) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 91263492096038) (lf 16846332147) (lf 16846332147))) (node (node (lf 127004935774343) (lf 1135014319085289502) (lf 127004935774343) (lf 127004935774343)) (node (lf 864796144030826654) (lf 927847081589604380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794719) (lf 630578718380752904) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 107756703416376) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1106053) (lf 68727329366077) (lf 1071964470836232252) (lf 1106053)) (node (lf 3825541157) (lf 9663905808) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 113256140750876) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 765686707202113544) (lf 1990887) (lf 1990887))) (node (node (lf 900812293645844612) (lf 3244301) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61027123585063) (lf 16107044892) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 1116988373153038382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 1071933684510588940) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140957193) (lf 3457359) (lf 1140957193) (lf 1140957193)) (node (lf 33538661720085) (lf 13422362682) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192781) (lf 9298239982621621616704) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191861423) (lf 1153025968144105492) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 105014032031887) (lf 878288798419763216) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124061) (lf 1144001175226662940) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1004407181917274154) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 882798990016839722) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 1139548161054703836) (lf 9003083069142965534782) (lf 1409392645)) (node (lf 1044928033423917192) (lf 139647641436176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412634141899923931268) (lf 7084333437505344225310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1062924286098374664) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946296333) (lf 3277089) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 136350046027806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 9298023803242437673012) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 666610814203101198) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941221000) (lf 3440993) (lf 114358941221000) (lf 114358941221000)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118984) (lf 9298276022413756923988) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946257) (lf 801730897652367396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1297071879068286992) (lf 12885450816) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 35738356244511) (lf 1144009971319816220) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 129756532932664) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 8560172049193664806954) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 7231862348606289805445) (lf 9445881521099733975230) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 892971) (lf 9150296708473952649232) (lf 892971) (lf 892971)) (node (lf 57729259986953) (lf 7527136360068471586846) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1153002877862707212) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 3211569) (lf 43433863553039) (lf 43433863553039)) (node (lf 11216124835161132302352) (lf 112161863598126) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 8707854109071898083468) (lf 1144019866924613690) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 1044913185855340558) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3162479) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 116562057658446) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134705007206549) (lf 116007872462860) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347177) (lf 7674728330355460833316) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1368103) (lf 107215269134364) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 1116992771199516700) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 134155384815676) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 140749434191922) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1122313) (lf 1157564759124345024) (lf 1122313) (lf 1122313)) (node (lf 7315365901) (lf 1080943082923098128) (lf 7315365901) (lf 7315365901)) (node (lf 128106595131529) (lf 92365419659304) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 7674611223571009454092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538930286643) (lf 131953475846196) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191291231262545068174) (lf 7600959383852160712768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 8707628896098669903892) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 138554572243056) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 116009483042852) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 882796790993616934) (lf 16846315699) (lf 16846315699))) (node (node (lf 819750800968704134) (lf 13087014970) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1144019320927797406) (lf 1116998268757737500) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1827023) (lf 639585917903945736) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284696) (lf 130849266171960) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 1071971067906097212) (lf 1138823)) (node (lf 57728185999397) (lf 98965710602256) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 116554675683356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3293455) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 92369580261406) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 864786792409727022) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 1153029266142167052) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 139273) (lf 3391829) (lf 139273) (lf 139273)) (node (lf 93091568025198314593337364) (lf 786490) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 8855355999663247949896) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 747687702123823140) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999903581552427150) (lf 1116999919636250640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738221977629) (lf 927833887449874460) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564368585) (lf 1044951123436044330) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028053) (lf 855777391849996330) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630683653) (lf 14093884496544902398014) (lf 8707908152260916215888) (lf 4630683653)) (node (lf 3959808043) (lf 819734300642738192) (lf 3959808043) (lf 3959808043)) (node (lf 5302198343) (lf 6715425577628246376478) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3309861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 385041) (lf 11274764328) (lf 385041) (lf 385041)) (node (lf 130306960662733) (lf 100062001053750) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 8781397854696597929998) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3162467) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 13422559304) (lf 34638441930775) (lf 34638441930775)) (node (lf 696403) (lf 1144050653250650208) (lf 696403) (lf 696403)) (node (lf 7584211025) (lf 1044925280483213348) (lf 7584211025) (lf 7584211025))) (node (node (lf 352291) (lf 13826023502) (lf 352291) (lf 352291)) (node (lf 69823350956087) (lf 98962489376796) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 122608700391484) (lf 2056415) (lf 2056415)) (node (lf 8523817079) (lf 8707800044979138199594) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2617434119) (lf 141304359002361) (lf 2617434119) (lf 2617434119)) (node (lf 4093992973) (lf 7379454313390888255504) (lf 4093992973) (lf 4093992973)) (node (lf 57729259970569) (lf 9150449838557864919070) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7231862344203410636812) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 3326259) (lf 96216999387275) (lf 96216999387275)) (node (lf 63225878470707) (lf 131953073193006) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028197556239) (lf 1117002666804314170) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823949) (lf 140747018305550) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 3457393) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 1098994316951322636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837160) (lf 8707800041680603316260) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88859811120685952419553314) (lf 131954482479132) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200686117047) (lf 112155286781980) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 17181696060) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466164312) (lf 1098976173398392882) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 10603446300) (lf 4228243499) (lf 4228243499)) (node (lf 7969930299079227113608) (lf 9371810772940340330536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 9002776796880513089548) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574581174406) (lf 3350935) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661834789) (lf 12214288438) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 918839883542921280) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 7010564470111323176980) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671579283) (lf 3416479) (lf 10671579283) (lf 10671579283)) (node (lf 94902964506261946789871642) (lf 139654889193596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728711) (lf 1062965521542905892) (lf 1728711) (lf 1728711)) (node (lf 66528306159669) (lf 1071947978161750054) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1035927981531652230) (lf 1116999922857476160) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362575929) (lf 927851479636181020) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 738665109437841416) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 1062957271447273528) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597579) (lf 141304224719085) (lf 1071984262045827132) (lf 1597579)) (node (lf 7046766601) (lf 109960827043856) (lf 7046766601) (lf 7046766601)) (node (lf 112713432342661) (lf 138546787385372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 74770817679368) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3326229) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 10603675678) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 927837187193028654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579047833768) (lf 8707908114877520871436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697059469) (lf 3424599) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 17046683706) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858316945) (lf 1080973869248675912) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762366017742) (lf 765702100633337892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6509813789) (lf 1597468) (lf 6509813789) (lf 6509813789)) (node (lf 68723839311901) (lf 95661404307484) (lf 68723839311901) (lf 68723839311901)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931)) (node (lf 136905641074869) (lf 1062942977796046890) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11074084997) (lf 141304358985975) (lf 1153052360450097232) (lf 11074084997)) (node (lf 11678343306) (lf 927820693310242832) (lf 11678343306) (lf 11678343306)) (node (lf 13893181639) (lf 819742000042917918) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 1153055654153191432) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3227943) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 532521) (lf 11275075624) (lf 532521) (lf 532521)) (node (lf 121509793800333) (lf 864791190456238134) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 9002776797980024717326) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3342691) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 139651399532616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 116007604027400) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 855774093315112996) (lf 7584161873) (lf 7584161873))) (node (node (lf 88255274414891845003001860) (lf 1597536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 1144013269854748700) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 127558314950716) (lf 1728667) (lf 1728667)) (node (lf 17114800375) (lf 1153049059365027882) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11208302727) (lf 141304358969537) (lf 11208302727) (lf 11208302727)) (node (lf 303117) (lf 819734303461523472) (lf 303117) (lf 303117)) (node (lf 99135754527527676485877768) (lf 1080950779504492574) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1153011673955860492) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 3359031) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945179827) (lf 100067638165556) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1117005965339246650) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 6567779561946705330196) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3691175943) (lf 3277173) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558569) (lf 136353669906516) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 116008006680590) (lf 729159) (lf 729159)) (node (lf 1153054011597586640) (lf 1153051257985663012) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 96218610196615) (lf 878307491057238046) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015642808479) (lf 138546787074076) (lf 105015642808479) (lf 105015642808479)) (node (lf 14832804045) (lf 1071986467847127148) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 1153049059901898802) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 110510650499207) (lf 3178761) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154436111) (lf 12214255644) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443753096) (lf 1144006672785342504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 855760899175546892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973581) (lf 3293509) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412517) (lf 113261912113206) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 927847082797678656) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735787) (lf 81367887446036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (node (lf 94905178115550791936065562) (lf 864777994168942620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2023647) (lf 122606687060006) (lf 2023647) (lf 2023647)) (node (lf 68727597867061) (lf 8707908129171172032550) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 22542605918217) (lf 1117009268907638868) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581246) (lf 1117002666804314140) (lf 1581246) (lf 1581246)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183)) (node (lf 8255266875) (lf 936853181466918972) (lf 8255266875) (lf 8255266875)))))) (node (node (node (node (node (lf 155653) (lf 17114816747) (lf 936856480001851452) (lf 155653)) (node (lf 31338833174537) (lf 139651063988320) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 1135019264605519900) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 7010510420318724866056) (lf 1990885) (lf 1990885))) (node (node (lf 756683911430455428) (lf 3326217) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 25841409253391) (lf 13825064988) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 9371765740242601426990) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 936825693676208140) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139279) (lf 3391821) (lf 139279) (lf 139279)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 1116998268757999680) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 1098959680723976212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 4228112399) (lf 3506559) (lf 4228112399) (lf 4228112399)) (node (lf 4094124085) (lf 1080950779503951900) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002143725928598) (lf 116009885728810) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 9002812842170206535722) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1409359877) (lf 1153060609606975724) (lf 140753461166140) (lf 1409359877)) (node (lf 128104447385737) (lf 131951059927056) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377182341) (lf 7084306415907579953182) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 882780298319200264) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 116558836432926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 98962489425972) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 1153052355886694412) (lf 7449960491) (lf 7449960491))) (node (node (lf 936828446616682632) (lf 3318163) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152566751380) (lf 12885688384) (lf 134152566751380) (lf 134152566751380)) (node (lf 114912724066449) (lf 954876377143345230) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372022478413690945710) (lf 9002776810074652622884) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509797393) (lf 13087719478) (lf 6509797393) (lf 6509797393)) (node (lf 1564735) (lf 954858784151683100) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 14160461880) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513108) (lf 9002866885365735079978) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074183301) (lf 141304358887615) (lf 1153055660595642472) (lf 11074183301)) (node (lf 352293) (lf 1143993478645252112) (lf 352293) (lf 352293)) (node (lf 15503777927) (lf 1134993975837933598) (lf 15503777927) (lf 15503777927)) (node (lf 108203214782563847118569510) (lf 6272559594774731063308) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1171471) (lf 3375405) (lf 1171471) (lf 1171471)) (node (lf 925713) (lf 11677417518) (lf 925713) (lf 925713)) (node (lf 8707800064226900869260) (lf 105559559241786) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 855761998687207438) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836931262867980292) (lf 3309929) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 136353133035596) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1004392886252634124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1071946878650122276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 125355601207428) (lf 107212987154460) (lf 125355601207428) (lf 125355601207428)) (node (lf 69823216705567) (lf 927841584031383580) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 130856044576828) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 855781789896474674) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208417415) (lf 141303956250817) (lf 11208417415) (lf 11208417415)) (node (lf 4093943821) (lf 7527172381168909221904) (lf 4093943821) (lf 4093943821)) (node (lf 128107132035269) (lf 783718700582027304) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 765688906493804556) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 3277113) (lf 113810124955787) (lf 113810124955787)) (node (lf 133052988022930) (lf 113261777895476) (lf 133052988022930) (lf 133052988022930)) (node (lf 131405532717199) (lf 1135043453861691450) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 6567806583544469602324) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 3424633) (lf 12282224791) (lf 12282224791)) (node (lf 11511056563710617616424) (lf 16912449632) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974871) (lf 1098994317488193556) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 1044926379994841126) (lf 16443662515) (lf 16443662515))) (node (node (lf 100617059360903) (lf 878307491728326696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144019871287656622) (lf 954868679756480540) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778319) (lf 630578718649188360) (lf 778319) (lf 778319)) (node (lf 141303956185305) (lf 114354578489400) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347548) (lf 140750642249788) (lf 1138821)) (node (lf 2751766537) (lf 86871082516496) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 1080977167783411740) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 765686707470549000) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3162383) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 16643981340) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1144009971319914542) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 1098955282677465100) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361882121) (lf 3244369) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299813) (lf 13690830906) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395921) (lf 9372026958916594040896) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 1153029266679037972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 999886538786652302) (lf 878307490117713936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107771) (lf 783718697226534940) (lf 8389107771) (lf 8389107771)) (node (lf 6510288969) (lf 950367284923760682) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 1062942977796014122) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 1153060609204256988) (lf 8781713136357328388164) (lf 2483134469)) (node (lf 127554691580040) (lf 711647907975233552) (lf 127554691580040) (lf 127554691580040)) (node (lf 8412670170696942895236) (lf 7600842271570151194654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1071931485487333384) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167521805) (lf 3178789) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176664227982) (lf 138549069316126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 1080962874132398132) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 738668408241160206) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 139650862661696) (lf 34638441930803) (lf 34638441930803)) (node (lf 941365585509941392) (lf 9372081013107238862932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584211053) (lf 9002812838871671652388) (lf 7584211053) (lf 7584211053))) (node (node (lf 1297089473536049168) (lf 13087801408) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 69823350956091) (lf 819754091852234780) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 104459175182396) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 8707746001783609655338) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1006706695) (lf 9445881521099197104318) (lf 1006706695) (lf 1006706695)) (node (lf 4093992997) (lf 6420223621556246741008) (lf 4093992997) (lf 4093992997)) (node (lf 57729796874309) (lf 7600923336363444011038) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831))) (node (node (lf 81604190059559036492267526) (lf 3244337) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 927851479636181050) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 1062927584633257998) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966046916740) (lf 3285391) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989974220161174) (lf 13825212494) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704470204565) (lf 122604942229516) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 8560172045895129923620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30239724216359) (lf 112163272884252) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216607263) (lf 1135007169977434140) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321693) (lf 17180549180) (lf 6510321693) (lf 6510321693)) (node (lf 2039929) (lf 855781789896507442) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740061023700435124228) (lf 1157564758855909568) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973654683660) (lf 1116971880478933008) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 128107668971721) (lf 7600923341861002149928) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 8560054939110678544396) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638579237) (lf 136351522422836) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297806) (lf 900825485033406528) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 9002776801278559600660) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080612379) (lf 3219847) (lf 2080612379) (lf 2080612379)) (node (lf 34638710399019) (lf 139654083887216) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 116009483075620) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 936839987327369254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981531660455) (lf 136352529055802) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1581121) (lf 1135012667535654940) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 8707502788712033533960) (lf 2089183) (lf 2089183)) (node (lf 1121531563521933528) (lf 134148203708472) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204359) (lf 141304224768245) (lf 1098992666072973372) (lf 1204359)) (node (lf 57727112224777) (lf 100065222246416) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 1144030862041055260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1089999768121016514) (lf 8560054936911655288840) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10403029131) (lf 3195157) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 95668115193886) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 8855301942174068244526) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 8560226075896518934540) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957257) (lf 3424597) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025196665124454420) (lf 16107044922) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901283135817486237712) (lf 927851480844189768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452463) (lf 8560036937906308562980) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 1135014318145765392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 92365419511836) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711885013) (lf 1062965521945559082) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028021) (lf 882798990016872490) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4630814725) (lf 14093884496544365527102) (lf 8781695128555888640080) (lf 4630814725)) (node (lf 3959775243) (lf 79168729743376) (lf 3959775243) (lf 3959775243)) (node (lf 6912811079) (lf 8855247890182446678046) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 8707800026287440527368) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787531) (lf 3326245) (lf 112709673787531) (lf 112709673787531)) (node (lf 925743) (lf 105564391079976) (lf 925743) (lf 925743)) (node (lf 121510062301325) (lf 1135007169977466934) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 765690006005432334) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (node (lf 65425170178103) (lf 131954818023496) (lf 65425170178103) (lf 65425170178103)) (node (lf 1745107) (lf 1144052852273938528) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1062939679261130788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 35738356146207) (lf 1080962874132037660) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 116012436029500) (lf 1826971) (lf 1826971)) (node (lf 8121147447) (lf 1153035865225297962) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4765048839) (lf 141304359002353) (lf 4765048839) (lf 4765048839)) (node (lf 7315365931) (lf 7527028265980833103888) (lf 7315365931) (lf 7315365931)) (node (lf 57729796874249) (lf 9371810767442782191646) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674584201973245181964) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3375413) (lf 113809185431691) (lf 113809185431691)) (node (lf 92484965266054652776169490) (lf 136351119769646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028197523471) (lf 1117004865827602490) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 8707745986390446866446) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116560313360516) (lf 3482023) (lf 116560313360516) (lf 116560313360516)) (node (lf 35737953558581) (lf 139651802185806) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 140746884276236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 8707908128071660404772) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88859811084653856798556166) (lf 136352529055772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691307167) (lf 116553870163996) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369933) (lf 1062972120357503038) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 140749434224690) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9740205152083120300038) (lf 3293443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154468879) (lf 11274616860) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 8855337967672552390696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 1153014972490792972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574514024582) (lf 3547567) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834773) (lf 105565330604086) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 8855355995265201438784) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 8707664924895688933396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671579275) (lf 3441021) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 756691601501437980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023635) (lf 1062972118612672548) (lf 2023635) (lf 2023635)) (node (lf 68727329415253) (lf 140748628918310) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1384489) (lf 109964249792584) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 954873077803057180) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 738665109706276872) (lf 843877) (lf 843877)) (node (lf 8523849851) (lf 1062977062656868408) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1597587) (lf 141304224719069) (lf 140753058463804) (lf 1597587)) (node (lf 57728185999369) (lf 112159850332176) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 139646433230876) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1044909887320424456) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3277079) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 105563719991326) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1135002771931267118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 1153049057351761932) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114908697059465) (lf 3490135) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 109964048269376) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595529) (lf 927853679867445324) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017710) (lf 7010528450110397169700) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4362330129) (lf 13087522846) (lf 4362330129) (lf 4362330129)) (node (lf 4094074909) (lf 864786790262095900) (lf 4094074909) (lf 4094074909)) (node (lf 1007709) (lf 140751649718314) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 1071950177185005610) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221568645) (lf 141304358985967) (lf 8781713156148537688168) (lf 13221568645)) (node (lf 15704899755) (lf 79171279880208) (lf 15704899755) (lf 15704899755)) (node (lf 15503794375) (lf 9371765731446508404766) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 6272532573176966791180) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3260711) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 335889) (lf 136350717116456) (lf 335889) (lf 335889)) (node (lf 130305886822541) (lf 9371810780636921724982) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501035) (lf 801718803024461838) (lf 8389501035) (lf 8389501035))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 113263388508236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1044951121154342920) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 882795691481989156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99517145063557) (lf 16107724912) (lf 99517145063557) (lf 99517145063557)) (node (lf 34638576148511) (lf 100059450884124) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 129749620514876) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 9003074050948594499626) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13355786375) (lf 141304358904001) (lf 13355786375) (lf 13355786375)) (node (lf 892965) (lf 79171280125968) (lf 892965) (lf 892965)) (node (lf 128106595147973) (lf 1116979577060327454) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 747674507984289804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938927759) (lf 3408183) (lf 96217938927759) (lf 96217938927759)) (node (lf 133602810945683) (lf 12080070708) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929432590) (lf 131948912312378) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152652) (lf 738671706507608084) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10256632915856606773254) (lf 3342709) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 122605076447246) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 765703200144965670) (lf 7852679219) (lf 7852679219))) (node (node (lf 127005338443943) (lf 918841536971112478) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551833775) (lf 139646432919580) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353237) (lf 5239505895649074839560) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300009) (lf 9003074055346641010738) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 110512261111943) (lf 3211529) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449468967) (lf 475164) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 810743596881182766) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1062926485121597452) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973581) (lf 3342661) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412501) (lf 116560447045686) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 8855365002464456196160) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 1062930883168108564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4093878285) (lf 3383707) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 900806791724777500) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826967) (lf 1062940778772979750) (lf 1826967) (lf 1826967)) (node (lf 66528305913909) (lf 801734195918815274) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 57727112241189) (lf 1135023667417153620) (lf 57727112241189) (lf 57727112241189)) (node (lf 17181450430) (lf 927853678659469340) (lf 17181450430) (lf 17181450430)) (node (lf 942187) (lf 1153011673687425032) (lf 942187) (lf 942187)) (node (lf 17114833147) (lf 1044939574134423612) (lf 17114833147) (lf 17114833147)))))) (node (node (node (node (node (lf 155655) (lf 1144052860663513322) (lf 1044942872669356092) (lf 155655)) (node (lf 57728185999399) (lf 1117024662070427760) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 1144026463994478620) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163))) (node (node (lf 900799099506311300) (lf 3178765) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810471) (lf 14227767324) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772278987) (lf 864786790262194222) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 1044912086343712780) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957263) (lf 3490125) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864357) (lf 139650191573046) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 1135012667535917120) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 140747420958740) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86441664369572064459407374) (lf 13087408144) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064504349) (lf 1116979577059786780) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777753) (lf 122606955495466) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 93462515351594) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2483101701) (lf 1153060609606975708) (lf 140753863868476) (lf 2483101701)) (node (lf 92919873962120) (lf 136349106503696) (lf 92919873962120) (lf 92919873962120)) (node (lf 8412670172896167502018) (lf 6715398556030482104350) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 936823494652952584) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3490079) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 10603986974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1135006070465839156) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1153055654421626892) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941237388) (lf 3375457) (lf 114358941237388) (lf 114358941237388)) (node (lf 1098977826827436180) (lf 131954281152576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579089) (lf 1080977167783559246) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 1153014974101405732) (lf 1974385) (lf 1974385))) (node (node (lf 6510092317) (lf 1597498) (lf 6510092317) (lf 6510092317)) (node (lf 35738356244535) (lf 95663954444316) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 14965768248) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513076) (lf 1153025969620500522) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13221666949) (lf 140204578824383) (lf 1153052362329145452) (lf 13221666949)) (node (lf 499755) (lf 7084261372214724771856) (lf 499755) (lf 499755)) (node (lf 8486430125394151096454) (lf 1144001175226892318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 666609714691473420) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3457327) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583834153) (lf 105564793733166) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898132620) (lf 1080969471201902650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 882783596854083598) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981059645553156100) (lf 3342697) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802505322663) (lf 138552156323916) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 950352989259120652) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 1098968476816998436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1026919682362613892) (lf 107214597963804) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 34638307647519) (lf 954863182198259740) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321749) (lf 130856849883196) (lf 6510321749) (lf 6510321749)) (node (lf 17114783927) (lf 1062947375842525234) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13356032135) (lf 1157564759124410608) (lf 13356032135) (lf 13356032135)) (node (lf 7315365925) (lf 900799096754339856) (lf 7315365925) (lf 7315365925)) (node (lf 114912455598217) (lf 819747497601056808) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 7010528436916257636364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 3309881) (lf 96217938911367) (lf 96217938911367)) (node (lf 133053122240658) (lf 116560312827956) (lf 133053122240658) (lf 133053122240658)) (node (lf 131405532684431) (lf 1144050653250650170) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 765693304271880212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159239) (lf 3449251) (lf 12282159239) (lf 12282159239)) (node (lf 94300641436780481776877608) (lf 17046683744) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 103367511432038938879508502) (lf 950352990869733412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846348531) (lf 1062940778772758566) (lf 16846348531) (lf 16846348531))) (node (node (lf 127005875364007) (lf 109964249595962) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019871287656606) (lf 105559559241756) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 7674476113383164837896) (lf 1040479) (lf 1040479)) (node (lf 9445854497302812360920) (lf 127550328635448) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1204357) (lf 14020088513050675216444) (lf 1044949469739221052) (lf 1204357)) (node (lf 7046766629) (lf 92368640737296) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 1117005965339246620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 7010528434717234380808) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3244303) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 16912449564) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551710733) (lf 7600923345159537033262) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 140746884087820) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 139277) (lf 3293521) (lf 139277) (lf 139277)) (node (lf 64325524299797) (lf 13825065018) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192777) (lf 7600977402648716738632) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 9003074038853966594068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552459926) (lf 918841536031588368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860061) (lf 864783491727163420) (lf 68723570860061) (lf 68723570860061)) (node (lf 8120967257) (lf 950373881993625642) (lf 8120967257) (lf 8120967257)) (node (lf 134706483601589) (lf 1071950177184972842) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 2089087) (lf 1153051260133146692) (lf 4630618117)) (node (lf 127554691563656) (lf 756683904920027152) (lf 127554691563656) (lf 127554691563656)) (node (lf 8412670172895966150788) (lf 783713203023888414) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 140746615652360) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932933) (lf 3195173) (lf 42333143932933) (lf 42333143932933)) (node (lf 385065) (lf 139648580960286) (lf 385065) (lf 385065)) (node (lf 130306155323589) (lf 1135006070466150452) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 747675607495917582) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 113263120072776) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118928) (lf 1135039055815114848) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856913489) (lf 1153019372147982372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 35738356211759) (lf 98959939239964) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 104459980488764) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 1153029268155433002) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2617319431) (lf 9445881518900173848766) (lf 2617319431) (lf 2617319431)) (node (lf 2885984269) (lf 6715371526736136437776) (lf 2885984269) (lf 2885984269)) (node (lf 44535120437257) (lf 864777996316704798) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 738667308729532428) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723237347941498886) (lf 3162419) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32439284441139) (lf 116559910174766) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523139599) (lf 109957605818426) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639757) (lf 1071934784022216718) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 116558232961156) (lf 3342703) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986125593821334) (lf 131955220676686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406084) (lf 950367282910494732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347153) (lf 8707745998485074772004) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 56628540203047) (lf 116561319460892) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691372719) (lf 1144014369366392860) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820749) (lf 17181597756) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 1062947375842558002) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9740205138888510980100) (lf 1157563659344281792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1134986279256850448) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 864783493874843688) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 8707628891700623392780) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7600842263877932630150) (lf 3506491) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 138550545711156) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125265038) (lf 8855337980866691924032) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291503) (lf 801722101290909716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3959660571) (lf 3375485) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 122606552842276) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1044926379994873894) (lf 2007157) (lf 2007157))) (node (node (lf 1035923583082487942) (lf 107215269396544) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362592313) (lf 1144019866924613660) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 1153002877594271752) (lf 1826975) (lf 1826975)) (node (lf 1153058410315186392) (lf 17180360760) (lf 1153058410315186392) (lf 1153058410315186392))))) (node (node (node (node (lf 1597575) (lf 141304224768237) (lf 140751447654460) (lf 1597575)) (node (lf 3825541129) (lf 9664151568) (lf 3825541129) (lf 3825541129)) (node (lf 117111747322053) (lf 131948912312348) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 8707628889501600137224) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3277077) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 98966650126366) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551661581) (lf 9371810776238875213870) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 8707800028486463782924) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 663569) (lf 3490133) (lf 663569) (lf 663569)) (node (lf 93091568025198314593222676) (lf 16643981370) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858317001) (lf 8855365006862502707272) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407143362735) (lf 1153012775078117412) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 2080612369) (lf 286748) (lf 2080612369) (lf 2080612369)) (node (lf 4362575901) (lf 1080956277062172700) (lf 4362575901) (lf 4362575901)) (node (lf 16711885001) (lf 1071972721200316458) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 936842186350624810) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9463472261) (lf 14093884494345342271550) (lf 8781713142954398154832) (lf 9463472261)) (node (lf 7181131819) (lf 864770297587531792) (lf 7181131819) (lf 7181131819)) (node (lf 4899528711) (lf 819741997492781086) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 8781713103371979554824) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 3162407) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461225) (lf 109962437656616) (lf 4362461225) (lf 4362461225)) (node (lf 130306155323533) (lf 1144014369366425654) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 7231889366900686536718) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403111059) (lf 3260771) (lf 10403111059) (lf 10403111059)) (node (lf 65424767508519) (lf 136352864600136) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728707) (lf 950352988990685192) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 1098968476816965668) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351717) (lf 786467) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 1116991671687872540) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 122609505796156) (lf 1728715) (lf 1728715)) (node (lf 8523800631) (lf 8707908131370195288106) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9597689991) (lf 141304359002305) (lf 9597689991) (lf 9597689991)) (node (lf 7315218445) (lf 756683908678221840) (lf 7315218445) (lf 7315218445)) (node (lf 57730333745161) (lf 900806793335734302) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 8560027917512914272268) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3424565) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 138550143057966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 113256140750906) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 1153035863346249742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 14227865684) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 140751649472524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837136) (lf 8781713118765142343716) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88859811120682653817520134) (lf 138551552344092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117039) (lf 6442926108) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241755165) (lf 1062965524495695952) (lf 6241755165) (lf 6241755165)) (node (lf 13872496543862660726840) (lf 8707718984583891894322) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449468971) (lf 11677319196) (lf 7449468971) (lf 7449468971)) (node (lf 8560262138234951729288) (lf 8855364989270316662824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 8707664920497642422284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 109963377180726) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412365) (lf 9298077853035035983936) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567638062) (lf 9002812830075578630164) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86871821664394) (lf 3506557) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550665754) (lf 783713199668314140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 950352991003951142) (lf 1728663) (lf 1728663)) (node (lf 68727597867109) (lf 8707745999584586399782) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2751782949) (lf 112163273048140) (lf 2751782949) (lf 2751782949)) (node (lf 532541) (lf 109957605818396) (lf 532541) (lf 532541)) (node (lf 942181) (lf 7231862342004387381256) (lf 942181) (lf 942181)) (node (lf 8389615675) (lf 1099008059235991608) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 873778601320824964) (lf 141304224653533) (lf 1071986461069115452) (lf 873778601320824964)) (node (lf 92919941079177) (lf 113259361976336) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 1144046255204073500) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1062924286098341896) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3375389) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 109961766567966) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 1144009971320225838) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 8781713105571002810380) (lf 1925227) (lf 1925227))) (node (node (lf 114908697043081) (lf 3359067) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 8855365009061525962828) (lf 114912858284177) (lf 114912858284177)) (node (lf 8855513644349823500462) (lf 7674611236765148987428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6509813777) (lf 13087604776) (lf 6509813777) (lf 6509813777)) (node (lf 8389107765) (lf 900815587817930780) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 97862105366578) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 1098971775351881770) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000375941) (lf 141304358985919) (lf 9003074085033454960744) (lf 10000375941)) (node (lf 128654538793098) (lf 1080943082922541072) (lf 128654538793098) (lf 128654538793098)) (node (lf 13490512007) (lf 864777994169171998) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 639588116927201292) (lf 7047274535) (lf 7047274535))) (node (node (lf 112159850864778) (lf 3309863) (lf 112159850864778) (lf 112159850864778)) (node (lf 925737) (lf 139649252048936) (lf 925737) (lf 925737)) (node (lf 130306960629901) (lf 1116992771199860790) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 8781451897892126474254) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3178857) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 116561923440716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 950340894631034892) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 936838887815741476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125906229469349) (lf 16644595832) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705591) (lf 864791188308672540) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 129756532932668) (lf 1663131) (lf 1663131)) (node (lf 16712130743) (lf 1153051258388316202) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134610055) (lf 141304224751857) (lf 10134610055) (lf 10134610055)) (node (lf 499725) (lf 7600923328666862616592) (lf 499725) (lf 499725)) (node (lf 110514274869385) (lf 1134993975838244894) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 7231871351402665394188) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124972175) (lf 3424567) (lf 113810124972175) (lf 113810124972175)) (node (lf 100067639189650) (lf 105565196386356) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405666967695) (lf 136347495694394) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399416012) (lf 738671706776043540) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 950352989795991572) (lf 729111) (lf 729111)) (node (lf 7986896947) (lf 8707628905994274553894) (lf 7986896947) (lf 7986896947))) (node (node (lf 100616656707719) (lf 107212987695134) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551833759) (lf 900825483422728220) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 6124949611188743929864) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 1153052358436831282) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 92918464454789) (lf 3227913) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228243471) (lf 12885426204) (lf 4228243471) (lf 4228243471)) (node (lf 5302231115) (lf 819750793585803310) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 140746884055052) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973577) (lf 3424585) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286629) (lf 12214599734) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 9371873836529263165504) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090799) (lf 1098959680723943444) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 33537050976269) (lf 3408255) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 918821190502694940) (lf 4362575931) (lf 4362575931)) (node (lf 2023623) (lf 1062965521677123622) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 801734196187250730) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825541159) (lf 131954482479200) (lf 3825541159) (lf 3825541159)) (node (lf 17181450430) (lf 954875276826345500) (lf 17181450430) (lf 17181450430)) (node (lf 106994141370981130044981282) (lf 6272640657369000624136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 1062953972912341052) (lf 16980599027) (lf 16980599027)))))))
set_option maxRecDepth 524288 in
private def p32922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x245a484c97d1211473e3ca8826a39b00dc05c51cba27a25428e3c5ed238d154e29a8552a39314cc2c581430efa174c2a251678a6a459a88bc535222d471e42a87091099254e4aa89529047177c36a8822a2fb170c411917d0daa122a8e2c7bd0ce61f9a2a7c41d0a9d470e2f688530f76212a2a9c7930aa547062ef8828a37f147483f48c792aa231a8dec5df105546ee3ea834b869625c28d0d1a10fa946e68db83250f1e1e8c30a51b78296052400f51b58bba20aa8d9c4810b8546c6384886e869725cc4b143498692160c1a551af914624c44bb51ad8fee1dec8d5c389101d46a642e83fea3231f1c2f688572321469e29987790a89469606c8128a347137c07851458b6216a48a251a18ce2258a8cfc863080546763d9912e867f0cfc8cdc37711ba46664b988eaa26f1fd489b48db92fa236a8cbc70f2325465689e8960923325f448c8566a3271f043e286149217255448551918ffa212a8c7c7a10bba209a82bc7b506b2415a8c6c58b231717642998779101e05ec2a25069859e41a28c4c5910cc21f5a8a4c5e7079a45228c3c58d0a1e17ca8c2c0df20dd460e29084eea3031efc3f5517f8cfe18548bec6cb1002208a8bdc62f0385447e88f897a8aa717742a9517981c241ba8bbc5c1104d237e4b388dea2eb1ef43dc8614a2e720144018614a2e30064060516f8a72200c3b648998a6a22628b6c0df09d545ae29a85db0aa545a629a8552a2cf105c2a751658a36120426151638c521b6a8b0c47d0991457e29a854e925f24c4497515d8bbe4406353873f2201456e09a82dea2b317b41f08709109d44a633f9128a1af191c31490d6a2af1c3c38a8614a29b1e243cc86148f2321643dd85ed0f0a1e443fe914ca2ab1fdc1c1880ea2a7216c8a8c3d907fd453e1678fcca29b21248a5c6fb0e0218528a4c6e91069451e2f783d1228b05940c7514382ea03440c65141a256244a89fc927227b25f44bd513b8bbe1b5441451398bce1edc1d98832a26f179c3db83cb10653f661dd8fd8a26b1edc1d9912ea26725cc4b8513192ea151448ac967122944be2f387f5224220cc896c971225725cc4bf5073a0e625c2894c7bb0bda19cc30a88050df62122893c5350f2e41e430a51258f0a1e4430a48a79262229a450c9731141448e497893112d144863fa880ea23f25f444f511d8f76446e3cd91198b2a1faa88bc5db082e154288ac097052a1c8a889c071116f22dc4b5887a8cab195c32a8584a2231acc38e510f8f8e212a86ac65721a9443602d81eea21700fc0605109812e02e2883c03f209a02e2882c6290d29440e3158694a20318a436e428b8662190414540c38142170a05fc0bf001a030a87fc5970b09132e32986b3099607ca87ec06103e543ee0d28a7ea1f3062c1f150f7941e2aec0d28a74a1eb191c38e50f3826a0c7484550f18f7e43be2cb86910fd90a2e0d781f90516074a876c5c3209a12a406048fb924a23ea875c0c121d312ac25f85c2a1cf10f423c50e5826a00fc0a650e38c921852870c43f003d437e202853f08254376304860f03e6005417350db802600640f9860b05cd43662c98584a1af1cfc34b50d580ce07c24aec76505c121e614f81f28fe321e44ae47e98fd215bc3f8494392be250a869c6a70db54186329806120c122264b68888a1a3183c17250cf8bbe209a866c6b30479432e43083fca1930a4c030823f218f18240f9487190e20022862c6350db538d604b82409bcf389c12f824704c2379c7098e352187025c84c50c18e6219a285fc6b50b85429685282ca885f101c25e842ea17b1014312853f0829233e25c84a70b8520b64b588ce904b20942d7882ca177101c21750b980ce161285bc6470d2d256e4a6895aa16b18d4859c6ad038a42c60068240a15f01040e050ad80c207ba45dc96b116d21ce43988ba927717fc43c893aa15701040e448ab929a22aa854c04509cf18e40e440638812018c2738651088d429e35486ab0b85429645b896b1191428e0b38350a14318e43b281c9001e0b8a461c96d11850b5609782d4a13f101c024863b08554276422886ca137101c024863b085942663568240913316542aa487790ee2262468c96d11a1425e2ed84c08997004c11f44c5899616b42625095890a131a849c88b11f3257c47c5091809218ec0e2508f808202e2846c6b701460902845c76505c9422631c876505ca24d600781c88dc721cc49a85fe8dbf1b7c30186e2a10f06cc028828503a922964be88a49c1f191c34940f38c5a1a4a078c0f1002603ca702c04f0c7e07526ffce051bfe09e47074e0584e209cc7025085845a089c3178692a1070274840c6ad048524064aa89008d3b1d4434dc69d0c021a6a83fc5eb20d911a614a907c88bb11a422e8584a0fb1acc38f507ba0c6065423dc175003d11d623d856d08e941e635886af0b8541de494867192e6244a337c6710bea19ba83ac175014941ce4b98928a0e31224278506f8bd610ec240851709d541b621d84eea0d7120426047238d66090a390c7230c121c82834c16f070e0dda833c0a10481419631e86a50de9418e0af81730329418615081f2a0bf18ac349505d8d9e1b5c30a505b872e0dfc5eb505986aa0e9c82bc2cf067d4156167837d0625414e397872b203141460c781730299413e5948b0306aa2bb2826c0950132170a825c13505c5) (ReplayFast.packedGroup 6 0x1db2958c6d50a4e1d6a957c04308514ab62df84c6a5571a348f152a980864a9e31b842ca54b10cc8b052a38d1a1fba2a1c5c70b1214142078542a543036c00f529f8d1a1fa290ec42d0c66131a073c85f2439038e07180e7003d4a7633391e0a537037c094506b8a3241aa94cc8590f761fba4a5c7bb12954a5e42987fd252b1eec42452938f6e48b2948c6870c294a3e31d90baa51b242c496528b8d4e1b72944c05b045149962c985dd0daa148c88b841724c94a1e1ef818ea34346842a25285808610aa941c967045d4a0604980bca4ff160c0c7527d82ca1f1c1ef834ca4f716f4264527983c21f2432c5277807a021a93ac7c707be2142934c7b324d149ce8f985c2a4e312dc05e526f8dd220d2936c7f5106149ae2b287d4a4d31b9c41852678afe1fba932c4c1098a1214931c03f017149862418614a4bf0f6c902525da0ba120c260525b8f860b6c3b646fd8b4620c2243c615090e1bf4274525992fe44cc90552578fea49563d98830a4a700640a652518c161e9209ec1610279493e0098086a49b1fe4925c7b31065139683c84e50915492621d84eaa38b4714923d1f3104d491624284c289b310cc26c5243807a10a2920c6310db548fe041868f025604a423a8043247b024c060490382ce240a91dc043018148e683b8540a42f020c2cb8691242d48de0c885830b82214291ac8db20ad48ce1f091c28a87150c33889290be548c60af801ea45f1ecc916c7f5106544a62cb8691225211da09ec2d9027948ae3b786bb102548a624084e88f5f10cc26d47a98f5e18143d4522782be04f2912c65303e5247e004891ea4471f1c42552218c5a10aa905c5d90fee0e3c407520583b20d42851c1df214547f604b80c0a3bf1acc120518b809218ec0e451838ffa21228bfd20b1091458623f84d6a2931a4423c91298afe1fb2893d15f22d2052c215507b890213aa82ac6e9079220da828c1d90691381625185c292fb1a4423a49738fea45224b6c7bf0fd925ae038887190e221f24b3c039007a154202ec05d0b092596210915e92bf01142aa490382c2007a24cc49909ae242448149558bca45824a7c67322fd25363c39126929721648fe49498b96462a1f1d1df07c5251e2f7907a927b17bc828493990b244a2498c35520a923d6187920485ab17ac8c141b5836a0b5241cc2091c0907460d881d085af06d416b41d5836207520e9c1b103a508e60d98238882310142084413880a104a20ac405082913662f284d88a8b14cc2a245418a6615022f9c5e30be520ce2f38832830f17a40c348358bce20d2418c5e7106113762f3883889b7179426e44d78bca135a0ddc5e509b506be0d781ba91e323d447845a79262169a44ec9311139228e49888a290ff257c43f487192da21c247bc96d11ed22564b68894915f25b4457493792da2522322c9550c89159e4b385669267259c4b248d792ce235a48dc973123524164b98904923b25f448e48e992fa23a2479c8f3129d2496479894691fb23cc47e490f924a243a449c9251125220e492888282bb25340ae48e5929a239244bc94d112d24864b58920924725ac4a5488d92d62232322c93d0c8917fe49b85fe924324cc2ff491f927217fa2d3c9230b4d247648f85a6923724842d345679236159a44ec91d0acd057644e815ca43f18fc0ebc1b103ad461e2f19186a2cf164c2ed9166906f179c41b454f8bba153a8e3c7fd238d42f601990bca1130c6c84450a186364282234c65308d141c62f59070884f101c213442d880e10b23b6c5390ed904f629d813c8aaf14d42ab45518a6a15422aac5350aa9122e205848a8853101c214442b880e10aa275c5eb09d5111e204844689db17ac27644e98bd613a2277c5eb09dd13c62f584f090a317b442848498bda2122426c5ed1099064e2f78192831b17bc0c6418f8bde063a425c5ed1095213e2f6884ea3871ff48e1519187a646428b7c7c122dd418e2f79062a43b1fac3f491c50f7245fa90dc80510061c04894914d0fd106562f781949fe73fdc29f8ff2a43310f42c252178876147c23c52158b2e217c909c68b0fcd06462f78190a4230f7c8a2520f8a4a11ca906c60b0d29153e29a879d0a9d482e3ce878b229548263659192a40f17ac21d8584a40b0c241888f30a28717bc8a15203881a11ca898c77f2261241e4988906a26314cc2ec83a12261480648b8976a3ff18bc34b5131901e050c89851fd8fd61fbc3c49128a3f7034406b801ea317163c8c551f986be1ed43ea51f78f661fd42ec83a10ef6462e8dd880e92e3258c3e949138f661fd42c587790faa258c4b9891312e2462a8fac4fd08b547ce40087ff0c2947c628d84c0a3df16c42e0882a91ff259c47f51d390be474c3f451ed8da21b2c30a51eb8ffa0f848e351e98fae25844bdc97d0bce25ec41951e78f2a1faa895c7f90bce0efc3db883291d744ac47551e58ff20efc83451e38f2a1fa28b0c73d09ae1aec8b043e38bda1c1c424884d0afe1f1c1f180e1230545b62f7843b0a3e45b28f0c35f0f6a1f5a887c5ef07be443a8efc5ef0e0e037c424857f230541b62f7906ca3bb02dc00f506d81d241b22a1c5330a85116e219845a8aa716542a9515da2ba20928edc85323b31eec3f551d7808a053a43ac32323a20c92004c009124a21d28eac6290c29474e39f8824a3a301140e249179262)) (q (ReplayFast.packedGroup 6 0x509643f88cca6932494460502b80ae03b27e0ca7503362aea7d2c6532159159618083051e8d0cf60a1934885030a0481582771f490a0613982811f810cee19e85650675508e2cb808aa8430c8c2a68320a83f0274149823ea12700bc208909301654b3e35386530e86137c967541da13e10ac01e822ea837119c84f541991fa2212777d4191dde0c2c794541985ea0bcc76e535987aa4d628f3c86123cd347e37888349a2f00dc08c92809a27345c68984fd1a3d343e2858d0ea82f13e427f8d109a1f14042878d0e9a2f13dc2828d16a82b1a9c36c54138b2a17743c9915e8e071c0c22084e8a823176c24085190da61084260540f81ca41d2939c5df24e55036235862d007a10b2a05c58d09fa17caa04c1330136007aa03c58d280b172c2f95403963a459c58f526f8ff249baa00c16507a2064a9ffc5010dce156c418855d0ac617cc94684d68ab7260c4c2890b125e135c2ad85f2a7fb1634287897aa7f700f4316846b08554fe635693f78c6a1b729fac04101814fce5b193cfa79e2aaa9f8d3f11e663c541028df8a7e34fc40fc82111c0d4fc670e81fb1ec94fbe2ee85df21754fb62248692a7d718cc31b88249be3083c101821b1be14f667908f99048a3d02790c24704b23c82978c6b325e1395e72b8f4104b63a1a72bc25f04b2395a132c32904a304d4173424f849e099473282511c9d099612b93d8849f3a247a1824f1f35094e9f5825304ca3c8a9f5ce6f049a39629f4c00d0032053a9f3c00b002a053a9f2c58f0a164c6a9f1c73f220939ee00d8011018128067c48fe104a639ea4faca010cc227d29f0c03b27bf18d40e253dd8c72070a9edcf3f04b63a129ecc2691e354f5e3598e349f1714fc7c54c33833630ca792cf2504963d629eace5b04c63d6a9e9d0670b854c6698c87d6a7a34e3409553cf83362a329e6d04d271a02e29e5c85708014f2600e9192a78f4d5406f871ea78b18d40e153c3807e054a9e0c5d7016206029dfc6490f954cb6417931726594ef658b877b16314eee0d28a78a6eb4dd42f953b9909a213c3e29172a75f16040af8163275e13aa9dbc5c90be54ed61ec91faa767172428585f2a763172428285f2a75f039400f53ad808a155a9d5c045009215429d4c417267145fe414917f104d4e9e2d184d6a74b18c43d353a1a2be4e848b453a3a2d2457c09a93a1808e05329cfc5290d1e11e29cec1dd0cb14e6e3fa87d5232a20c29ccc58102c613ac9cbc489003d4e562df8194a22f164c88b53938b2611e29c8c6090d254e3e2d8818ea2a321748a8538d807e010c2a851fba6d247ea8bfc7fd241245fa9c5c62904554e260ed82a4a3f747ec23dd369032606440b1847aa70f464c427538581a6036400f538380fe01e400f538180824c929bfc7f7101d4df604980eea6f712f40955379a2e6465e425919710994dde0418128a6eb461c28585130a022b845718a13230a2b929b9c7f912f54dc62de84c0a6df15c42c08476a6db110c06d84eaa6d7067c505533981064ce29b4c17302be063a913c173244d4d1e0b883890fee4d1a9b3cb05059e2c629b2c66b00e24d8e4418944a47f14a491f5361a3ca23ac895535f82e6170a297c4df0a5d4d7627b935b88fe06ea918c16324614d6606e8190a68f0b3c1de919b268d4d5e3da87b3179d4d561ea80dd03254d4e1ec884aa6a31c243a9534f8fee1afc408534782b24d1a9a6c60f0db94d2e16783bd07123f329a4c77f1e114d1e1de9056a68b172c8dd53438b4e25da9a0c3bb04663e9a99fc23b04820a6c46cc80510a10c4e2a288d906254cf614d823aa6771b1c40853398d1e14a423a51bb8ef646ea99ad335048a096c12c8e64a66b4cd4726825f1e354cde122825d04b23e6a99ac249048e393a999d333266a0f341e18c36a66b309c1e28c7ea6674cc41df83cb18514cc61e383bb0792311a236c58f08d94cbe0708128a65b1edc581532ba32a1f5a89fd13f0be511b62c58b5688c311b42308584a653192c3248584a64f067c509497b92f617ca992c63503914c8e06f818ca64317bc2f683eaa63f4804890531d925e17ca98dc7d52633448c2f953178f661ed458353158f661ed46615313801a08fa46cc91711b14c463be877b16b946ee8dd91aca61f1e7c412530d8e12213a835c6d520d54c2e3fa83c524164c268968832a60f1c24426497b92f6249a0aac5df0daa13020a8c155001e0542982c7790fa94c0e2cb868b08e1486e3dd884b2436213a980c00d010d4bfe1e783fca5fb1ba441b52fb813a007a864c09d21914be607484f0a5ef1fd489852f58d5a4312979c7f9078620ca978c097047d4bbe20585c28f5f24243d752ed8c721e92975c70709d14ba63bf91aaa5cf0f5c38c884ea5cb1efc42d92d107a61fbc425884f0f324b8e3239172a5c3212c42792d10fde201440186470c561852937c3c324dd4b7e04e823ea5bb1ecc3ea52db83b208a2344c67d0d12185296cc1db044d4b5e31892d58d4e1852969c1d904594b4642d91d8a3571fdc8d552cf85421c7a966c6910fdd1c4e326800b03e11c36389870d0c294b2e319842aa593111c2c252c78ace2602962c60b0f4d4b0e31b842692f30ddc478c8f112f14b063b187a6a57f024c05c52bd86b21f5295dc51f257310ec27452b78b46127283ec29b20f948263689208a56b11fc48e52b38f72) (ReplayFast.packedGroup 6 0x469e2c591a6aa8f2ae41af8afcaa8b15bc2b8834caa871d8c40355418c06183c3d3480d8fea2032911c3d3244554fe301860f0f4954f61a182e6a17718dc02190baaa771f1c427480d901a48baa9cc56b0b8554de2f6908d012e170c4028240aa6b076415255338eca53daa98c6310c66155aa97c3d307f534662c585911a3154b623f84f70de2156c41b443f887e11e2a95c6ad047954a627b93b6a543217420140db81b604a205ec0970179035606a92a0aa4f18e40e35525aa4a0f141e68c88aa4b338c1e08c9eaa47148427655218c621e92a8fc76f059a0c92a8ecfa104b23c9aa8dc7fd10515466385951781c213b2272c5eb08761392a8ac09d05594a26944822eaa2708cc7d054f1a9e225baa88c43d0cb1542ea86838d0466542aa87c3c312f554363fb9504a5134a2404354e5a9ca3edaa85c8f106f154261e2924caa0f0f4c8d45505871a4ceaa81c6c7015a1272a80c4f719f953fe1ec80df032153f61ec8866a9f71fd44bd54f98876517295ec7b5257948e6282840f247217caa7bc6390f4d53d627684f1087614c2a79d41511b21b62a78d13d245d481e2c99206a9df14144bd54ed87ae4f2aa75c38529d308cc1bc54478c7220aa65bc3b1075632da61ed447187a311aa73c3950ef6203a95bc6eb26b516762ce92b686a70b941a94fd78cee1a0c8b9436d9fd23e341b78fc686d70dac7d18fd706de3ffa1b5c36d1f360dac7c0436d86e20db47e754e59f1a1f3c7de54e38482180c0e454e1881214dc2c2503fa07e13dc5f954df931206a44e854dd938a06844e8503f89ea14146054a2d833a28b2792cf2504ba09147de4fb9a07e092c7dc54db84c609247d654d98c06182434c548f887e523aa6bc5750a720b941a754d587f20fdc7f754d387f20fc41fb8fe0987b0eac61e49cf92fe46641bb4077939e007a03ac075000201daa68c32906421d9417349e393c6007aa67c0e12493147c9244bcf875a0e9c5e754cd82ca0f6c0c953778a524ddaa65c5bf031930f61d383ad1879532606c807902414e6e3d9939aa69f17549a7533f813a4cfa2bec3cf0af951960cc9464a8830ecca204d139a1e344aa0bc501282d41563db9054a98f057c0c6456586121592a62c46d16b54aae42f92aa9be3171c6f843758c6e0dd289cc7f522714f8e32393e2a81f1224a0753f5812e4fd2943c165250d132e14a84ca8ed31da4307860b0e3e1dac42850a9863e42a22a7c5930a9d4e9e3fc83ad24954e5e37393a71069110e27784ed08864e5a86cc7c50f8245cc8a5884c89cb14d486c44d789fa10cc26b409f8b86027c272449988fe1262a61c32906421d943d254c187064d3aa5fcffb07de3f92a5ecfe91cf2125c7f154bb90c252e63ca8824a96f3ecc1239010a96b21942014f599eb252d4181830d1e6952d67f49021060e3d0a7accff71eb20bfc810531da63a25da406c97f22662032a59c3cf055940d642d83d7080140ce819872d206952c63d99372a95f1c7427853e58f6a0d642e493e493eb27d44ff54ad937652ae0cd899aa9531a3411654a78022006c05c80c102ab149c0aa4267836e093c133825282ab101c2058154a94b1484a4f54a3880e102c2ef86d50991528673e824b1cc5527e205840925d54c0e2038409260552662ca8550a90f165c966545d81aa122427553f190b24a526f8c5890be516966f893f086eb1534216437386ea16941b952918cf64a4299ec6470d5e1852999c09d267915f60ec857c9adf35146ba90c31ad335bc6c382591ad135be1238d6ea663004c05c4dcb8c561f7c34c4d75a90e09641308d74885f010c319842e8dff1c1437f86149b6712bc84f4d639ac6372c29f8db29b4f369ca2e4c318bda17bc9998c3129324cc41e08cb6a93b17ac2f7949b8016003407a40c98192326aa4cc5ed0bde30c499893331879525e50681a514e54dae0cd936aa92b08ec11e800d2905524e04b9080a923047c3aa4839836220e2a47c1db00d1523602d8084a917047c05c54898482184400f4d6f848a35baa43cdc304ba35baa42c04127bd520e30181c49b1709841238d8aa903025c11d547f8c5e375602081c49b1737548618d8aa8fb069c553547b8c9a07b26a2d47b1a9a09646a2547b84b6097c6b754798d1a21aaa3bc62f044a51d601d81c4a8af088ca2b4923924624faa39c8b3110601b2a38c6090db951be0cf8be69a830a94329871a82fb05f40bd8d40a8db066c5b2546b8ca607c2a34c74b220902262378088a8cf0f3c1fd49ef93de276c0cd89caa8bb517453f946583362c92a31c60d03d2007aa30c64d03e1369e1fb83f91b4d517e02d8057055151762f78a9ca87b50f462a545b878a32c2a2cc5f705ad515e326945580b607c2a29cc93033630aaa28c65303d915f62bd857d06a150ae03081ea990b0f346654c2d8dce30b2618c5ed0bde4ccc618942b1909513e32681eea89b03e4026806ca89716a42b58319063645a2a24c3a507f529260d381a3149128b65c181a9145906760ce8199034228f2a23c3b907660eb461b544583363092a21c3c518e551061e583bf187d50fe0279428a87b0ef4665543b8ca607baa1cc33103a550de0d28c4ea86b013c0eb54338e6250c631e866aa85f018414e80f4a85b01441469428a8570ef464654298c820752999c5ed0bde4cca076c09301d9509e612819b18dd))) (q (q (ReplayFast.packedGroup 6 0x3d1c1768fec9e6f0bac1798f36acf73fa41978fce8377242489e81ba87ff0f441ff5679a0e6482a970c3d30f8e216c2ca92e0acef014413d81d4aceb016c10f808aace73ccc1018f10ace3097412c825b1d11393eb3882611c9d59c672c825f1e8559be32a92c8ab270fb4ac9904eacdb1ad411e566b8bca172495a566982660532b33c7c710a106ee26d81bb0ac61bf2b32c5810319598e3859616ab532174b3150d1a1a20902a63c45308213bee1a190609dbb3bec77f830d1db944be2ae912ea68b163c9a252eda5da0c92a47d1732b511a16342867922e54c1e2e595be92cb1e5c2ca8964a56f01f4a474cb789f24ada61eccb7187943761eb93068a8316242a04d198b1e346235bc173298d028e35b80a2a1b70d0c14890db21ba090a8bed2ef22f94f3629a93cc929f217c4a7539982be4e6290dc859243553062ea94c0ab935724261555f8f76216caaf566387ae4c1c384930d100a1d5c3699192acc31d642578752acbf1e4c8b3565b8b2a596ab2ec31b0eca1eb2b2dc8610f264602933c56d24cd59663a8874b0989595e33c843d08e1595638493f0aca71b94b0b56518c721eb2b27d1871639593627e8b1c9c9f098c727564b8dce31b2b24c1dd0459591e35686daac8b18c43d6442189ce10840e456438816101c26456418fea2042b1fc68d045d58f629d853905c558ee38c9616ac7320dc2b19396a3b321648ec55fb8fea20d2220c44109d533f6afd8cfd19dd57ee28795faac6f4a441174d2b8b96171c695530790ba4c1ab1ac6c1102158ce2ca916aac631a2c23a562f802e006c20480eb09d558b643283fcac572b7c1ac8af4ac5316041a854f98a3e53e2658c3c11961589e2e591acac4b1214052479fabb61e3430a879f2bb54bbe29b92eeac47172c40852eda5da0c82b10c6610e79587e810824b1f3d58762e59120ac371b5429184c0ac331c1c437561781c2585628d9613890213b295ed2bd15bd15062e38540ac2314ec29c82e6ab7f1fdc36095beac1f120428c84c6a36717ac8d9560d896e12ac274560b8cd61044b04c8f71281581e240851725714bae240851925d5581629092eaac0710ecaea46758cea11d2b00c6eb12a933f62878cfcabff0e2c66255fdabe6502aaf6d5ed12fd57ee2808ceaaa5b1724a9655f98a1654028f0c66323c157de3738be2a2771ff442a913a87c71ff41f155f5a74645ba92ed04d01811a262ef85250106459c20b878b08ea19f492e8688abe7159c49550d9a1b2212aaf8c4230aad57be240936c99d3143c2858ce8abdb46641bc4cfd89fa33f2af5c04502a557a61ae8afeabcf13cc0934375808e0dd2af2c1df00d121c6438806cabc70b0c1588ad2abc30d7453d51898f6a462263fc3b118fd577e47988c0a3d31ecc8f455dd808a0702aedd25b2bb341744154cb7877232daaebc201287d46d63d091b4abab038438582d4920324044964459886613d422c55d380c207c2a32d4652ba554168999504aba7568453f55d18c6618c48af55cf8ef64af2ae6c03f029d572e035845aab9318cc36d507b8a3641ea64bc3c1192d33660cd8bde99a3182436d4ccd999a143c27e8cd8999b33342808cd0ab8b05c43fb95c4ab8f1ab48335141a45e45048d355c5878208cc1c686c106f223c440855c3925e502aae0c6bb04c65282adfc38d102156f62928417098556ee4bb892f230d56e63c7925aab6f015c00f53058b164c12adac38317ad4a762c8929c851319845404239851208e290ed21d09854abe25892aea907010404b9483047d56ce29384c4ab631f1c1ee91b098ff0ed463f44218842155aad7c78f0ed9169e2d388eeab5b120428d84c6ab57020c095404b883e259c9c693ab00954a9627a92a4ab53455cac555a783b21f1c1ee8350ab4b0fd489751a78ba2469aad1c1a11835438620b859321c201ec23955a183420664544559f812604aa98dc58f26355676384958aab370e4c5ed55998a521d6aacbcb4f254a2cd2935c55f24d556562068474ab270d741b08adaa8b70f2ca2d52198f924862901c4f324050f8e42a83e2a2ab17548aa55918f3e1e3430a558f90e6222a935c93324d5438620490e0ab1b222443e558b8f8e0f7442855898f8e0f74986558783b2089aac2c68f0ea9560e1228f4899971fd43fb8cca8fab1ed41ae87d4ab0318a4349550d8baa5432abfc839009e444aa61c3290c62530aabec779101d53261588c6481b303640ed94c921860aa2abdc79f0f1a455a8d8c84b23622142a85c7f70baa542a004c009117d55e62228658a0ff147c83f5577810611e22b0c56122c155d609584df02414b1630092c4aae73fb41858f369ddf3bbc7988fc305f23beaab8c979235555be30386130f4d55b60f984410ca613c2ab5c653045955a632a81f0aacf181c3068692aacb4ca434954af8c1a1024308840b295d46862c591a09987330c1e38c9eaac70a44114556180ae03aaaafc3d726190d261a883490f860b92947c049251d109e9f58426aabb180c3048694aab701140e35559810608b2aabc045264909961328322aaab180c3028806aaa704d4172532b8f66492c331932aaaa307ac0f680650ca9028e0518242a69b18149a6554fa11a170a7adc2591eb54b6603c92d8aa9b55341e283bd1985553667183cb1965552e2b78571069d552620183fb07a6219a910c4652441) (ReplayFast.packedGroup 6 0x54b2b9dc98312164a92b9cd38505515bee3c696faa5471efc95157378b7e1302ad8c3df02ca063c2e095b08d0b0f4c3e3885b0d0a212a9a1d343269d5cd60c7818d01ba0f928b8c03f22e2053a92fc1650f7e497ab99c3df2a755cc69d584e6acdf42e4b37572f834a2882b96c53b26bd47963df858491d71edc3fc91e511d61372835c5df20d5412e3b2904a8d7316bc35c46738f7a19cc3f752d78f7a1ee482cc75b25ae1d6246dc8db20b1433e3ff90cf2699039e2ee85950f26039aa63c029298d5cae37d86b8ae53005c00e816929c15c9e1e983508d0b1eec2cb86850fdd5c961078f64a8a33ca470152e38f76291c971884aa7d717b4a2895510b724a528e2d4130f2617749f591c4a4ff0f6486e91590b8249fa8cdd19b0675229e4538186ae47064c0c885830b824d4a977c01b003a05dc97757218a3a4ae234cc60b0d315c7e9e293dd104924f62c9915f22d2107c49e514f874e453a8bfc5dd0ffa45fab8ec78722955c6e314873f0db55c66026845300e24d8c337571785e25aa2b8ac0cd112622fa9a4c4b1244143b602190eca10f18b4942428590f601b2103c63f040e014414296d2820718fc3359349210d01be02680290c42113c187810300dd437e01990dead0f04bcb435713809e18fc10481d6ae23176c9d6570f807a4b2ab85d70b015602c450e47ad8c1e1eb2b86c60f0dc15c2e50580ad15055c263b793a2ae0f038c4a35705a1221552a74c37f29d14b362cb87bf25994eb602493acae074a1c2e09274ae030374a6656ffa4621612b7ec7f91069540e23f9502a1ab43546f843b187620ef466356fb8ffe496a99dc5d907464ceab7cd40b0de2249c484913d0dfb1bf426b56f787865abab7ac0dd23f64e344b38120ade716543cd92d0ade3052c02556ef8f3658cab6dc6912db55bb63dd90eeadd746dc8b456e98bba170a8d7d1af03015b9e1e196e592fe4664b5756e38f0e1e5c8ab56e1876e54b2b4ec5c909ee5a72870d6df0b7e16c429291172b7a04ccb3480b521c246dab6fc5bf0b62149420d80b709855b761e186f10ff21372b6dc59708f1556e31c955aadb30c648ad4c65949a31940d28b8ca98f186ca6356d7821201b2b6ac4630d2d5b4e0ea93490cd13ea63d988369c273ea42298e12ab13176c20b84c0a9cf40947d082871ee951e61f080e910a216f42e084f10b0206528d0c77d23414f4e88c94790fd949ae42e9588a46b038c14b936898ff018414981ea986f423435693d2984f2184201433f8fee1dec1ca8361059e1ed419f859f29ce46ec4b7855f24690cfe3da8377067e49ac47643ab875631fc61b83a9184d31fe1d383af185101be47e888500dd0eae1d58c7e99a3180466856d1aa7e4902640cc8718560ef464056cf896e1b7ab66d66d219a212287fc6970d2a1efc87f5053ad9a414c807872920215b36809901b0e6a407a78dd3371e86092c78d520181be50028d3c779241648048d356cb82ea0632b64c00f05cd5b1e1e882e6aae7409c3e7901c9e5308441028f129dbb12dc05f48f59dba23d4ab9430d861a3ca217bc2f71e6d0bee17d82f1060e3caa17dcf3105f63f0a987c6d1261d5b1613e86f4ad87242489e91610ac620c2b60c7bf069958d62ec83a32c69478e43091e2ad7f44b49a743fd87aa0ff2b5ec3c32d5a23ac97956bb92fe4664b5656b987aa0feab5bc58d0a0a54349dbd073276d5ad61e883faad035a044bf56b38ff20efc4e7c2cf139e44aab58c3d907f55abe0b7838b29d15ab63fb838d29d15aae3fb838f02de0ddab4ec6f108fe156c68f5571a21e54c62e09286a8df019c0f753458f6a4d124bcc7f712f2203aa1bc7f7059e0e24ab850d58376249a7e9c8270fd21fac32491f29e8f02c47474f2d8da61852726c165031d292627b93b72cd6249a523c7bb109d28b6a98855722d212f42c992848e57211415187208a2b0a4c32690ac862318b4216430f8922113c208430b8e56134428a42f98c9a0bd686a81f100ca1612179c46b2d390676179819d05ea51bc51b42f5832e066c53042f385e62924a1b8a4685e728b45bd426b85ea09ac17c830d05e63bda17ac30b05ea3d1c17e8f2a85eb0bd41878f2c86173b6c76f82f71dc10be61358ef105f63c12135c31106160be47e9425380260034042424f849e094c13582551c995aa63ae82d6ad4f00340e256a58c3a06bab43c32f2d0d5a8e0fc81aead430594b33969f8b820652b4ec62d0d314f2e1ec93caad37249c89e926eac7344f448486e703760614b1c537d80ae4df2b4cc17303193c067808a2303462c92780c1a5034e286277ccef9060a0be47e54ef99e020bb477c5697825e0512b4ace2f08a64032825c31d209514c62cb8530ad27005400c80eead231cc439b9046ad1f04cc0bb4bff8b8e17242e68bfead1b509403a53198b1e4c6206dc51f01b55a2e11782292d13016c0f954c985765322b43c8bb105a50d42fd82d6a833186c229807528321042891c58f0cc2461c89187d2ad0b25dc4978df0ad0724a4b40d133260d59fe04e823aacfb130c26492cf0e9e21444334e958f9e3a520c3c17102b20ef40c356718ffa2154887555b863e556a07cc04d004603e403855158c3620e420888f71171393eb388e4ea87308f4a8a82408097164c0254fed83fe50e27e4c6b504813cde79b8f2d1fa60bfc7e44f379e6e)) (q (ReplayFast.packedGroup 6 0x113c47c890d06155d56436886b0fbe20aa871c7c321c55d3609a814eae932c94ad4cf01151206a4505513f8b96163c89f92569ec3024c08d84df00c23d82640c3ab1901527ea4f95a8aa2b00a4a8a541980525062a26c023289951e62ea9478933f17644cf51c590be4712b95c5252e9923ae1df88eaae4b2014b95527f90ba49fab91c3d92e455b363e396cc861f1884187534586b24d1206dc07b01b53c762e48f1ca9af14eca6b571b8d4e5c6a86fc62521bd59d601d9674ad870a64391562f881658baa57d4af02a925962ed8964a93f527c0aa54a5a94a0552aedc293215a1824a0f479f8bbe1e7a95ec5df2bb51f563ea92bc8843176c21054d78aee535ab0dc5df2c3558beb178154a5d31744974539f81064e7a8d2c079234956f62ed95bca8b70ee4a2d50b9a64207cc03290b8a91700dc95f5393806e025ca4552cb87ca273c1f54fa5808610bc25e939325950a861508fa4ace7288454381a516ad4eee5b08a25034a2a2a7b2ca131e2b4eec5744e0781ba59fa700cf151c02086410b8e069c033c54700821b1ec93c560ff820104063872788cf1103ee07fcb394f119e22082cb924f119e22086478a47ad8c061eb2ab7c00d0036027423d50b18386070430190b0aa1f59fc11d8175032154163db93fcaa072be45418b0d26c22d22a3eca2b26c22852a3cc4fb2a050d260b28348a7ff5194539947d15394836302920ca7371c64a3c52398b1244c28b0c2491f0d44d63bc939a9fe30fe41f88ff08aa3457c18f8550a23b0c6418d8556a12f55bcbaa4f25880e004400e814d2ade1552759c6f1076e20da4efc9270be526964d289de93b70e6c89a456389ee17242ae85630be64a348b049c380d6196c22d455b8b9211fc2ad96c31062249c2ae85f2937b1d0c3a080fd1d3126ce2e4847f0fea4ffa37ec7b70df926c637387b7106105560aa89a68dfb1b9c37e49af8bb652624d2c9c5034e276a4cfc39b2c81099e29f8f0282ab099c0aa89be8503140491c4155933626cc75f89bb0b1e17340aa85010be6249c89e8281133e270c9e5819b1339267e4d989bb02aa14044e085cd0b1e48e24b1c5ed22390a063fc926882ab26f44dd8ebf04ce26cc4cd8eb3050205542e6858f033626744d893cb09ee270c3fc87b312f6543c1df89a12e022692140c5cd0b1e27043fb838f050226c4a94950512510a060cd899d138217342c7840700221844309801b0c0e149c120909712c624a4a0589af2672267c0e297490f4a26d43bc91f91e4a2694b8083d1134210043a08280ae93101c20584090c1a164cac4847128d2100a84bc407081619c48998811231a1aec84b89b49d673acc4c3511da7964472ba2c7b32a1f163c3fc950e9e3f3e5c12c8f1ea9bf16944cf54aba95626b40d394de932706a44c956a1935a069c4dd55a782ca569ab41d74912514d0e3fb85e508fe4d0a4c5c1a10352262aa70cfa10496408aa56c3e101ba0aaaa55c9ad1322068c4e849e183422782977c779260a0d2c9055239ad0617ca88ec7fd25dd3e3e1ef96a092e3203c89989709f070f7c88781652d3d3d8615080ee9e3b162491c42679376099c759c1a51335099e1338eb313853b0e42d8011003a3b0c88e814c9d673afc8a98eb29d871eec42d85ed080e16542a885af10964d4c1e997289d7f5d6c4d64267aeb626b4133882f0c2218344c389a11d7e1c6c759886507f93afe4d08611003652b44ce89cf01ba5d12147d4ab1339099e41789b30c22183413786f10e4a26ec75985ef04ce031414781652ea653842cb89b5135e231e27e90d4851f1bc41e18613003a0b9c4d287b72dba260c46382330c22006c1378243051e3afc7c142678c22006c13782430c260074306801728020b9c4d281f304ce09d47c18f611d7f0cbc7c74eb3a95a2672728d4ad13bd099e75f8ec3065e3aca127c267049d1be637c8f1d04923942bb2c3eb07f50c3679b9765061a0beabb2cf3706060beabb1c85b148d5d8627e897aaebf0e3c9a754a7924e37c2a51d4a729455d6ebad89baaeb30eb4bac575d83522882badc1a713355d663fc86e710695d5e1ef91c2a2b31eec42c9158a9c316543df94e0aeab05342ab57538f7e17bc0b294e0aea316e42d98584ae9f16a42d59328a3eb16348fa574d816e020409546f984b6091473346f78d5a507a2fcc6f70bf21be2ba5c5dd22bd597631c965cad0b172cb4292e8ad035a048955749a26656fa995c1051bd52e965cf8ba1081e2e9288fc181223e48ba92cd22f0ef249624e7c9cf07aa2b4450881a514ed47168e2840728254a6e0d28a10a4571a343a94ab18fd248ac3a949cf939e0f5456849cf95625d241ea83d9074a2b1456c8ac1139e0f5453b51c58b2a4712558cab107aa2b5cba483d507b20e942e58ac515b21fdc949897f114246648998a7702de0e3cb55920b06f22044166876f064a04fc12b81809563309c1ea919f15622b541ea83d915b25d241ea83a514ee163c3da85cd158a2b4c3fc93fd12f62b24279850101064a6c5664ab1a33e309cba483d507b20e9456a8ab10b1e0d7c5628ad915a61fe4995574987a20f5456157478b1225eaba1c5ef01ba4d649aa97430b7605d42b8858305ea1824329974584820aaaba1c0dd26b20a94156817523bd5d0601d808aae7f177c8d949cf82de1fe41c389ceae7b1a343ad552d8792) (q (ReplayFast.packedGroup 6 0x1cd4039831b1b36051c0eb8d8d0a7e16e429a85ab10562d720ebca4f1b0a14d421788ca828f366c6c183ed149e001c6b38d851016365429a842f1b1a14fc1888033290a07d46ce88090e6a0ba40a3889b10ee23f447390bd06d212343e786df0e96364a039ca6503ea29546af8d81025e360c1f6873505d201cc6bb832f06ca238447188bb105a225416b96970bf600040eb407394ca295452780071ace087c1108d37121a364c0398a8094cb1cd40038d67064a18e46ea8a4e94ab0c446af4a5391760432527cd8504be351a47dc3f31b051cd639a88fb1a8d243629a85730ad211dc23c84b1251d23ee6c280071ace4e04465c2611b291cd629c853b05ca36046c287351b0a001c6b388b31abe05fc53c48b38a6a14ecaf5473585d6360a336c449213510a631f9676862305ec6c241fd8c3a07f431f866a821b09f4aeb40478c8e011a003c0071b0501ce29a8072810b114ca8a40478a7214dc31492d480431a9c38f40079b120fe410585350ae615a40428d370226008412e8d95085e001c6c68d9308ee114c55b40219a6e082c0db822f008e001e0038d770c9a009c0108535085e18a46c68627035e22c445988e511060da403a87cd0892113c349874d1b1d02160038d7710e2356408285bb0aee063429b805b006e0fe410580210a7214d412e8d95085e363401a8627035e22cc45788fb11960c44208848d010a19341118629021a07bc30a846f04de1a9c6c782cb0e66365a042c429006e15cc2b4808b010a047c23844298852188e04180be88532a7c540819b16650c4629a842f1b1a00dc224810d1b2611346c7811f1db9043602d8223011501ce224845308aa36349578d8e80df01340808070808f09746ca40218a720ba418282ed1abe554c6c040078396001c17494d714a9001e0fc8535004222cc44180070c4e188c30e8d8d1b2a364c217940d1a8e34dc016806e800f001c1978d810a720cac532400784b6351c01080471b1a00d44598883115a22ec00381f9039606dc086831100e634dc027943503a219046cb842904f63562214cd371b1a10a469b85bb044e19b48d184df0e8e1c849438113149d19b669b8d8d0ae615a46c78473089e0454529442981ee046c038844f1b1d01ce21481d100a201ca214c27b00e50c4613781d303a219040288d9705463562086cd930c7e487ca1a80511a6e01ce4388d58808f22cc44180731a8e011c45a892503f214d408683111a6e503423392431b264a9c257863f1b3636543e787370cd10c4601681f900df013cb6b4047807a011c69b8d5f009e0424037410d80e6351c01681f91b1e0c4401e80471a6e357c027810d00dd0c466c78d47116a249445988830b6e14d42d583111b2618fc3368449243a10a2336c73b0cd50c4629a940d062234dc224804f121901ce45a89251166220c0fc8535008619b46c787351b2650341888d370892009c02780728cdb010c29a93490962364c85d84290c7e366c22487cf0cd91cd629a842f1b2a010c31f87350cd619a422487cf254e366a010c535004214d46ef40078a6a001c6efc6270c4636346ca842f1b13096c6a34007800e22e445785750aee072c1a88a550a6a008629d96a3004200c40a78d5e800f15d42bb81cb06a229546c4833103f214d4003882d115a377c90f81d71b2617d4b518035004e3634a068d369bbf07e429a8001009e5a8cb528d370c4e364ca068d8c94ab0ba4176963d1b01001e6c4833103f2001c13c81d2800f362419881f90bf6377c6c082d7000e29526efc5750aee072c1a8961094cb14ec1734a5584f20742438c0370a6e14ec04995b6861f15a4a9c406f83f6009c18294732d45000e3a2874b0ea23cdc137872700de0a44438800304c2393c3a88e851c7e1d14745810728ee18bc3508a5503ea42440e28021061e08040ff8de2861f377c72f8491061d295626887271cba22de320942d0deb577c37a40039d2e3a7c7308e41020e134402888b728ee37a410095d7117e220c44980cf000601b245bc64100a239640fb942d117e230444988f3019e5b14046869f048121c6037874b1e6e098c12f8e4f28ee18bc148826f0ea21d2c3a28871038a07d452a8023021637840268a65206e3de445b942c9bc33ac476c804f14d3575c45bc8b700d9299680f804d011e042c26880cf111e21fca264a5584de379c71b8e091bda041c047805109a223d4a1648718ea251dc092829104de1d2c3a280492cb221c46f38e371c6237b4083849309a229a484684ec90e321c410b82011ecd21c60249011021621c48168f771daa575c027808f09a223d645f8893019d21c6227849314aa1a3c532406f8e8a1d2c3a88f370552093c326862f28ee08840929091038a59640058021008a07c41a188f500de098c12494db1f66385c75c8493020e085c52a406f9bc2085c7828871049638f4735806f1cd121c674b8e6f1d22390473b810703660244202804d025e21c2782cf051c913cde14b8ee19dc23c1473782471d113c16130824b1cc937866f0824b1bd13b86131824904be3e6a47ad5c1294209247c6456584b6098c6b944e389c613a2075c017003603aa271c5eb0ae6138c2e1430d813a03aa183cd070ef2341217dc8f51dc2159476f83071e090bde17b82fb1e6d0bde17b830c9dc323d42b282ff06063b82badc023121b0434038430f861e) (ReplayFast.packedGroup 6 0x9a61c7816f0bb20b3c1de837711da23bc47488d7114625bc18a818104d2204a6c1cf3905de3cba1cac50b276e4d3a0ccc395033217046c14d9b83c20d426cbc3bb158d0e564078d9b10060cac1708d970f7604c420e8199100a17043f985af072a20f441f8b25059e0e3c7e683bb269648e44d68a9d158e2c8c0c785950b02057c9d087df0f2e3f0c30a83570cb2077455a439590060cac1708131083a203c1c783951b37066456f4d9783322b7c6cb819910061704170832b1b05365e098841d101e0e3c0cc85c11b060b3c7e18359165136560a18b229b074ffc9438af49b0300349294c538336314a51ac40902aa5294075870709e1203e407813103362c4a407ca351536454c4074a3583322c22407cadd083a04c45898b17074217642e087f30ef6163c407819b12ea2a6c49992872b9e2bca098c13114f90e260cf8a348263200c6c082e1083a29e46ca8a8914f60b3c9a28a8d0f76216c1c48a8b1b06211c6c98a7725ce2a1409885012d0a2a1a6c1c85b1336200c4028fdf1f960d5c3988a7525223f6a1c4cd9514f22a2420e8d8114f64d14546885b059e172c4cd880307121fcc49c955f14ee0eec6c1976307b229cc0b8837711d225bc5584d839b0229ec6ca8a79151210749a28a8d10b6360a6c0cd9507a636048d48a8a9b032a246ca83d314f210742de8d810b965d8c546858f2c4e25dc49785f3230e13cc2808a8125722a126cac19914fd364e1678fd89b1f216c3dd91188263165438a81550f76200c2e085af0bda455c4a6813122d1362642e93509ae317042d7818f26d215c49d0441d8ffa107454748ddaba21d4c316862b22bd107620e8d7103321ff42e08b191656363c55683d92ec62d945b78d93160a362446e81a5031e28a40ab935920ae0eec56b4d898ffa2c646c78aad16ca17043f991991b1241a26c9c7fd1b1e54c45564d8f8ffa51b26c6c19b155936261dd8ad726b206945144d858b8216bc2ca91190fde191c4a64d83908e100220ec847083a360641e8400883b06643fe8b2a826318042dc85af2742457c00a8131083a4b226bbd5892482459a6b8c7fd15dd06660cc8d6b94f2069c57449238c2e1a8433489230de5359e028863f04f65b4a0ccc3ed03324ffa1cac2cf1fa906666b38a7d1006170494382e11ace06641ca8d6b229e29ea6b5c5c1250e20fc7ea82cf14f5359e6b381a71625359e0cc8395100617046af928705c2069c6b3914f15fd359e0d388030b824a1c1708395107e3f542e09287059e2bfa6afc3ed27fd33062ec816f235e482a55bc01d0022101c0a6949886fb41847ba4199956e0df43fe81a70332317a64ec63527152e26ae486de86fb2adc1be87fd034e33821becab7034e2adc40185c1250e0b843fe837d17120b3c6604b898b824a1c3fe8cc1100a1ff43f98355074e41a47e688ed108e0f8446f8fd10676327414682871d7a4b7c7bf4ab78ffa0df44018bdb17120b845e68355156d2e26a9887fd2b462e221bec37d2b3534e61cd8383175d34deb378350956f0b3c7e14a658026431a470c2972cfd169e3fb816f0b4e0de2465c8cb0e5a1ce46ec48cb9bb61ccc6eb466d852659fa0e9c27d03a51596a61881b065100ae01588e080130144004402b9196092400380a70ae615d42b4866d14ca00ac12f8d591b8a36e469e87310cb2077437b821f1ab603f41418a1115aa2b4c092874f0ce500ae532866d0aca232c12480070ae615d412f8d59212235846e28db90c6a34f46d8802b0e62071432c803b2bb634ec6ad810b2e312996124800714ca42d46ac4a659ab206fc3e685390a6a29943d2881b04be373a532c66d04be36e45328da486cb09f41b2466d9ab218bc12480071a7a19b433b90b28cdb097c3368dce90ef0cbc580466d8492001c9fc848d25ea34f432694770aca232c29a881b04be35e469d8d611b8a37240858023021a013c45c88bf11ee220c85e866c8acb15940ff82631b56159410081f703fe07d46b593e11a7115962b2825f1af1159612480071a6e21dc32685650a7214dc55b48779a6e357c43b8d709abf082c1078da89a6f09240038d371a7a356612f82631b7d351e2db85350b564a3c84d8465098d34f629c85370d5a18d430a4d378c9a34dc10b821b1b5134de3268d371a7a086469c4d378c0207d4a3a4ab78d5a4752471c203085119b6038866d1b61232e124800711c6098c12f85390a6e232c31c8dbf219a1bfc43c8dce91970924465800694cb1f3c6e448cb91960c9252ac2791fd9226e2ba85771135293e329829511f707bc473c0130e45238e124800711960c82470c25b04be35b2465c5390a7615d42bb90cd05ce226e14a829906a121e6353863110361b6a43bc2191ad520b626f87490e55202e22490de8e6b18f430c82190f9e43022fdc65310f10fce10f910c86cb07fc19781d38c82074a188c1ff065e074a0ebc4b727ed01ce1c68c20800f001c6b38073149e01040a3c5350a76053a039cd8511f636140a38073071a2c220a3cd851196051c0398d851b060fcc595881b1b39051e6c28d8307e6293c29a842f1b1a01cc6af8d9b0a7e2c8a039cd5f000e359c52780410e6a16e429b85350a7615d42d585691b0601cc18d8d9b028e075c6c6853f062252145ae91e7104e2d6c43187cf16b2364c15a82c50442011c567973914410c466af80071ace))))) (q (q (q (ReplayFast.packedGroup 6 0x480494396df0b763fb20ddc50103754e663dd8850a3bb02d48ee4d9d90b61eecbb1884b0e2a1c3c4018d9ca72b5cac8fd538ba30a2d2a9c3ca8726f3069c5915375a1822a1a9b2c3d906294d46074939529e94d3e1e890ca9b3b45346ce534b90b2486c18a5347ab862612856c29d21594cde1e891faa5c30d141a3966ea507427c2a847cbacde19543e54caba7564a0a653cca719554b56171826a9a73155c2cc4ca79a722ee41c08ca69b2b365453f4cab994632ac1c78bb0a3ef037c79c852123ee4b260948037024d4abe79c938302514a9e9b684812485494e38382d581be148427682d50b7e59928fbc0df003e4e64a65936ca3e3453c9e14f1f8f6a4c62126cf1f23ee09348f851f7a3ee3cfa34cc6050d314946101842984f6429421452438016004c060521f809e18fc9b251698ada15bc32c4f699f3a0a0c75a4f39881645a278bc25f1f3139d678b8fa104be39d278bc249048e3a3a710c6ff054d37f66fe8e2128ae082c0fb8f689bfb3ce410b81ff1bfa515c78b52139c423ce410b8dfc9c4308341058e20a3ef091c78f51f1848a3e5a791d51d048e560a274c409081613a40aa4f1b9e364cdc12382611e4539f68f8825f04c239f28f8ce7904c63fa28eac0972186472e7e48828a35f553461d8c41077e3182894c097225146a6999870b014613aa3c5c78b0c29468e04e8126a3371bfc8664f199e323cc41228f869e33091c12c8f188f1717743ff878b104d45a620490b502a9454e85281d29cb7454c12c825f1cb5454e747825b1e913fb62cc966e8dff1c2c0aa86fe9ce73fb4a928c2f078631826a6cd4d1d1a09247cf4d4d84be091c7394d499a9a361c12f8d489a9b09241238d4ca29f006400780c0a25300dc06050f584f63d72875c8d714f1431e29a96e8a183066c55243538c161f241a950bd8076048285dcaaf03362a4285ac52109d5425e01d9324a0af025ca4450358a1e4c62816c8a103013fb6a928c409fbf02e495f80950321038e071847a9fb748040aa91fa941f283c1b18a26869307641a4440190c610027ecc16f1f831edc7bb4fb381be548a7c2c16f1eff1ecc7bb4f7d82de3dda7bcc23b2cfe02840c64f778ff208cc1e195ed25e53cde84684c89ddb17742ab4ee59dca3b9c7c882fd1ef93b967728eed05de3e12772c30905e23b9279ad73122bd3cce122825b1ce93be6353873f21e93b8e007813b21d5360e77c8d831dc50f361e68b9a9e5f085c79a4f278032003c05c4f0b9cb609247934f058c7242aa061c0c304753bce1e183c516ed3b6677e824b1dcd3b569ea825d04b63a8a75ec60124a13ac600a813725913a5e3da91228d2b18bc34a4e778f8e05941a88e6fae060a840c9476190061d84428497982de25e218ac7bb062a212a735c5db0b2a457a72fc217041a3cca72cd12b071e5afa71ec35923ed38de0a185449bdb3f045494de3a3325aaa215cb9503422e3a091c42b0aa900f62df85b1016e146c06f84c3007a048a6f0c593010214a49e84ddf81be049a6edc48123e132c604191288e7b472c39e4c8182a25d3419143c7a9da08f21d5c3ab190232c41dd83c7187d32c66588c389bb341348854da58b2e1eec42c92129b3b4a443f44d938636549a077c09d01dd363e544850b15153616300947099b333646244d119a22069c5f84d778f0a1db26b8c5df098d3286011957e98fb04dc0b44ab785ba1db2525c5950b09203e0d48b9c8f4f177c26146f982aa1c7c9bc871a8c6f0884150446d9a2e38ba20ed4c508da16245b14131826206641eb83fa862b04c481a819884d3200c4029157270d04c60cc880f0262107440187f30c6e0c54134819b0df20b8491c8aa515fa2b3c1ec934516b6216c6c946f984d20c5431b8131083a1fcc91c819b0b820cf69438aa484d30c540a886370332203c098841d0df20cf45ab8aff02861dfc3f98268867b0f4c3fe8ad116ae0f040a1833d0f52216c78546f98b821be49438aa68df30c540a88637033204c4407880305c22a9c5688aff16ae0f6416783bb02863bca18ac6f9062a2a9c18a8637033204c420e880f02de17643f985af14961e9c5688b63078246b44b788e929d5292e18a8637033204c420e880f071e05bc2ec8aff059e0ef49a38b631b1e1dbc4bc43158df218dc0cc8131083a203c1c7816f0bb20c546d28d8f0ede066c54c8a95059e0eec4bc43158df218dc18a819902621074407838f0bb220143fe85bd0b5e1e9c0cd8aa91556163cb13839512ee2a8449791870be62a7c2798d768f4f2adc97046f9ad62066231bc1990b5e17b46ce83d90c6e1eec42d97631b0a2ba46ce8dd90262107440785d915ce1624b4193748c6f36746ec880f083a04c42ec863715d22bb4573858f0ef259e49ba46379eca06646ce863718fa16bc3fe8a4b07b2203c40188050b824a1c9da818f032235c4650857125be53dc1dd938d0df118de6ce8131034a16bc3fe8a4b1bb206641ec8131083a203c1c788030b8216f45098aed276a163c0c78d71072a15c49d287a70c6e2b8c9c684c89bb30c545754dd791da2a9a6c2cab71b0936a6401880522964e1a6d2cda5154e2aac9a28a989b4b4fcc0cd934715fd367646b8130949700740088407212d0d5e1ab82cf1025235e46b8a9691db066c0cb8a2291af066c57448a3834a292a409c3bb039a466a18ad2a10331) (ReplayFast.packedGroup 6 0x329e1cd85d30efe44bc97b4545a63e1512558c707237d28d680183ef1fdd06660cc835a87ff0d341ff822e92975a9c11f484f87c21e449b4815501c51e461f0939b01d2160c0c944a5909e21342c1969e87270f84155435b834e2d8a163c4a5096a170a0d1cf1b25e2393a0ccc1a3058e21641ad831507da06641ef93fe83330d6c16385d3072606643b781a715d22bfc58983138f22050c189479195d20d5457f419987da06649f8870910b24a7c0d394c887270fb40cc93f10e0e05541c9879123a50d6e1ad8d5e8fc7102c51a435b858e204c1ad87e30bad204e42c83df2e664d2c383815486b70b1c1ad82c70fc71e548e9929686b7390c65387bb034e2d945688aff1626252c0b787f70ada15c41ad87990f121f8c8a593f1156217048b9818d285619621adc8590fd24a7c49c8abb22de0d6c166881295634fc42de87f30f76216434687ef0ada174c2998b13144605bcb02875915622d34293896f0bca4ad45a04e43a94a261a653c3ed22b24ffa498c60b1c85236e38c815522ad157e8b9929486733f0c7b183391fc10e4e1f68393194d0c4e1678931062623542af855d11b5335e556819714510b1e1638ccf87da3c02666cccd19ba33346678ccd09fe335a59ac4fd1669470e1198ee89c87183c38f42c7834e357c7218b61058e2d9491982b915a10b1e57f8b13074e0b1c6fe8ad0a183037cb0a42c796260e040b787bb0ba614cc1f0939b169a4d0c1638b40a0f71eec3cc878922ae214415681dd22e50b1e06e89bb23f602dc090807f058e2aea72cc0df20f5390e0d38b1307be470c5b28b612e022b441d48dfc9bc7037c0c9409f8bc2027a2ebc38107362c622b0c47f09f2175c37485e702de49bc3fc856096bf035c0344839917620e25aec0e920dd2d6e06d938716ad2d663e1834c9697567c0944afd9bc625fa573c5212a312b3e896926e936b163c1ca484b9c86041c74c456192fe260c48d890b0ac10dee3dd92e6867b1edca9640db950e2c4406d8b57184e0cf4860837b10962b9a1bdc85b26c90cf65ae89b5067a2cfc8608acf16be212c57e8e5916b20deca36484ba7164d044254acf8f76216c1ec9353159e5d8c402926b0b0e473a598c5ad0b7a209a567c3d924352a96098922281b7036c588484ba7aa2b3a06dc84b01b6467c5ae484b950e2d5c06d841d067a2cfc5ad8b5916ba4ecc493913d10962d7c0cd87f922564934937926924aa2a9457e83a5159e2d2c37281652e024d42425d19129da52621ffc2d92705036e5438b1107fe2d5c19e8b3f0baa10740d287f7144249fc42e92d1218226d45ad8afd16be4c5c42583bf159e25ecb4e84f30a0a2d2c59880df01b653e435b92c9003d4b469d5819b2e022a9293fc41d24d50ffe5438b57083a4b4419e8b3f07fe2c4457e90c10fee54344b788e9227a51c48958acf24fe2d7a968c33d167e2c44935c38f072a2d628e7c7bb25a21fbc323914ca1b33fa412e8f30a197273c1fd4da99b5243627f6c0e903250cf6246833d16ad37f60b785d928ad3676b3692949b135b9c93747fb90ce100a19ec33d150d16861e8962c887316843fd891f02b610e448c4d2d8b5e16f4261403d82e600f400f4ab98f665af2342c11926690cf69bc833d16222cfc3428d2d2e5e2d644da8fed0b9a58ec5a58501157210745ad90c10be64ed406e8d89125602dc59888ff02421984ae54ab9936a0f5c42d9763062a1c3c38a8d9d229a1be455c87e90c5e37f27f6cb591fda2d7a425cb5f0ff2212a7f6c19b154a17347f68afd2e0259ca7f6c7f9136a0efc3db93fd166259cc6c4c3d527291a1619e85cd167e1a1442e83d70e12213c2bf92eb02aa1f143d890dd1006557c9358b5b293e3cb42798d890cb63f5caa393188d0b0cf43428d2d83364f5455246858d0a2c4419e919f1a5a212e20e85cd136a2bf45af932d26ea0efc0d283d512f6288427991fb01ba4b22342c33d06f721940cd83fd15490cf69c38acf239e2c4419e8b3f298a0dec3e389b521820594b938fed2e5d0dee1e9885b062a1f1c1e9885b10961fcc8c8816f0b9a26d45ac8b5d25ca1a141c785712a8a2cc41669187124e23a4865827306f553169a08ace9a5b1fe43fb8d2ca68317345ac8b5f24de43041e1897f130a05941e89199125e432c20e85f3034a14040c98a2101be2d2a865d6c1059a5aac8658b5c867b473c588833d26f13e9e2ef94a326810cf69c593ab10ba5b343e383d31096170456782331f4e0f0419e54a18716544a9d5cacf16be2d6c1e187f92dca492a9c5c86507ff066c1ff8aa4a6835bec3ca93aaa39f2c4459f9341270e473c9c5949982de17345678afd16b20eec86093cb16ba515eadf88f12d594e2e20e85cd159e2bf45af8b590776430499687f927fa25ec0d28b310a024e2c51051cf95fa526442d85cd159e2d64a2b91cf16ba1fdcadf88f128e1515e42d9456a9332b3c5af8b5928e70eec93787f92dc9473e2ef87fd239d4d069a0938695cf2b9c5af547187765aba9a0cb112e5e51c457e885d21825c8c56783d91c0e4d02a38cafd233e2d7ca36c16f0f6e2b3cb5e8b5ca8af515c573cafd26c22b9aa2bd0c126ca2d7a9ead7012e5d10061e78400a5ff219497f53d182624fc29e1c6831fae452cb334f2d8d9a3cb29dbc5232b094eae42f894f0fd1495e37892569fdb1f1c0b285ef276a)) (q (ReplayFast.packedGroup 6 0xc5e09f93c0837306e41b18316832f288c0cb8a231d8a2a9c3bf9001133e2d8a3bfcaa70efe2d045118ec516ce2d943fa933b12ee241ca3c8b4d123e0f440b28fed0fad422e1e492928eff288c0cb8a231d8a2a9c845877f16ca267e9a7891e8eff02ac5748ec5133e036c0a1877f19822c4a4cfcec50b2a176c48f83d1133d422e5118b6320032d9c3d98ec5123e134c1e8936906920af455d4ec581ce2c926d7cdaf16d61b1c5a14daf8d821b0c5a34d9b8efe4c445b74d0b9e860bb47e74cf79a161b043618cf69a17342c3638cf482c34e8c9d081612d810a96a3582a49abf065c5364ccf89fe404a4dcc865253d26de43292a2869b05941e887bf228a4da492a834c8a3b1fd43fb8ce6890f147424384e4933f0594b6093a312f34da4845495b8fee44c21a4c3d506911f5e0738b2516ce2c4c5b28ae9154e2b441e1895b02ca0f443eb80db16c61654b6082cd2d5625e48cc876f12fe4604937886516c1256e97b92e90aba357c4b7491f96ce2bfc95a8b128faf1dec3c1c5d9233917fe1ac91a08b4f1f246cd437da04a0df47694567826256721cbd68f0b850d6e3d992fd232a478219dc15501be3ce4a5742d382ea0652168c1d52bbe1bca11bd1390126423c1134235817e176c9e641a78ea208ba0adc1cd067505068b5909e81cf0fb49ff81a7199e169cb808b13072e05bc07383ad0ff20d6c9d3897f23320de411b823506ee26044999133114226dc4dc8ccf0b4e03743d985e72bd22bfc16196b305a20b4c8b282bb0492092c55d899f26ee2ccc2c892dd0fae186432f85ff12b61e0c29985d30302050448f815b086e159a6d6c7f52c69169e1ad80e70f660e5c0d384d395a23df458940e78586039c26981a707da2d9c5b096712b6249fa269c2c3034e0e5c6678b6716c22bfc58983a724fe03741f091eb0e120e6c5b29001046242342ec8daf1b5a3b1457384d30b4d49fe1588ad083771b9c0dd52618e920492269c4d316990ffe0b2914307fd47660a585db2be1473e15083509c43077471051a18ba6050c8d0455b89ee156a8cbc6412d89110e27484428ddb02d43764e7787be39da8bfc3ed2b513ace1ea8eb296af0bbc5ab43e3a33e0f8a8a5c8e1267d175e20485d686f7216c1bd4d778f7235da89cc119291521e63a08878a2430c6ca994be581b62f92867c0432691039e3e680e6a12b1c0437d870702aa1852759d7012e852d5e10296868f87433c412433f874e0cfa243c57f0f86121a072c01f01ca251a4edc4d112b30a3445b4921aa821c7a485c7372039231e1f0819890471bc4b9d8eb28f2f029c35d960e8ddb149c84a44d988fe13621adc0e706b5175e30386130bad1a8e1ef93c287371c24a564381a2e62142134c85522fd0666134919681cf473c0d3819916ae26ec1c080e7034e2b441f693ff0d462d9c1db85950a6a17bcad48809073617643fa926112fe466489991210ede1bb457f87bf02ca49fc589816f10460dda376c1a715a20fb49ff86a316ce0edc3fa95a924c225fc8cc947116251a8e2ca89bb23b2187e42c87bb0f2e1e6c3c3914b27a10e060d389bb03322d5c8e7838101cf039c5b24381834e0fb49ff91cf22b22d9c58987f9070205bcad49701118e2bfc06e89b7137206645ab85d92272276c95a936112fe260c45091992266242c1bc8377133e1a8c169861f0f02256449086ed024e029c0c0813f2dde4cec5a046ed8a4e14a42908b4116662d3437692a4824758cc091534181ba0f840c885b12de94c7e0989654a5f3059c0ef834e92f317644bc497d810625f2972c7bb10b24f449728da4a5cf1eec42c93d123b24b963cb971ca5a3055429084e88f2f16543cb867f0fcd136627a84d8a59b236cac552c3a29a4a7a95ad36115d1276e2ec89daa56316543cd96eaa4ff1efc2ca93d29a6f1efc2ca853521e234da8fbd45d23ed49ae378973b1a3d158e37885632dc149a6275815492bf462c4af5255a1164e8a8edc5950f26476a8e9c7bf2235470e29296569f4f459c34b4f0da14e1b6a6afd13d2459329e0aa9384833306641ad494fad3247da0ccc1991abd231e1d983ad1965208e16691d28baf1bfc20592f902a9123e337936300e90c4e37888c68333473c0cc81a710be14f458983810bae0c4c411879502a22ba40a1894f259a123c55d494f8a7a05445a08b332586103c786482390be0fb494f8abb2b525c0415b8ad086272c4c1c085d315fe0c4c42f929f05762aea2ebcb13070214f41f685d702ca3e9c0a88ae9028656a4b80914315a208ec8e145d78702174c57f85d706271dbc3ca831315d1175e2ef89bb10be0fb441187ff129e4ac4ad4448fae3e06e476f41998332123c92a81a716ca2ba458983ad194d123e8e7819907da123c92a95a9034e2bfc5898b652e021fdc1d68ad124c2175c4bf5261906a347c37282d51699175e1d687f702de4664a74448f8ba614cc1f695a9034e2d945898b670fea276c89c816f075a179c3db897f123622848cc91332d56267c166848f2d7a2b42247c76f162605bc2eb85d301ba123c0c0813f0649123e053848f024e149c5a05255834e2d9a8e9cf01069d473e1619165834e2d828abc291044d07961ed834d06a20b640f29706a0eb048483a807f270648c4b4c512f8bbe459220cc4c5098e10649304f018b0a1954a374e4da2ea1fb2721c3db1c99) (ReplayFast.packedGroup 6 0x2f6350872d005218842028053091a18bca3f90ab04420ba47ba81b1021a190413e88b9118224ec49b889511ee23cc3648411082a1bcc404877508a214f42e890270a8a5974b4b8fd480ab38bc02993c31cb63d241068027091a12dc25e9017201a0454313844f08223c8c47e888500de01c4769804f0dee3dd2029c78b279a49fc05e86350076118c80e8053202e11b439d8055066e424c806845f038a020c51c8a3f1cea13dc3ac91a914750cde02a8e8f00a6405c231901d017a1e2c84f8495201a11345f8405580a6118c05e878b279a521431184ee80a7118c80e878b017a00ec9e6863524fe37346e884f32836403430d8b911d1e00bc2968449272a071481281f5043e1cc431e866b1eea3fbc49f894104fa22ec47b942903a601542098053066e1624af98df08a5b4f343c580bd17223a3c231901d007618d49ca81c5204a07d410f863d1eea09f429680f7023a3b4c20193ff011e59dc02881832e2914b69e680bd0c6a4e54812878b0076071410f8f7504fa118c80e8b911d1e14b42668b93049228c447a8fa11da6100c14b8a35146d2e4e3c593511723047c05f4463817a51dc3c540bd9cb602f480b8f490f1649fc01b8463203a083c27780bf0182020ca7c8b9089df405c80e873b0f16345c76993cd24fe5c3c806844d17e22fe481f87590e16524c96e8b9e88c71e2c68b80bd202e3d249e680bf1ba6118c5c991011da6405c81284ef0e6630325c9c78b01063b4c9e6873f237e409426893491725374e3c5927f279a02f480b86291a2e00dc6e98d132516453c2214dd38f16345c7698037017a405c9e6927f0e7e4094268914f088640fc5fe40bd8f1602f472d478b9c5e4f349bc8dd31d1e4bf480b9385270e11d4203928f0b2611e421e878b0d5a39d29c3ce2f26f2374c74792fd279a4e1c09293d39cea4e2e04e9098a70f405c9c2810b24fe28e42858a3f0d1e4bdc5175385a13e4034249844f17e14bf66e99379279a4e1497e8529231d4bf671793791ba63a3c08592fd203a086c9e68635131228bc9ca8e75204a1ab499f900d251e1e2cb24823ca70b38bc6e98e8f279a4de431a909f201a4bf480e9395204a4cfe398933ea5fb4f343a6918fa7f239d26e9d3791c5e4f349fa8041270252147d08e7b247a3b4c97e8dd3202e4e1423a8fa5251e10f43c586a70d521d648c786de8f1718d43c586e0a70b440411090251eea1ccc35284d1232d374e97e937927ea3e849e68041247a3b4c13a80c1012a52140fa80bf0c6a373c6e98529272a1b7c36e9025214e4fbc9d5901d0442100ca6a82a917394bf69bc93f51f424f34020923d1da609d40608099017e38bc93f9385202e4bf45f88b9f0a1640fc5738bf8a70b427c769948503ea18d49ca902527564e2c80e53799cb638bc9e9938726f24e1423a804323fa3c8a9c2d379202e3d2410693cd24fe18a4791914f248639ec04b94930d5a007c36e80432672580c5c8cb9109ee2e4a9bcc449279a396c7a4820d004e046c769806f10f6221445d892526f2407430e88e328664e1479153879cb64e1c80b8e2f25fa49fc5f8903f27a64f34791932f29254e1e9e993cd1cb64c4408d8ed326f24e1c80e53d3817e396a9e6d3cd1d1e098c81151ff8e8e47fa9e6d3c327ea53829e1d02304ba3d229e0c73b085102f601b811f017a3c8a45bc4d1116d4eae717900d2d2a4d8a9cac74325154e2e31a94850e9a08849fc928b08065354a7382a9158d4d8e014861b00de4d8ca1953879e921874717820d004e5a54037887b110a3c8c45d892511c650cc9c2cf75222a40929bcc6290e9a1b743568f22811300dc08f8088a6eb100ca6a8b26a6cb010412580bd1f41465e08695df232d4d4e3949430a1273a3c80b81111cea51dc9fc901d0eb2424c999808f1da523d604788e300a223d29a8c10f1d1d4d261058feea3ff191c11291fea67f086c08582491f421ab401184530c3650cc90f89451eea220c07c941f1da5424e22684930c36424a988c63325094bf622a844f203a421c8064495892a124c811970f201930362688c0ca5ef085c7f752dd84ea3e82321ccbb1926073463740558c8601540ea52a389be41f25deccf31a02103c67648e791ce17ea5cdd5f717dd0ece5cd8bcf17ba0ecc5de4b9b97a22fbc1df8bbe875f4a8c1d78b9b074e2e62951cbd1173a0eec5df4baba5460ea65d583a9076e2f725d5cb9b075a2eaa694d69520390ebe1d483af1779307e60f86e70dd22e8a68ec6b525bd3456a0b8d150a0e34721bbcd290dd20dda694cd290dd6327a95ac3c1175511b60888107022a11b2144c2891519307e60f8bab0dd630421bec27104ea09dc1be52a3973a2f441e18beea4ff100ca6a8be6a49f1754b20446d9da611b474750bf814642fa8f0c6031c694676302860f0db5465635a8806a30355bc84c5165a8ca30fa898cb230ef22ca257ed12b077e2bf2865d0c31e4540063618e889fdb3f2478d4f3b812e538a762c037249e02e264dc2b52195267e3018240923f594c62c44d381623a221bbc6e71935065e0cb8ec516ce247c1bb8b632d6a2a9ca338b13078a1fe456896af233225fc93794b516c10dde58987f902de1ecc2699701079e2a9c1e2950912fe46641bb8379059a08c4124824504963a0479d938106d5241ea338ad08faf1b9c5a6477f8c0a5c321b1d4811e45))) (q (q (ReplayFast.packedGroup 6 0x18863df89448427084c7f4433780164cc2168c40305a108de08d823685a3408c0d882d1203a408c39b800101ce3dd419b81f50c424f0ca708edf227203dc2148ed28c433b3c168d0230362408c1688739202e1cb481283370c421a1c33d868d2786538476f93f50d664bc428d89370e350b4619b86210d1a408c5c981b10d220004073868d19de3dd481181f505a24f0c76982251c5e538476f93330236409480b827d0d4213f402a4621a04606c4811833703ea21cc393872d0e72409480b8647219e40349e182251c5e421422486211da64a8ca70462180521884037887d11ee1b0c20848739eea4f0c9ba902305a23b4ca708edf2666046c3ab42d18002039c0fa805104f609747a482251c5e3fbc12581011f420b2c4668873021a0744812833125e20a64801428d851a1a841684eb59d9a092c75a4f2b84fa3ca6852810c88430104793814d08413b7e04b908e9d9f08b419b4e258ffa4702252c4a51a192ea687d9748946329640738a308c2f2ea40738c94866f3dd419b8edf203a080c00080e720461cdc712405d8116016602c805c866f408c76f875b066e3b7c80e82032046185c3ad87271c5e4f0c79480f72b32149c84f900d2d2a3b3a794cedf278638bc81181b10eb6010480e90231e524afc7694f29a6ca09ec24684b11de302148064edfa046098c12e8e8f28fe3d22767c029243d38962018c709ba7080c0ff8fe69ba316c4b9b4637809e18da07dc0fb1c7e03fc6f24205840a3fa26e6c1c30382180c9894d1d8b2a165c84d4ca18b5e49ea606c0e715152fe62d892ac89a71b1c2694b9798e2039c5cb4b939a06039c60b4b9187c20672535cc9301ce2e9a525c06521fd23ee32988fa947f18bc85b4a25944a067c55442e1a1361302143cf6d1f2e0a1c80941fb84ca0b820fcc1f928a23d8a0fcc1f903f63ca479841f99bea07e470d4941a4ce5b6a10ac941042a3f9c0fc8f40947328e480384551c4928e6226844f1c510bb610e8f2b05de3b7a10ec2ed060a3bc210ac203128104260848f411bea08747984109821208441098e2882133f9c10a8e1a81f703ec0848dea83d707b40f586010016071251acd1d2529251629a8a4a92833dbc78982131ec524ee14c8198926f1c640aa829925c5243e009800d011522263c391188a5b222429648f9900e550caaa876b064a42aa45bc5ef2dfd2256918819489975b34265488b91163ad41388eae911709d487a4889822a042c74247678ece5d42059c0b31c4e041c6f5488788a601ba3c5c76b05cd1dd601d948c8deb240c1a742d18c820b42364c0410092132231bc02300e10f761ee953a8c4b183c12045458056352a296cde50222379a277c6a113b512561018e0288df37246d8853f1ac111b62368e29042e3f9a236c21b0432386a231c1132655117e7b4827704ea3b3a185c25d2031075608b9010817b114c9b140b3822a040476440558c821bd4a1f40538596233443f806c8003014c2468055061602cc80b845f08c600ec31a80bd203a1cec0e281f5043e3dd4000900d097a3a3c73a811126663b4c471827b117623241658a35053254aa000c63f0e76186c226866b127e250445d88f711c6104476980012666075205ec0bd08c71144185445f8166405c1858055204a1ccc228803b0c6a07140fa821f1eea09f42318fa11cea1a9422f44638c6a00ec0e2821f1eea09f4a3b901d21863a3c088938b1da6134447a4451a196396a059c30b00aa014c24684af096e4034747802f08a200ec31a8e7528ee071480e821f1eea118c81293331da6023c07e80b311c5118e02a8451061618d401d81c5043e3dd40fa8053096e3a3c257900d005e12342318ed3011e03f4a1680b3ab1e02ca231c30b00a612dc9e944518616014c25b8e5a8447088c28a430ba0460c2c80e873708a21d6c20194d517d1117e45b91391da511468118055066f06c49c994e086174f0c05ed47700a9023623791fe80ab014c2468e2f00aa02f41859017022a10547478e750d5a023480e821b08aa0cdc7699333283e40947ba827d19410cde011808f01f25634059408d9c5e014c02a80bd0616405c20a8e8f004639d408a848d066e3dd40278201011a409439f93331da60494047827b0166222c443887f111a5d6c06784ff09fa29aa046c20100a610547478023022a1234399810d04fa22e445d8889119202cc165808d011e420476982971469105608a848d097a521480681f5089e1054a0c901c882b00a40fa82211fde3dd4027807110f621f445d88f7082217d43129435204e0cac19790a11fa90c2e31a8053091a12bc25b900d1d1e39d4014810b0d5a1054812874326663b4c026808f0166222c44388f9111a531c80e830b0c8e3dd413d80cf099a1be414c871e882b014c25b8e8f021612bc8068029091a4cfc80e83371eea043445c88890166023484c43378c6a0884859430b8e7e191c35386350c6e088486b906f0e3e0a7c37c41d583aa09c47d040bda04602f40d8c2631d1d02f6811805529c2025c8ef8e2f0362405c08a873900a6123481286a1017a42440fa8337203a185c22a9353127e251445d890f021a0c2c7ba84138cda3b4a19bc1f5022a08847ba810d04fa465c45d84d111923b4c16588e1146906c604b8053096202f48ef9024817b40343108e2f00a6123405e901d04365a54a63960926a5) (ReplayFast.packedGroup 6 0x335e6c68a8e997b29f461ec19b15350ef661e817103362a2c53d8a77077a515a61eca9514e62aa461e8a98996b216494f4c9d834a286264ac755108a1d6a639d40b163931c65d48a1898db0f840c881930b82160c8d84c6981ce306a140c5cb0501312636380b10bb217cc49489052266167499d48a38336228a1c4cb7907122f5a61ec3bb1bf92e6e3b7877923b2036a1e0c3c12d5917562ea934294c7037c72c85810325237654a9471153117fe42e870921ba0f5c98681990b5e23722e7c7b50bfd126620785cf0931294644f8180949f1fdc0b7891c86ab29e41aa8a7a93cb0094b4b4499886612621a5c7790ba24c141a5937e85a330f4168498d97362fa249dc835106e1fd43fc87b7196922366a082aa90e7041c51047c3a05a25fa3c2c66117811be662480e716f91bde8ee84c48d2f58ac82745f5a8ca30922d1cb0922562bd2265ccd7151d12960898105021e377224fc3c5078630aa214c60327211056612944318d110463fc95ec87bb2c241df8af485a30b44a1e8cbc85a3516c16840e3a6d2038a1d8c7f91b110b46a208c3884e3168c2ce9203093d08dea328b8483af1b9c54241b192fe44cc92740f98ba255f2000ce2f0226075c2018e2f0002039c07c81b11eea0a848128237203a086c3988c70846f03e40eb81b11eea0a848128061080638bc00080e728c2513c1ee92f718e2294463980e12c9506c607c81d7080638bc00080e7036208046388a51046e407439d8731202e409408d920918c609c48418fa0846f100c00080e703ae38bc10080f9036218a411b83b1202d08de0d886290002039c5288c6f05a240940cd827d184a037463140f983ae100c717800101ce06c407c8237203a086c6388731204a293c79194851ce908de71792f7046e405c07c81d70806000407381b118e231bc52887330a0240942528c6c846f075c0d8862901f2193434b8e2f25ee075c201800101ce06c452887c30a4a52148c740f99c5e3b4c02681d70806000407381b11eea08046388237203a238c39d8731117e405c812888301f212dca42928b1e9218cc013969500e108de7178f750402100c00080e703ae3b4c13d8c6313ca06c431487850d4e191c9f190d7131a0a6420885f50df1075e717811303ae08dc80b901d0e764dd20ebc1d70362105411086f71e4510560d88629046e405c0eb81f51c5e00040738f750763491c20a9024846f075c201800101ce06c411b92cf204a0ec480e87311a06298c08d8e8f033609246288fa101ba420a1d8c1d7036208dc37b823704423c8a11bc1b103ae4e2c11b8e7485a31a9c32384df1a4e1c7a0ebc4031c5e000407381b11da60404168901d03ae405c39d84551a06298c677812508ea12f47d28cf5087654020ebc2d1203a38bc7698101009a07d4201800101ce06c40eb90250e620a0c9d58d03059618cc25788c9111a49247d08091033603320ebc3b1099606c435381d687630b4480e8e2f1da604040fa800101ce06c47ba8c9d04f610a49e08731202e4094778928a85a33b4c0fa84030002039c168902505061e141108f230f86405c39983b119291f0e0d88f230d5a18a472d84b70db91e167699025050606c43148e2f0202013400080e71eea50b479488bf202e220c44991ff0f0a1ab436e84b7289a3a3a3c2c1b11f4239d404884b722490b461688f7504423c8c265c295099621ca168c64703621a9c3148ed305a2409c4c686152e3644043e1878520be08f4837893b0e35263632381b10d4e39d479190b72e350b4632381b10d4e18a471781010806000407384110d265c6c88085df096e12bc1688155225e2632924c1b10d5a1b720ebc1b11cea075c7915125819e133429540f99c5e3a3c72d80f921225a522fad0270d4e41bc21d84eb224a5052208c449040206c423291ff201a21ec43e8029117623dcb3b85f5082212348805247822a09f4794441583624ccc9458f23082a39d2904c29b1ce93bc624684af1de13ca63998f28a3ff1124232806f005240328dfc00f007e4b5268aca391a2933ae3008cea91bb15bc46e51a983260672892d1251661129635386292e36194c9f184a521ad33ae30486e0894b147c9248597204e16b425249f193e2141427b8ceaa32f006c12150b78c6a4e0485b8614a223039ca1350ff81ce2942693c2a30df134860738b269a3704649be493b8e32055449d4d139a26346c69084f51a4d43ee01d812aa1eb3e54774853f1f3d2ea68bf8ba8a16f56443e14d15a01e389c22990049a1f343c68a4ecf84e209e47c94a479d9e291a852c2491d09424e2ca87870fcd409e204840b24d1291e8138e3e946b28d414b8a46a04f041c7424fd380264c027b4c6290d1a42ca767c11101fa3b221e7c3cf04793a366b6825b1a9534360499270998f391c741853f1d19292e7ae827d1f3927c667684f519f51e163c287c2933f417405f44a5a24a3f4a209d20923050b46892924683630b4481194e108260a5497881b08827100c9e182d1094a088480e902329c21d4c39b84130002039c4f88221203a409410f81f505064eac30b863b03b20a449dc8b01200634341df8cc6926f182496f44a5a786538481182631d1e025c4cf8dd48763000407381d905260a445809003198e0ec41df84a518a11a1e317868728f5239e14888e690e7194c14a91108d0f1934a2780671495)) (q (ReplayFast.packedGroup 6 0x2c243fc838b02de09c42e685e318e24824b8080dd1642168c1ee9203149225fc4bd8b1d163e466448d84f326ee177c36a837908fa133c260824521223ab226ec15701ce2cb418b84dd1655285e13883170bae039c0ab85cd16122cb43fc84dd1656217c3ca91c5261e20945658b230d961b54721858922ea2c7c57a83dd242a1edc4bd850516391376073815716120e2c3fc816f0b9a31c4b8085a307ba25fc8cc913306f2092cb20431784e2039c0ab8ac716122cb468787f9078646644bf88351a3e1b9459082d518e109c650b84dd02ae0c5c58880e7161205bc64e80dd01ce2ca42c789ad164e0f849b485cd0f22213c0c992711642002c03f85710b0213cc09093410be6029c8ee8b5b124e24a458f852b0a66241436182712cd52c463dd939b02aa055c91983e101ce2c9c5848b2b1642327414080dd0b1a41ecb768b1c959716c48bb431782ae0c5c4368a1709ba039c2e68b2716122ca4596838b193a1fe43d9800101065c0458e83dd27f90c5e0738157164e055c26e8a1724be0c5c5654af98f2a1ffc4008265252206fc7264acb9a42039c5848b2b165a5a0457a4ab38ffa214c94b882722ba1fa24d3c0e70746269a2a9c7a11dda4244194431782ae039c584838b02de2bd42e692330f2a2cb41ee87f90b461edc4bf898527fa22844978d890b122c8c2a983172805285e0ab80e723b22c9a4d3c38b199113760738157164e0afc55a4157ad72366c8cf81571b3645445b996b509b9260616d8b58922739fc3e78ea691bf55cc7f7455ba12244721a0cac315f62be4378855a834f0f549aa8d9d26b1055eb5c815682b72c0c1dd8ad482af366c8a88d9b02ae5ad40ad8b1b158a2bcc3fa87b7079248b44bf8671226652d458b918d230a2c443fa89a70b9a0e8c99d8811161a1aec9d485db16165be41a08b0e82b70694b5a83fb139e056c1c7816f142a3f04515415b9d625ad41fd89cf074a0cec3fb838f02de17340ad858f034e5ab4a8588ef11d22d24497896f0be6482c40880f90ede1aec06d91670bb62cec27e8b55068347fc06f86b6834f0e3c0d38d9a82b70e3c6cd81a716e1055e6cd9151034a5ad475881571456285c508924f1429055e1fd89cf074a0cecb5a85ef2492163c98b8acb16362acc57987f524960d7c0e68981122647a449988df1622196c33391f902b60d0429a8b0b0ede0b340ab8593064a450caa891b700f63802565d6b5071e0fec4e78acb055e2afa924cb71162e493c5814eb1a96a366a1c0c1dd052a0e026cdd6b12491293e2ec8a4e8d0f0884343441390aa104a47ac0fd11e914f629e8d9a9a2716d475849238c7a248a687c7f92ded0d560738354893313d424c4697ab261a5a686cd0f1a252ea607b8ba885ff046c686421d85fe087251ac85914690ea607383a8817b086c05e416782ce57928e1c5972385424e95383369cdf0f7c7374bcf81ce53723cec0e7179d10963ce84248f731ee48494775843e1dd2444c7b9111115f62be8da6a43f12f49884d778ffe35da2f2d44b1add10e62f284388833590c20c4ee380323b8a3edc7db25ad0826104921e9d6314ec75849238e52248a7edc3d11fb533061c78cc09acf080c6b3527ba66a42647275271a04e4b248fd5267818a03a40dd8a1ea4935ae42018c9b24ce49220adc35f02b5499e5b6886116d21ecc933526989ee2d3a933cad316da2c547bbc16f07163dda1adc3c906b5496e2c7835a92831a444a05257942e28ac1d88a10a49f05bc1c58fc0a4935ad4827d249249e2c5458c904f1635493e1c5816f249e2b4c7e08b6ca49f493c1d883bb1bfa2dca927cad72d022b62924caf316022c1c1d88ac29cdf0594737403d8902146c9b691b302ea00f2923c589150d10962128eeca4131c2c16a4ef18ff23bc2901d3470b4536269d98d88a06b198481a51ff8902146cad6936d23b9476615a8ac689bb2c645828a8f15ae45e43fc87b728e246644bf96dd09ba2d4c37281a505aa28a26afcd5f18b92f2665d80e71791377e2908dde93731dbc4dc51d3897643b28d8d12d24ad463e53e9185834a285a7bec86523a53b561e187829d673acca958ed49e6723944404f0b8e4a1d52759cf331e152e6e3298758893f2a440d28a2a85a759fc169823a87fb54a4a058b492e562cea1d6c3ad093d069e9968f7d139e2b2c0d381a5265a3df44e78a15130e289c1df912b01c61e0c4bf8b9b2266543450e41a787fa037475985d708f64b2403f81bd034d2b2e9968f7d139e45e44d08ad525361e0c91691fb12fe2e6c899950d159545e61df83c315853e1654a8f851555449662780e71705440689e950927e5435e5eb80e719893bc6279897a923b30345934831950629dc5409179150915762e5930712ee24bc8c3896f227a49bc3fa85e3033605bc0d28a95153e283477885590aba2474418847d0dca1b9c95d8aa29de30e5477890b7a2f22a8282ac0e714f9413e3db87f50b9636b40d2896f12ee44f449789b120aa20c48c38b0f0dca2c2c50b851f209d41b60cd8aa89b132c7c6c48b1ca09f2c3c562906d161540b62808b809e93039c5474d8f9b1e2a0a794d2fb128d3bc655482811545377629a85951e0136762d885712de9363642c90cd1b3936260d285f3143214048c28b20878305c41e04d418f3616544b64d278f12496a67ad36b292d33be554819b1515) (q (ReplayFast.packedGroup 6 0xd040ab816b07b209c49b493cb05be050c29a815b29fe037c2d885bf02ea064c2b885810b063c9445b84f1271a259caba415b82ae05ac1ec93cb04e20d041a9936905be050c26e85cd02aa0ff40ad84e10a7a139420f8b15162e4ef49f2441f8682055c0b583d904e24f2c2e6816f070e107c5b4934516d5107e2c983d904e24da49e5856116de4ed41ac87b5083e020498c931b0cb61dbc9b7938f274115862ea8559072914f65808b0516062bcc1d089b489bb05ac1ec8a6302aa0d4c1a0815704e24da49e582df0286056c88b84170b2614940a6803908e643842c0818e82b705541a9834102ae05ac1ec82712796173426e815b16d22dac9a28b1482b7055c0b583d9279609c41a0936905be050c2e6815b162e4ef474b8b0a82b70d040ab816b07b209c49e585cd0a7a461c493892b11d224cc0ad8b6f06b246220adc341059e055c0b583d904e24d14b5581a702b514f659b9345167113965878b53268a2d4226ecb01160a2c0c5798af72b7646b2196c32d0a022cd2196cb4f0a1e2cba0a1c5cd01b6054450c87a9028614f448a8eff1e123bdc4ba82eb065a4d9c9bf8af286a70d040ab816b07b209c49e581310bde1734b808165221e1f1c94392112e06500490085bb06a60ff426e84e109ca164c49e92191241139606286e50b9a018c2c285870be6249c494890922664d6cacb8b0f2ebe2d4a270cb0d168a2d1c2c7931d2359137606d8a1920ee37c21fec3fd0a1649a21fecb430a022cf21a9d20102aa059499b940101ae16fc2dd93690bde4774b6f80630b0a166421184c92cfa1a9c1a993c68683055c0b5834122a22baa1a0c15706822b6c0b593cb15de0f641388aed0b1e268c9da800b26d204c42e68a1715ba0e5457191dd07fa036c29a84230bb600f457285010be6249c496972b034e24244a98ae115821984219960087fb163c1ca8ae30f6a1de489185a28683055c0b593cb15de0f641388aed0b1e268c9da85cd250e5c0ca0092010dca285c56e80c515ca0e542808ae30be65b7c49387af15c109c642d831482d70d040b5815707ba039c1388b2c87bb039c56f416b8682039c5848b2d0ff205ac2d0970116421384563434182ae05ac2d0815509ca0d041ea80dd2e02069c93880db0a52149c0a183dd0a86540a1a0c4e502ae05ac2d0833b07fa467c2e684dd06822dcc58d8b0712361fdc0b783bb268a0d5ca1b8b7113722afa1a0d19f068215845798b19162e163c71e45a18a4216842c0815f23ed168606f9143129d158643284dd233e17342d0834115e62c643db833d0fea48e4b7c8b0d01b60f74293868b22ce105c3dc91c320b10d0626e85a10de217348bc87f911d624ec1a08b0512fe261491c9133125e036c8d5940b0ede15822d0cafb26c22c3a1fec33b09ca05ac8cf85cd240216843108b7316362dc45aa93370b1e46b483983fc8c431684900919f0c42277c5618b19277a2c5c1d091b12c392b0e2d083d1228a467c2e687f90786347c4bf89850ce244cc497940b14322b0c6f0933695872cdc8d68b389433173406d841d0a7a38da4efd19f2402168431083d1228a173456b8ad5158a4cdc3fa9239235a036c4bb8de1125e502c5644621959a2d4c5878acb16a113960ab85cd15e21394b808a1915b5168eb958ae089cb055c578816b1582139456d919f142e3f6456e4561a2ce0f72272d19f15de1fd49008add15ca13861e184cf9a3e25fc8cc8d0e8377177c72c8573236505ae0b5815701ce2b7c59682712e02039c0b58b2d02ae2b7c0dd827195ea4d8458441bb81ce05ac0dd8b0902ca039c5638b27165a1734138926f0f7e26144978179230e162458e8b232cbe139458f8561164106ee0b280e702d62cb40ab8adf0bde2cac3fa923916462c240dd862104e106ee0b580e702ae2b7c59583a110d62c9c5968ac70dd21734584926f204a261439084e1125e45b4b27416bad7205ac0ab85a302ae05ac15a84dc82d7451c0b59701099e4d3c0ab81bb15d62db45698b1516d20e1c7bf41bba8020314b80833b269e451c90081570376173456c8af116aa2dc437585010b1e17cc4938929121219c465b84db23922d2421980db21c22cea0ddc5cd2e0248049a79401018a0ad45668ad50a0206ec2c789de8b47168c58044dd89ba2b0a565c77b07423b5250cc7b707aa037493884f313462b740d383bf0ff25d1c06d4a1795ba0e3c577491b96e60e8457845a395d62db49b08b1489bb2b0456c93611589133eb5a96b9209d0f765708b3b15ee4d845854317818a037c9ae8b2084e317340738b29165a2c9c563858f2d3605e68c38d8882af0c5c13880e702ae2c241c5817923d6215489d83dd163e52047a3417981ce055c58484cf062e09c459581a5143205e457a84dd158e037463644dd81ce05bc0d28a190fee1734a3883bb11de23a4a85892f12de482c3b7913124a6500ca058b2082f3055c07384cf16522c2459581a514320e2c4d6831704e256c4563823302f22c8cab88b09158e08cc1ef89ad2e064844a8791fb24a61d24b788b212c9a3e5a0bcc3df0716469c0bc95712e06543c8fd87411cca010478d44cf82ae09c418b915910b236341eec0e7161252845634317942e0c5c13880e702ae17345848b29165a163c3fc87b309ba31c426792092e0214cc59083dd24062c8c4bd87a109ee500a267c15701ce) (ReplayFast.packedGroup 6 0x31244b78a9f09ee23a4551960311b90c562c7838f00c62a841ca94671552541c7c28aae85b71bfc3c782db20a221d20b5c34d068202a41a4819b0fee0b3cb79813110b60c541d2922300c63b0c18b8a99152e41a497288ef125e05aa18bc7f700c60c5c46b8a99154241a4478975e86830d241a0834d80c6335a1a0c19b034a02a4a5a834082d72a840b58a9e86830e3c03185e306820c5c85d8aa1072a5d7c4d985590b1a25bc5518a4f153e44f423e94cf087102a60d280a884e30f4c13840a980c602a461e41b990ba2a92054c06319ae066c0dc80a900c628341de806315321ed4167834d153e163c2ed849b09ba1fdc1c7816f0b9a44ac1df897f12f6228489984fd030220443cb81788937018c54c9345152e04fc24d84dda54242ea24dc38f077e2bf4a8f8782877b018c1c787cd2a0e2abca338f84869b445c9d49167027e556c3b78cc1014e56f484693348373018c61e806319ae06e405487cd00c61734aa483fb07ae0ef2054c49b06a6018c61e819b069a05bc16796f304e20e9442d813124461eec03185cd11ae2a64054943689b7034c093449b837252d41a941618b2a0582243c23d1e3510e654d8a95155e49bc55442cf834a0b3a20fc5df2bb1103603188d688031de420642cf81b60b3c200819b00c6107c9508c46883f018c8cf8c45296a310c3bc83fb074a10368a0817b0f051006167919f059e4a8420080db00c642ec9f98cd707f60e9492c4401a96a0b3e1678348869b018c55642cf86ae066c20082cf00c628341a6835f90ae100a1a6c0db00c65524556858900c617341c787f7072a2aac54c834d15421de43da897725de448c4b8891706be2a7c32d85411526020c292959488030b3c1f1c85b08050d5e031906c859f0b3c1a4435380c64f3a167c19b00c642ec1678063141a036c2c483570ff2018c2e68cef06a64cb454c83bf26e64ff4280850b153e42dc0bc4357a8ce0d4e0318cef07622a521a6c063071e03e4555434980c630f21a0c06314190c5e0318aa8859f309c0dcc063187a018c66b80632176018c0cd8aa9071e018c2ae417980c6066c551416b8a0a501a0adc86f0001055e84e8a6282870f54071406381ce018c0258c70815f3c8c8ea8e5a81531dbc88c404b80c6463c057815700960f6413893cb0152018c0d28a29144e4d1450a40af80c6463c0ab804b0262488c42e87c702ca018c05493cb07b209c405785350b9a06949dd8a29144e46b42c78977125e17cc8c385011436481c50f40af81b6286448a8975034a46149748a288097018c8c780a900c605ac0d280630286289c2c78a2b0ff2261c0b280af02b605bc29a85ef228e17040bc8a1b0b2648642a7804b10c6121c9328235143e5c2c50e8d551491012e03193bb015e056c2ee816502ae0f440318a2b0286289c0bc8a1b127a1dbc0c99369130e02a41c3925701c60d24933804b21ee235409f81b882f305941e881930f66018c2e6817927763ddc2008a1082f31fe48c393fd124e0f0c9338a1082b702a4031815b02d70694a3e415b828606941e880a9070e018c0ab8a291456289c3bd87f70f6625243c18a0f07864da41a48a10828702bc2ca80a900c6055c0d2849f26c20d3450a40af81b6018c8c785890152018c0ab895b034a127c5149361142a0f449a79369144e1ecc8e491a11222283c89e834925e62842054c06302ae3d92031c14301ce056c0318af5062e2ca42e78b230f6a163c4d681570d2e05ac2e68b09268a2cac2ee80a901be0f8c5938179206a24ac58e89330b26153c83f87d50e1a1dbcafa40a98286039c0ad806315ea0c5c59485cf16462c249a28b2b0bba0b3c29a81570d2e05ac09885ef164202a448e88551f960b7c4ae801902e645f2054c14301ce056c0318af5062e2ca42e78b23268a2cac2ee82cf02de1ed42c789ab1352055c34b85cd02f240d4280892712522c7498c931b120a164c30c865d0ede1dccba593a32742500c2068d9f025a11fc524849b015202bc21c431782d61eec031815b0286055c07389ad15ea0d049cd8ac7062e476c1a98b2b164e2c241d085cd01ce05bc3fb83bb06ae41a455a88ef242e24bcb27434182d6039c0a18157135a0c5c1a98341164d0d4e2ca92e68683050c073815700c605ac18b91db16562c240ad8af5059e05bc1d0859516421eec2e68561163e176c1a08353059e0e9442294372e123f521a9c0e71612165457a89ad26d20b7c9d08fcd2dc6365a1a0c2cf02de0e8409880e710a20e941f09437158e1dbc37593a31fa10c5e0ad814302d6055c0738b230b1205440738b231b2a2c241c3895b1656214c783406380c605ac1ef81650286039c5848341062e378c59043178286039c594815b0b1e17340b59671164e05e4494867123922c8c493890902ae04c493a83df02ca1f1c2808193135a1b940b280c5062e473c26d8b1f0d1210cc58e43418286039c59489ad02d60f7c0ab813124ea443c0ad85cd10de2cac38387f7235a2c8491c8977164647ec9088de1125e31ca031c16b2eae0f7c0b2815b0286055c0738b2b134e2c243fb92391646165403180df032a418cb6085b124a9018e2f7816502d61f1c0a180e702b65d5c59587f724722c8c4a2816f02ae04c48878859164e26b493a8b210ac22c7c1ef8165250e064c870806282b7050c073815715bd050e0b5915106a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c279850d0f4e2732147c1550022184400e84090036181c00b8e59233e0a3a48bcdf1124e44f489589c8876726ec48880eb02aa004400e801b002e018c4ec89d500ee272c3d9858f0b8e06a44c480df06765c0481383b31de2272248ac2b913a524464cd96a127961f8e1678e5087c70fdc1fc8fe8851f1b7473d83e281d703ac73d828f0c22181c36e8011003a006c00b83e3a9123b82075cebf01d6055428d84e9051e18443068011003a409c31083e30e3914de72c8bce851f26ec204815501d65754a52833b051d14c62c693b081d73afc613860701d6184436d8611003614dc11f80110a6114de008801b003a005ca44831701d6184430385370db6004400e84072826053c0aa886101d20f54309940103260b9c2b8858323ce181c00881c91b063d9229bc011003614c605c8ee081d703ac1bdc5d7062d03ae008801b017205542058611081208fc1bd962f01d614dc278437bac5a184400d823f06f6004405c860d0c0e005c1e881f30a6214dc9818087295207147708ef929bd14de3a18ee08a63004400d80b902aa102c30380172e42021ca5481c5003649ea1bdc1550c26181c1bd8531212a1f8c1ec97628a6305541bd87bb0bd614dc00e801b12224f2c3fe919102ee58bcb9f85312e51244600d815506f608ec00880b90c22181c36d8ee091e3590c26185190db523be0aa85190e1613a2476c3f907ee3f0a475c9cb13120b244e943b98906429c26043b5876a30a464683b9190d0ed647583b5190923ae62383b7187d2376310812091af163ca5848d58f2a2aca200c3cb080110461e284112499228e2e594fa9143586443443cd879a0ff241ac26104963e647cf87cf1f0d20cea70824704c23efa3eacb930d861ee667980e718010e760738bfc870f32a41c38cc4870b0e741c2839117a11ebe05a84851ae11a2663180e717190ff681987330e7240f21e6c7310e7640da1e0c1e12a950dce1238e450a7e39a2072c0e52d6a0dca1cbd68f21d10396072946714ed0396b5a80e5233e0ad4677437381ca0b3cb2d9191187a42ec0cd946707163e121b1c5dd0a6a4cd478d8d69016a206c40b84ab072e28b2072d6b501ca335a16dc15105f50396b5a952f01ca036c16782db151a1de453e90bb07f61fdc1c687b3074a4c24b0e42dba96a03941678688859b188415541b98e82100a072d6b503720d8c07285cb07fa33d4a838a8d0b1e1ebc3dc81bf037a0b6c548922f0fea1ecc53e897f12f6519c1c6919922665874b20950d0ede1aec16683c114ed0b3627989c516ee2dfc11985db27521bb41b98b7d04760b3427e8ee1064a2e0484991b685b7541c1d283cd03b2414416d82ad05b218823dcc7af06c633d4a8380e507fa2a342c785cb14fa42ec6f683fb28ce1fdc1c687b3074a5254419897b12fe13cc899950d10221aec7708dd528fe1804301846d0eaa0fcc08c8725111650445d047af86c6541c07283fd151a172ca248a91245e29f44bf9467071a44ccb2086bb0f2f393c3bdd4811e350f361e68b8b256a2f7226ec20f1fcd06e6b5a81b88843108405f41b986c6202405481b901ca2a3485d83fb074a137453c477383824f14858870d80823b821cfc39f071a2eba29ec09d0a791bfe8c585272b661d6c34190aa8de3393c8848f1a82830c6c0a046e99e36393c04b948104823f24387958a8d2f42442a8436381ca2024aa443518c5e383a138d18b1e6903963df80e510ca44647be8595136e4f7497f83631d6505862c68a8081cb09c41e881652d8203944bc83d1228a0582138c80901ca09c4054835087fb2024054432d87fa445c1964351a8ce0d445c282b516ed0d46677946701ca1b0453c839f2176172cb20896f227a25cc53b41a592ca3e9a072c5950f7e14d43cd8d410d2e17bc1e881652ea65b041a8858505b2019c37481a50d0e34dc194814b01c91ba62ca975302ca1e6c3df925f03ca052c0b54697901202a4b7986898b962a2c5399467217629f41e68a7702e2515a1e6cef3079a2de226ec4dd14f919ee5e58bc11786163c9ab94ee8ce3078c113465d801e007409a86f48c43038465345d5954e2d945b38b130baa2bfa2f1ca8b14f6541454045d58f6e2bf4a8f930a8b9f1fd4949883516021ba464145a399ca339c66a8c8b19a6336c28e926a8603143cb1042eb8cf608b210eceef043a0c041758eda819329041678a6c818f031c06445a193b20b3c50245618b7216cc99491f28abb28cc0318a5a8ab329ec0318afe8aab2d9c0318a908a9f29141678a708a8328945b0447d892220321d0cc1b074211f229ed0bf0485139617b915b05f513863bc880c887f01f421f44dda9e2589a24dc329026a0c8a23ec0a9032d0f361e283cc879311f41e483cb185d11f66618c608873322452e80c718810d6e55d835b16c50d261a48b1287a702a40cb83a1874233841c38cae87430e841c78ca486b72d845b3835b15fd0efe04081210256147ca4d43bd8b1644d21cace3b1c6614fc6f7435394f629dc5468a8b0792496a0cfc19f1146357a0cfcc191482067c5c3434d8a02144c51d4317862e4dac4768a88868333bc5b04317a92e375c5c1431585c60bda0d2c7bf1bba0d420b5c32902d60c920a0c319028215520b5c3192e0902a60318cd70692066c0b580a9034a0d4c18a858f071e1fdc0318aa1141a0e54554950d2d6e) (ReplayFast.packedGroup 6 0x44794403d802200f21c0c011070124ee0088af8834f00440d345ff802217fa071c01101c524e6008899e8827004420946f580221bd245bc011116d225600888948abf00442af493380224b0a1ffc01107fd231e00888c68d470044351461f8022187a496c01120e9079600881e492430044958491b802241ea48bc01123b924560088f2c922300449a54903802245d2478c0111b510666008819891df004487147db80221f6a475c01123d923a6008938284d3004413440d580220352454c01121c1229600895909147004491848a1802248d244fc011276921d600896368f3f00443cf47e3802255ea3d3c01125791dde0088fd68ee30044481471d80224cf2386c01125211bde00892728ddf0044a0446e380224eba36cc01123f511ee008847a8d7f004490d46bd802247ca32fc0112299191600891b68c2b00448dc461380222532308c0111271183600891928bc700448b945d78022251a21ac01120b90e860088614803f004400f41cf8742175c54440f98bc60de427096b901ca018c0c187b307da03dc53d8997151e26643fa85cb035622a453b908b12fe260c8998a7d071a03e49bf881101b61dbc3bb87710d7a459c3718a810dde10d40e7865f0c89178e054837909c2163c07287b314f62a3c53987f50b960f2c451860d0ede1de406d91671502178c27e8a852cc65d92306c0e514f629cc89b897f22665874303c38d14f913862708b668bab0e946fe8ce289c3155485d437996822a0c031819b1541061e2e884e080072a248cf8b6507f6000c0c383d1139e2d9c151c3a3162605bc7e096bd0f6632fa0c3cb67162605bc9f98ab915a1060689e929315fd000e2ec83a308060fec1d283d528ce2c4c0b783790006029c0c3813f16ce0604303889f220231720c3c3fb28ce0f548cf85d480071fdc1ea85d907460e940938003018a0a8c3aa86bb102225bc452913d15fe061c9498c6086f3100c8cf946707f60f5458987f702de0e8c1d2874f0ea2149c306811f1dc208c41bc919911d225fc4b78aff2a1a4a4c691460d962605bc1d183a5045a0a4477080a727e6181c09f85d48c0f176488f8b668baf0e8c0cb45a1848e53922c4c29925e10c2e2c4830b1e81162612c82611ea914de29b81ff1ba6080c1308ff48a6f14dc7bd82191ecd14de130824b1eb9147600886f68a332f2c60c851d18462fec60787b72ec113a6700872529210e7e1d1839e89cb1ab43a791a30481134e2c08571241d11f617484e48857312c0738b7e875b0eb464b8c54881b33f46768cfb09fe340a205d17f18e1101e88884068813039ca22440788562dd21decea71d2614fc72543b38bb626bc9d2855686f733b40738bf686772ba49938a9685fb0e2c1c68a8e85e30bc419d8fc705fa3fda19dc2f106120bbc7ee42f19e1e3bd41788efc85db3ccc1b442c9975a018c619428f95d2103453c421d8a9617820aacf171cd903ee10e82ec81d732b45da8063186a066c5da40e98b5e4dc205dc01125f501de9e2870d0381007615a89ce8037099443a96c90389005e5e58bd92256308a008c99b0022066c00880631339004672880eb00ee00742ee8ebf12c628143d980bb02aa004400d8017051e27ac05c89911eee0e2c48d89a10b4203a404380fa817700748cf94650812055420580bb2c0a575419d801d233e269205dc0bb06f618448cb40bb8022006c00e94a3017652ac00e88631ce9007675f82c9003a184430386e11cf6280c4e889f70746134a164c01d02aa0044204801b076602e472c8e50803b004400e801b002e0b244eb80630336278a164c2c913350ece03b8155080e102c308860707650b2603b8155080e0044308801b0c0e0b2473d80b90bb6146c6ed84e903721b6a164c07702aa101c20586110c0e0b241d9c5db11e10b2603183a30c22181c370819b09a62772075c0eb137d01de30689ad077a268423e80e713a603ac30683b310de181c03b86110db216241de89a10c261e940aa840b0a32412416487370d7e41144c794cf2acd1466073871c88fb26ec0aa84092baa175c4c543bd876618344dd83bd0fc614dc28c8f38877b1f8c03b89bb02aa0ef4ad089dd0352263c06f8f38877b1f8c4dd83bd02aa102c23e92d12e421e9c3bc975c8f4f26ec3d3858f09d213cc2f98929226645544f38f1d13d111f63f181550e0e18341d980eb11421b941de80e713761e9c30986070f4a101c38e89d9206244fc1db847c8fc7039c48a45898766270229bc1a9132914660aa8011003a006c00b80df28ca278a1dec077137603ac1d989fb141227e42c483bd140e4ecc4949133298227b21dec9bb01d6264c07581551e72037c4f040778c1a1f8c0aa85370a3213a437288ef1342102497589bb0f4e18341d98011003a006c00b89ad01ce1c744eb807713b21ecc1db95a5077914de30689ad0c1a055420480e70a6e23aa3f1c0eb13aa039c4f947a78766171c2e589fc8e3b0ecc0758011003a006c00b89d713aa1de403b460d93360b3c4dd43b39336039c1d989ef13360ecc3f145a182aa1844306960716ba1c721d9c91101d6055420380110816006c30686070766036c2d0828f0172245c03189910156246c83587a713d6145c1c589f50d263a1a48dc0ab00c6184430389f713d60e2c747886313fe1b7480049178022006c05c89d101ca271c4c48917080e)) (q (ReplayFast.packedGroup 6 0x12c00793df02e614ec06f80dd0a4e17bc84881c50772180431787550eb61ac436c404b8a4e035c48b80d121f6007a001c0d101ae149c0528003003e012428e4003814a149c30a87550c5e24d405285270c2a1d5433b862f01a2035c2f781bd003e14ec0b980030dee1af424188a51055000e06b80d10986029430a93b70a4e1d5c3aa862f0cee037c22381bd003e05cc06e85ef0a7614f477086af091a21a407c800300962a32357c8a3003e05cc0c7853b0bde210c2f1913b116e43b44c485990c8a155a30ac4c3014a037c06e80d101ae149c30a86af037e06f4999801f1dc244e44c38725074218342f1913b05ba26243b649878cee55aa357c5270c2a029435785bf0ecf037c06e80d70a4e462c37f84c50a3a42ac0af8601031e1ac642287248987029406f80dd0a4e1a34b9e875510b2130c30a87250c02462c85584c48d5f149c8c584c08c2b034406b86b10d5e1cfa261c0df01ba034406b85ef037a4ccc00f8ee10a7605cc89c90792ad61c92052c0df01ba034406b80c50bde1b5405285690ada15bc2b886150b2a1a342cb8d1d130e06f4a5a801f02e625dc65a87e90e82063c1d284c321d21fcc2678313056229da189cbe517ce2f7c5ce8be306262fba267c0e700c6324c6628cfb099e3422261c527098604ac2de821f0ecd263e4b98bd1071a2fb24c3c527130d18562938615130f4e0487d93248c2b029436680d101ae06f400f89870cee1a3c48a82dd0c2a16624c3c6d501a2035c0de801f131202944c384bd267234e40a48598930f149cad580a50daa034406b81bd003e262431a8527130e087c095498b9d0209247c94989863e4484913498781a2035c00f81730ade15b42b486cd0daa17bc2cc8645244e155c16e88cf0742201c38086588ecf196455b8914814b037406890810d9a1b5431a80d70a4e1234052873f0b7e12ac25393390d2a1d9c01d947711d20724451818f074a25dc6a68907130e4544183c98901ce018c1838b5a93132a3c5468779150d261e20e80df12ea3f6c07c8003009634ac4bfc519184125de18f965d244d25d64348e748ecf035c05280d10a4e1d9c39f84ab02551d9e29384bf02551cfe2f7972d032b007c48b8976814b149c052808326f64ce2052c52712f216f4052873f28ee19dc7d98767114602d40688124814b149c4bc80a5114602d40688126814b18d42e086d5014a4c8c3b340a58a4e25e42e085bd0b7216bc2f7860b0caa25d405a80d1098602940ca919b232a20fcb3049798b7a16bc02089778092130a4bac5c10b7a16bc0e4801f045a25d490e9139031925d63228141244d1d9e48a84470ecd25ce1cc837f17b525c630d844d0c7a582a4b3c61b08a608224b1c7770ea5258621587b90343066c0d08be086af0d5c545416b8b2a1e6c0b5832506521a440a0435786ae2d821edc3db01c500464b2879b0b2a14d40b28d4100224ca43d3495d8c420aa24adc89d130a20da4a7c31b0632095a153d439054d122e2e190a709152536b65801e92931c34483c9030fd909160038247048a35b23fdc30b096e395a133d0f50496099c804469d9e4e14948a746958aa209c22a9c2611d3510469f9866306810efe326869486e742648e5435f99be0e2c60c435b9fd21f3c80c4353848e09847db42f18822097c1308e911d4214fc72442579a9a095c66382491dd214fc7ca425784be0dca0f5c40303d60fec4e793cb05e2218c157825700c629d212bcc6718d631e45ca947318f507ae1df81eb28ea18e4412885705e21fecbb241eb9bda0bc43fd81eb04ae01140e2862f1c01095e3fd825721d60efca5d82f106be154c48f841d233e37b41ad82cf06a50efe17887fb03d618d49e29485038a51d402283fb120e467c007840310c2207c40b881b064a0484095949d077e5b1c0c596111c0a4d321dfc12b1bda0efc34e8e0086a7309c1a990ba923f2b441678a76920f0c5c1fd89cf055e43da3fdc3fb0806218c1ea8ded0f070afc1a04425871628f2178c0e52322467ca3381cf95a22a240e78b6684af0ba40e181c12bba1814007842501b60b9417493dd2bba42bc9e2909121620bc4772825504ae331a2eac0b70db1173e8c78b128b3f295c0318a2e8ac304eca6882de8823331c1318f03201214fc81040779b9a01da1e5d01104ba3cfa0b8c17108210f2635983a083032d9c0c081cf1836305c1e18bd6839f2c4c1d88b6083032a240d38ad116262d941e281cf12de519c0c041cf96ca36b45b041a7839e0f241e58c1d1836305c2e780db17ae0f0c0d38ba6878715841e1926f0b3e5aea2e7cc1b182e30742e896b9174e2f5c2b0cacf2b7d0f2e0e78b828793073ca5a8c18839f073c6998d3518c25ae4a5a8c9f1a6217541fd41cf839e52d45b141cf839e5ae462f8c5b1b5a25bc89e83c928ce30ea1e4c7f50f6e49b44d8891e839f073cb5a8c5b056a30ba0e7c1cf18be316c61d8dad079206044b741cf87f60e944e783cb039e34ba1e5c7f50b9e25fc8cc91332d5e36b466e41cf8762338207cc37901f2073a151cf771625073e27087b31512073c5898f77120d073e1518aa716ca2a2427081cf0f9a0f2c200c0030ff50f2e1d18aff15760f2c20081810f06036c4b0876f253a459c59942a3951213845b296b50f9a0fec15189ce802300442b0441f8022107a0a1c0110285251e008948e927b) (ReplayFast.packedGroup 6 0x3f141c2836f175d058e0b18165122e0b7c1d78a00871f0a948668011038e21141c781bd0db1133e2678261048e3e8a267cfff04963e4a1c7c011038e21142699091000618d41e6881b290a07142ef93ad008a1aba0e3c2a50022000c1c786350d4e0f342ef87fd03761c7c86686510ca6209c05290a92112489c0e3841f91d251d20e3c1c711462d7c00f438f802238941c782a50332018c008867907fa3e0c1d79002871f0a940088847219a47041fe94e0814b0344052435580c6058216fc35514fd0a9616f80110e1e1c541f080dd000617bc1c78635079a4f1446d85e3038a177c3cf8539001630dc152438f80221c3c1f080dd071e02d405b84ce871f00441f08ee12ade090216fc0dd00220f84387906300060b7c1e6841f1c6a42f400880dd07c211ea0ccc0110006175406e83e12c761c3c8318b61071e0b7c1e6819910de497c20f84690a3a38d473e451d9792130c5f38d0707461b047ff83311ee1107e7709389122d0b7e00887fd0bbe1c5416f882b0c721f8c0e48f050d92423477042df80221ff42ef83e101ba418c2f78635086a231c29c881b22de107c16f8c372a69107e00887fd0bbe0f8406e90630bde06f461b80a52712007a1c7c0110baa1c542f786b1071e177c3fe90910a3a107c415916f0a724f14a4296d90ab630dc357c25716b514763f193dc899f22542d885bf0d5d0e3e00180110baa2d841e68199099e1dca0ccc3e1033218bc1c7890b2045133e00183cd212200442ea83e101ba418c3878715108221bc32f86c50d5e16c40c7857102c6147429284ce8d8b0f842df8485112a01041208ee08d5f00441f080dd0d5d1ac6b8085d48d5f1b2423d4679a666134a2eac00316c20ad4535459ba0b657fc5f3438f871e306cada8be689af0f34269c5d51dc1133e51f87ec87fb269c4c7438f81ce33141c78d068377120428d936d0022177c3fe81bb02ea1cfa1e6c63521a5071e0208e748023000c1ab82c3038e004459241c780c6071a15fc2bf06ad071e0088a7e834f30dc6e7825f1aad004620180030022065e64d835681b3123407c81a680230044001835701b2039c0318197057e31ba0cbc0e7037a065a06cc00310d600441ab886d01b201240e38041225e070c1e684cf07fa2f9c5f78be317be37c42198665124e2e3c484913d0dfa4e5c5df925f1755133e00184a385860d5a1e6c00310d6004402481c701b20d5c1e682c317cd0f360248041225e000c1ab84a3079a070c2ef82c307fa2f7c4c68df108664a344aa44a385862f8a1e6c1c312a244f41e68be7183a302cbac8bd6879b255c4978951121237c460a8c0917ea1b9c8c3859b09ad070e0e18c0b09fe2fda0e1c50f0a022fca06cc00310d60044024803b001e002c29296df09a625e428e847510da18d433c8691086a070c69397348023000c43580110a4a21b42cb80d90f2a0f34848808322910f3629280d90f2a128c65893de81b3462c4be81c08023000c008886d01b2128c27385df0799128e2ef8795079b20ac8f780e91942046c05a81679146063206cc003002221b40e386350d9e206c40b9325038a059c06c84ab090a128c1e6801f11d2035c09243cd80064c9431a81c50d9e240c0b380d9156e1c341e689068987039c54443fd97ca018c68040d98bbe17bc06c85c302ea05cc00f41678ad214e44a440d98d9e177c2f780d727ce01e4192816701b258442e140d9802a16ec173860b0db200f41f2871b01b1059e3d3844502cd0f3631a81c5264a15c48a1856f0db216fc0c680d701ba007c55b843506265d341e083e4862704f41f241c7a82621b2008c0030bde426c29a85db10d621b4008848502ea170c40b83cd0f5d0046001909b10da3474435863b0bde228c0e3918b212200440a0893b1aee46d421a86cf088a0c4a1e6c4af1a3a17bc8c59091236a004449d41c7a136000c435886d0f2658cc68e85db0a6a18ec2f78921003e071c0b981351aee10744a44387879a1cdc1fe4197870e065a20ec60909061bda189c90312890c1e2ef9091038a03a4a2340a5816a05d4b1240038a4e000c05280b5024d02962938003014a228c093804b031a52148488dd08097149c09380b500950296020803b0249012e35b92ae80070374068804b2102000c25c84bf0d9a18d42ed85df0b8a16bc06f8527091a0c4c99c812b007651dc10f88e9039225dc6a68307014a1d0494f840312e902963ac80a51206241c55b856d0cb20e82052c6d9074a0292183d151196a0c1a189c003009612fc31a852728ea04aa025c5270626012c84884c50baa51fc64a404b8006176c06b85df0626012c2d685ab01be03442f781bf037a228c00f86d912ee238465a8ee12e4a44e425d93c92672166445b966f088e5d3c11643138006176c293831309764244ad5909a8627012c29380d70006177c2ed85c50b62037c06e848d098a147405b91390baa25dc1898dd528fe18043018f0a86270e9409682e901be03740629339083a1b9499984c30eb608b48308efb0656451c43487cd0d5e0c4c0738ccb099d0c4e18983e311da25cc362961f0eba5aa446987f10f021ac41588a6a8d632a445428a8114724352357ca8f0c2b039c0318d0689871d14419441d8eaa1d5c34680a590d210747ed80f908020b3c4bf404b800616c4293918b098a42ac85786030c5e1d9c3aa40038006))) (q (q (ReplayFast.packedGroup 6 0x62c1cb94d1138d179e13590ea8af715d42bd89be8a6710c485382471b2110c6123800686031f24b148658832b1c7c0ce414b87ce21841a881eb00821b941f584f306ae18d49c086a72516270440b881b0956052c0e185eb0e2e13ac84983a10afe15cc55b89ad209a06520a5c4ab07ce036c29983ed074a13cc167814b199a337c6598ce3188213ac68c931502b2179c218895a829712ac116838b1d8a03dc03c80b5003e14ec0a585c312fa5a3c192414b9af635744c88dba810f032c0df88670f4217740a4814b0a6a1abc180822d0ada15e4222974b224e007c04380b51dc2205c46784af0dde049a180c6af045a052406590a90c120c5c9f988e90602047c3d480b527ee20d4a5b43018d5e08b406590a90632052418b88e907f6219c1ab81bd1dc2260c1f583010c42579a4c1c6090c021b741e0927928ce5d2c39084af28b90c0677086bb062e0fec1d293f3019606f41f5862105521b94180931516ce254e41b898312a658845994301a17632f43d9883711ae260c2e6895306022a023d4c4f31d8a23a4a2e80b51a191abe0ee81e12ec90d8e12f82471ccd032e78d80cb10360d8c42e88650f521abc675848d13531d9c18b47a99e360d8c432885d019618c440d8245266a35a43d487a513521d8c25f89b9220e530a357cf1b06c62194065881b048a4cd46b486af138e1e3c48a8f1b1ad20914065881b06c61abc432885d0c621dbc35d86e1214e17144e489cb16ce2d9440693f2939739cca3391ae93933c6c065881b06c621946b49335048a1abc4e386310dc2453c853854b01ca53424e3c631274a4b04874877e8d5f0c5c3579335012a453c0bb46af86c6219442e8f1b0196206c4dc43639e36032c318881b048a4cd46b486df19a226fc1b186af0fbe417c45496d08d5f4cd478d80cb10361b7c25b824d27b2150639d834086c74cd478d80cb10361b7c25b824d24821aa466889c1048a35a488385412da2445c82f83628a833c6c065933510361b7c25b824d0fbe0d8e9ec873b0a81032e78d93350d5e27041b182451ad20fec06591070b8220fc40b9555137f27048538f0d0dba205c87446af9e360d8c99a80bf0d9a12fc431885d048a35a44df832906461abc88349bf93760b221cbc32905f60b221b1c9bf065226fc12293351ad23c6c1fd832306c62174431874b072e1dfc132834301ca08a47888aba872f02d4366839686c74cd401f8c811e3635a412289c5097a39ac4df8363233a552413243978d5e0e5a4e2c9c10dbe205c92e49bf937e43aa4e0c81f097e1b7a4dfd33513770ba417b90e505f526e6246876687870d5c0c08cbd01522a3c85d83c314ed0b6e16d90ea88234fa42b282fb21d50cee2088dec81970bec19d40c7818e30bc0658c58936f1914a6849b3951e0b3c5b2490b9216386a281c13b05cd0d364d9834d0a06302a4dac063162526ce1a68a3c86770ca419d401b8482180c307801a936315b42b880688e533a243948e8a935b02fc05c84bf012a413440b8f0c935718d48e8491392263a72243c47d05920994307877f090d26a63bf9520934f398c1238e788187028cb3680c2934b3344ac049a39ad62ec21cfc39f1e45268604b91cc933f42040069324933b54ac3cb42c99e2a0b224cdc06319510b266b582c907bb0f745d8439f90664e0473a42c99426467c201886510ba0f4c5db8bb9175e2ecc5dd80f90d8e0e7c07281b105912666122938112ad126635d8498932f450c35b88e8932b01fc36c49718e5e25c220ec6030839264e073945282471654091465d803219724c8c203278125fe020897e92cf00a44b346978d2e09c2177c2ef13c923d613d88f4931f1dac8ca42ff80820bfa4c3c765074125fe17491be92fb14ec7714979983e0d5a0f2c16503c91f6e3ec87da92ef01840944973930e1c924abc00712ab091c1258dbe8833182430786ad0831254684893df09892526020803b0a592516770908f1e3524ee30586011c4124d618c9556926319345cd492fad261e4a485ce1f04aa382a476cee71f163e42469c8d31ae609846b648d384b209746df48c781ce578245bc8b704ba09846fa48b79bf60964715489584b23d323f8c2591bed1f8e12c8f4a8f5f290c5208a45030e28823d3c13b06491e7e0318b8e84731a9404882388f27024c030801e8f03013c889810c8ee7341438a8c528ecf03e49f943c98c8e0f221b0c795065106ee1c281bb07160dfc5d8435986c20d643ae46c58d8a37623aeccbb00c62efa38fca6100c628da38dd333024d1c56682806317d51c369c581248dfb3f242e146c58bba47c2358c6b10e661ce482346b1a0721cb481d46af8ed6201a286d42312d913ee59f8a210a1a13ec6924679a07e143427b939f14750ed63a0927510d10eb61d683b48bab04c4887455b8c42067228ec4b31c09144e155834305510e7610d8e5e871f1c9c2858501073a0e3a26bc4d719f6140c53044d78a26140452f44d3881a039c0e1438fabf21404678436f989e31342808c5085bf429c31986e0854b14a4ad541c78a0258e4a5341b1836244aa0ddcbaf01ce328a0ccc62f21563b820b1c011038e211400182a5219a135c00881c7108a000c152838f219a066403181bb1262058c33c9325001e0b9416f4163854a00440e38845071e43340cc806320c6058c0c942dfa4fa0ebc16f8fe11f12) (ReplayFast.packedGroup 6 0x35442588097003e4be421f868f04420f246bf88cb10ed00ce6ac82ff1a9500260048045028d00ae110947e8013188c0bf831b008e00ac00382bd12aa21c40d99485048e51dc10f8d611b6236e46d08d5b1af200cc202812f0122002447142bd8dde00ae0238623005605fc31c85170ae615d42b487ab0a8a09846a88d3d28ee51d4238821f272a1962023c6230056145c2b9856908ee11cc02387ab0a8a0af417fc2611aa10af63a693f8808f188c0bf85690ae611cc23b802b0c72145c2188d4b12ae375400b80470e9a0bfc110845f0552578c563417f857a05fc3d58007048e372215ec17f0f56001c15e82471b610af60bf84490b7614d42bb87c91ac211bc86f803311fa221415e86af023606343ebc0db27fd0af629a85730ad2288415e84731b6a21c40838d5a857b14d451087ab0082145c224895725020b0415982bd0c6a005c9ca8d5b192201bc15487751a751f260bf84310f57145c9fa417f8c4605fc3e487ab0056354a3e4c5450a6a2f941bf8bd482ff188c0bf87ab0a6a2d6a3d5c02b1a7e14fc6a746238a6a188c45987ab0076139c992873e82ff35946a9817f1b911eae2b4857308ee18bc45986230a2e14e429a917b0dd61a3c34880070f564fe439fc2f116b5188e28b85730ad242bc855862f0c4611da2ffc62f2155145e35785230a2e16dc2b985750b5615a439f84c90c6a1f2423b94750dd6087c0038d3d0d5a4bd41e3c6590bfe0f1c390829907f51f2631a86eb000e34f433e90b28f4f36fc6e2872d06ad1cfe35784b70a4a3b7c4ab46ef800e1bae12482471a951abe2b9856908e619eea3b84708bff16ec2dc85b70aee16ac20593ff0a4a450c0c680d70e7d0e261c48e8c87a714d4a958c370bfe4652184c6bd186d00be017874f0e961d04124825f02c23e641e98f9c82ab09240aa4303934e0c0c1848e468cf3092412f8f9489e3253c99a44cb9cda091c743449f893e091c74387311d15127e73887311cd90d8e1b1898a8927308c0318d32871309646a141c98e62404a045c397093604d417b82c8802f072436f808b002e0e243a7952b2132003404e8143090f049c18b43d3892625c21c4c0170d5a072437086350116396a1a4ccd716c9072620180170d5a467c36e862927f2361404588611cae072419d8287a302075e1ea952a839318a435681b987f60f3cab1968a836309647294017890e467c00b4161a14a3e5a058c4cb071a0e8c1c44017890e100c3a7874b03ae18d467581b901161aec1fd83a508062194950801702c20a1c05880e5050e0fec1248f871f323e7410c81c92d72273c22f827d21fa3d72058c0b103610a1e1fd89a71d0e3a2c732821904ee273c0e4cded054a0c5a0b0c3fb074a100c43292a1213e05840d883d3039202c605883788393269c7428e871d06045c10c844d1576100453341b198362f5c60c8c1d180253c4a86416181522a0c05480e5074a05844e781c90566173c24f8a8f036228ca0e4c12b2cea377c81f828682c3172465e90bb19ae1fd40d8867a802f100c43292a105fa04ac01d947503920a9420080e501520d240b08017197a0e3466b40178b92049c09580570076377c068903f003e17cc4c489271a9a44f400b825f1d2a269a17ec2fd0b9d138e3bc8d4c837306e4243c1971b0a4d3436f808b266a39d431a81eb103e205c40d83a125161aac18b84e30b3a13c4243459da66a4eb402480450b27095c06d44f1862e4cd40e484f10b2604ec09983248b274cd429980db029e095a299c0d50d2913c6a0d9221024208b4030844681ab15b42c9852b01aa13c2271c08b1a924d346c293350c6a0e8435586df214e431c29d80db251e475c12b4487a69a361499a863507421aac94581270256015c01d80830392111c1aa84e31a19111e04d86ef0f4e05da1aac5331b6e36d485341d781164cd20bcc3570dd625e40bc8376811702fc0eb80370182022c22385ef228615dc1aa4447817e075c08f808b0dbe36149a68037018202548948487088e020ca4287c8890f093431a938128ee0e848f18403103e206c2998486888f075c01b80c1121e022c8a78d0d0f5217ac2b98355938a100a045c1d7006e030404c80bf023e44e48949243014e1aec8cf8ceb080621743a0886509da0fec0459381290a087c200808305520394223835507d5121e80a900f1fca1f3c9f9435581ca0e948a189cf00c60d542b8845f069219e42e485f3124e24a489e8905002e167424e935712f611fc608408b817e075c01b912908060fec432874b233e1dfc67580c1023e453c92180cb07a2050c8a196c72d16121c2b88581011654849d2942108e1075e0eb840286932f4c1c68c0483af1abc0eb80bf008203043a78b4a83af02fc35794850082030491e863527ea1b7c9458c270806215c1ab83fb02520e942798983139214ac4ad82a9044224344e289cb0fae075c0cd83491555075e0eb8a90869317340cd834911ae2aba3ebc7d716cd272e6cc82471b8d272604a85eb20e226b62b989be930702542f791430aee26fa4adc6df0806215cbb2871781ca073a357d0c30d5e1b7c38b8d69048a100c40f88171036376451689bb0aca0a3a38bc6af184e1b7a357d4b5233e33ac3bf87170d5e5ad43e4c0cb08051c5e35691fd074200fc31883968d5f467c05f914f1ad2091420180cb0e9e2d2c1fd81292216)) (q (ReplayFast.packedGroup 6 0xb7a128c03d005e005c25c8251218a467497a86a91a921bbc16f813b2a920b9a128c3fb007a00bc848874104a214e43b582dd21360a9418181d7062d0c0e00b84b91a920c5c16f8303139d0b76128876b001e0b7429c803d002e07ec18c802f07f61d0442e84af094e12e48b585e5061e30dc12b89cf00220c0e0c582e385fa117a12bc1770136121a128c03d002e07ec0078319005e42441fd874b0e8212bc25389150e06095c8b59169043e04ac1284257807a424484d82a504a30c5c1ea96c72d261ada0f3d6ef21e2426a0cfc52d028d00be01e8017001e02c418c81fb0c6a036c12b86ad25ea00bc1d08741033e1ab41e7952b03ce0a9a0cfc2e700324262058c5db223900be8ce874f10ca217400b86bb2132027446585c50bb6036c1fd83a503ae049c1a4819f01621de44068a470a9d003e01e801703f6462caab93c5264a07d4006800f233a0b2484c8d4d060600bc33c400f802e00f40fd93252e22003caab918b05c6164c992803b278a2124969899e83f742a43b2831b103659448c583b2807b00f412893351c9e1ab440d80170c6249044c388650e9e3af40fd85db11964262128c03d0eca094440d83fb1ade430c06583d92d8e1ae44be425187f63c6c04b88d31aea00f43b28e3521b62384b6186b5290243cca59856105ce453c35984830c06170c20e82c70bb61e943ef88650f3d07eeae386ad002e176c29a84bd094e12bc6a285c3102e1dac1e98b88807b226c00b81fb0bb614d446c803d01961ab4128915f0ad623543b58c3684a3571c25e84a7095e35142e1831723463f2201ec0170bb600f4ae381d70322063ca8788a10ae2108c8af403d8bde005c8b385db0a6a123499a84ab097a12dc516915f049a439401f96b5028609441fd860b0c1e1dac1ec89cf061e41341e4818b0c8a00f409487252d1201e422f86991e423c4439d8abd01f20d5a0fdc89b11de0fec4dd90c3019607ec47582dd11fb573419448ef91b2226c99a83fb2132075c20848eb95d20b3c53c48d991362184432919d07f607ec06586ad11a907ee1e881fa91ab0fec1e781fa9197025c92248b3842e436244dcf1b1c9e267471a860f28ce07ea43cc71b0ea921d602086d9257d20e6121872311b11fe65488a77150a0cf42ac47c98ff25a7216fc8cf05bd083e70e820f1be51da62c78a8c890b1214863470f80c62f920b1c1632cce00422f0d6691b02059a172c04f08a600a44b38071056a20e443d409f809e444cb8940218bc200840de889f013e0b922f0c0dd0e1d008646a817f0ed2068c8ce8cd122c621d4010822900f201fc06f85e08ed3216438089328e1f0b941f0923322b2497c387891b04ca181436d87199e361a169eb8e4e85cb1eec0df81bd113e235417283e122b21c640b183fd123653ccb76852b1a1a1f2467b90108bc348941ef81650bad0b9686688d5037a227c0b183fd0db223540de87bb0bde2114423911b1b9e178492e8e74813f0b943dd85ef01ae034499990610d0a06f40b1801f0db2235429d8173108a211c88d809e8d0b1a1411342e587be49f492f81650db224449b489950326037c3b482e5037a05fc43a48778daa005a07cd19f01f121c604780cc8c8729fc0318b24863f039c54641cd863e190c03181cc90931d2c97a483780260054868476d81ba1ada1a7c8ef0ee20d3c3b6864d07411fd630688508fcf04cc2e14773a24a142c21543bf84420efa375c0e70ee510263758b8f063e10220e6cbbf039a2e723e4c52b1a1a52fa075c2c901d5135e26b826304be408a26bcea304c23a3a1a6c34d01ce135a3d5c7ab04ba09847a247aba03e09647ab42718bb609c23d3cf051dc11e7e1c383568e7b228435b46eb98de039c5ca46b98d52201a033c06700ca4794aa846af858a0b0c0ca4623843e51522dbc357164213e458f43cb8796098412c8f528aeb20ac41388eb10d915ce39e88368ad33b44763853f1d5515160209280864303ec19082c88a2f20544034479a1fe28ba18ac08b062a0b22103cf711f363b34103901888e7160c8d4443f8bc65c9430688488863165c3f395110cbd10662d686b8879300fc88385db2e990f1e04b9263072d0c1e020830687130c8c164431f8f3e31ba042d019010a402217fc35304ce3ee207dc0fb1ddd0af61c4825f1d1905fe35986a71e35051e5058147141a066c51141479446018c505407d80ae007a023c2b1146100260a3807d001218ec29c918b212211cc18d868f08620f243d38261008d01f60bf82ff0ae615a423c8009009214d4947863b0b6e14e429d85750b56424415e807d043e10c405d8edf083241bc26383a10daa0f1a17fc5730ad205fc23c8147001214d4947863b0b6e14e42ba85ab0f4a1fbc84882bd043e10c476f8419098e0e8443c865882ff051c0bf831f001214d494784b1095e0bfa0bfd18b0011051e0a3843f02fe002429a928f2316424418c82bd12ae00248c58edf05ff356417f854482ff10fc0bf853500124a3c2b985750ad212bc23c90910862087c69e952b1136196221fc43f08e7002484884310cfa34f221fc53b02fe002402485750aee351c4ab94812122415c95b88e1240910c629a800712ae10bc37542bd8ae615a4292957682ff14ec29c82e7028f00248c583250092051a023c0092122012429a928f0c7614e429d85750ad236ac6d189571ab2) (q (ReplayFast.packedGroup 6 0xc946ea860528fe0064a9e96c70a6e37b2007c0c9010e0fec00b909927d2075c35680a9001e0c5c0588321248204ea064c3fb002e075c84c80870152218440d83170162104200bc3fb0152005c99a80c902da218442b886327e60d5c4e784930022173c1d88a8c82db0324054933507f6021c00b848d0d7605b40c3885d10ca000c3b341878d7605b499a8017079a05bc42d8011069205e61ab8181078632f416792470502585c542416fa9fa4fca0b6c0db062e26cc1ec83d1139e174417e85cf0fee20444b782b3227a153c845855c819302a499a83fb074a021c00b86bb0f9a05b41ec89cf00220ad415993bb10c603220b6c16f01520fec043816d062e1f3406d8017091a03b41a496d109c505b699a863502da003c00b881f10ae205c367881b0b3a353499287cf064a03649f4834f07d505be3e680a907f605b43778d49266a021c00b848d001e0f5c1ea89a9062e207c40b881b0b3a353499287cf064a03649f494772d1e1474095416d934e097c8b0414ba1720164116408782da005c2ed80a9010e1ab4846814b02de1b6c6688b8922c625943fd828703720cea0b7c0a90296351400b80870bb614d440b8c368297005c043816d0bb614d405480b125ea0c5c40b85ef186d021e0b680a9002e4cd431a8087264a09c4b8885951036550436d4087802e02a499a8d4902da003c0b78341062e021c095812728ee00ec02b80d902960f340aa414b902e206c1928447090a1912043c01701524cd40b7831702da0d0431a85db001e1aec27984af0a4a146c2a8856f0b2a4fcc0cb8857102e1b3c40d81eb1dda56bc2ce83fb02920e841d280870782196ca3b88dd0296061c0bc90ba832f0d0499a83cd134a055406c416f832e05b60548017091a217443288630e961d3c3a0816d266a26a400885cf05fa05bcb5a819b02860fec965819f04661dd4525419b807606f423690f682df4cd49928949028d05b600b848d050e26a20aac49f04921cc412f8f9c81b3055426540a981b2065c054401d803a0d5a054c0d92186005c25584bf097a029c00780cb062e0d049c080b507f60e94054886110ae205c40d8325027e5a3c187855101b6573429d91b302de05b485d819b038e2a120b6ca8902da174c5898b6707164404528416f81b64fcc0e18a89188231840b785d307161f0c92641c381b632f485d82cf0b8e40b446b41798f6615cc0bc8c2c830f4c546308c5706ee316427f895282970d04128834103360ad453b40a9802e0c5c05a90c3019652149c080d9068212dc25f8349079a061c42d87cd078606048d29617197a02a449092470295061e06c90c301960f34862919d07f6005c18b80b527020d0425b84bf097a003c43383d701f20d54b4792ed0aa215b42c3960d0692094465e80a902970a0454240f986920e9418b848d01f2094465e85010be202a428795c5106103e61a480f918822b446fe8b8281f31404054850f1702581c5be40d9802e123442e886510c626a41fd874110c6430c00b80d90082031c95f817c81b3003c861886510c617bc1e8814b074a060c00b86cd0e82217425b84bf091a091412683210646550c88390e901f20b5406c81330be202a43b495cd151e22a428c414b93324e04164832108fa00fcb3489c682770c9c2f340ed90ba03e2064c0db0a9e03243d78187015229ba058c00f002e423427292f5103e205c40d80ed095e04ec058932482770c9484c93e901420c3c2a840eda716049a017c74b0e8255e448a400f805e04ec01e800f0082025400f8017066e05dc063c89f002100be007803d002e07ec49a84bf145a12f42559381290a18d40a582d9218600bc06d8007137e170c853885d10c623e2017d0c3002e12fc51684b7097a17b42be802f0026077c072833711d208b43a581ce805f15f42f585ef122e03b40e180db01ca00bc21c80c70849070e6b18d5d10e636da0a5c00f007a005c0fd8935097e28b425e863501b6430c00381c3137e21740a541c38bda052a003c007048e11ba0a5c03d002e07ec00790c3126a12fc51684b709560104a42863503ce052c3e6886110ca0f342bd8357218a43bc3548355061e070c3f682cf044209441548181257d094615a8ad083cf005c00784b7095600f431a85eb03ce584c27587411359079e0209139257e00449979764829700f400b81fb001e430c49a84bf145a036c25b84bd008252140a5809322724afc00883fb285e08b43a5835710ce1cac40b83eb0c4225f46b189cb048e1ccc6c8414b801e430c007803d002e07ec49a84bf145a036c25b84bd290a079c00880b504a2218c40b86cf04ae04a410f808311d225f41f58d630552091c0a58d9084af005c00784bd007a24d40fd8635111a58444df8d631862362a128c03d002e00444dc41e783ce219c3a0817c83cf003c01e863510c60c5c2f79611137d05f618b83fb05c6273a017c02f048e15a2017ceb71d7614fc754400f87f600bc01e801703f6003c40f893501624c9442b83a50d9e205c43081d711c20f3cb088c370bca036c24384f3095e358c9f9817d14fa2a2485d85c711ad02c600690990b3900be007881f007a005c0fd859d264a00bc05884f101b500be00b800f10c60d5c3778d49102e12bc467813b003a095a007c03d002e07ec0078319005e12e4848825110ca079c862919d25ea1aa46a486ef0a06) (ReplayFast.packedGroup 6 0xc6c3b78957002e196c11094770fbe4fcc18b80f7003a017c0548073048e3e02054c2471dd501ce18b80f702f604bc5398a890bd203942c78a7b02b21ed43e9896900e6242c1978e0880e700940a28897110201b403a8437009e35f444e405f9fd23c0c7e78f711c562d5c012804f0509007618b87df27e6010400e83410d820d2440a881d04c2092c39687391b0e3e5c7ce925d0a4a0d4200ec86301da1b1c1a44017801e3b8478d80150c723754782876f062e007402f80730682217443288631372005a039c26100c31ce439b900e80bf007418b8073001e3c6c00a8ee11e0a0fec31c8dd512ae047c116805f01520184293851b06821b041a4886110ae20543c6859901920b1c97087cb00ca31f2064c7371b7501860078ee112ae3c6c00a8073062e007402f86391baa3c143b7804100c2005c4328dae80c3218c40a881d0a5617ac92e405f823e01042928529251e01846d7401d862e01cc0078f1b002a3b8478283fb0c7237543b7804112ae0074aac808300be14942949243251e0d040308349002e216c07a80e525a6073a030c0c10132025440a881d061e49742bc847680bf003c78d80151dc218e46ea808307f601045a58129018250bc030829d091a485cb0393f3108a48940768716803b0c5c039800f1e3600547708f0507f642a402092a900be0324049923d285e1e4c14e848d1bb616c42ef813d003a216c1f540c9801e3c6c00a90a91dc23c1431c8dd500e60c5c02f821f255203dc0fa831b015240647cd8f031f9e3b348048e2b036600940978091080a114c026896a81530d4c054834910c2218c9f98341051219841678b3280bf3b8478d86391baa0fb41169139023e52dc02f83530192218c2a04073801e3c6c00a8ee11e0a0fec31c8dd50ede1e6c3d08017091a007418b405fa0323b347b88117132100761a4876710ba21141a080a90d82021a00bc34907f60e9405f93f3002e217407684010b921b1c40690ba802f0d241fd800f0682219c6d780a9108a021a00ac00f1dc23c6c0208017002a030400e918b1b02066444c80b100e64fca00ec05f07f6003c7708f1b008200540608099229e036c00b81bf01f251dc5a58751219e05a400e80d482d346d42ee87ff0e3a14ca06ac0f9001e3b8478d8041002a030406d947716961d4402f81bf07f602648a79243002e255c1a4816d2a92219c0b485ed1086211423080d52ac905b677090cf0ea23c6ca3b8221037e010491e885b0b2a0bac34885510a5605042d792b301520e8444584190e222b4407283ea81f3017c1fd800f1dc200548a7924301b6005c058807327e62184432859512da1fb41a483411b5e15fc07a822d2ab2047c3d494b681eb17ec0548087a0321cc480f4073801e02c402f83fb074a3b8478d8041002a030404c8095247a490c06d801707aa0f641e889cf031a15c42c085830fda124c039822d2ada489422f835f00c629f460787c9180501ce020923d0182087c041811f1116427ca2e835f2e96168c031807280bf0fec0078ee11e36010400a80c10132025491e80db1baa07aca3f80870c02180c05883d507b20f440c681ed0ae216042c187ed02de2af485a84e8802b036c00b800f1dc23c6c02080c7002a462c0cc8e6b01624fca00ac0170bb6003c78d80db1dc2010406380b5002a021ca3b8079016224849f9401581b605b400b85db001e3c6c7708041018e02d4043801527e6216c4308865124246941e14015801e3c6c06d8ee10082031c1fd8087037e0e940b68129018a005c8b385db016a12344ab87cd01da02c41a086930c960d4491480f90952017c8b583250ad6161c00a801f088e03d416c830f07ae1fcc0bc8a89169a2ccc5b38b1307161b9c6674179a62e32f419690bb12f649342e6898514e6229c53d4015801e3c6c7708041018e02d44ab8015234a05e40bb91d282f320fc38b83ea80bf06fc349864904420c6432285470dea469402f93212ac903e60078f1b0f9a123406d80ed002e459c05883511dc20104063834107f6021c2ed80b50aae03a4322882b234a0d2407c86c1296d05b600b85db001e3c6c06d8ee10082031c05a84b102361544735855727e619144d88087044202c605888350b420d6a06dc017001e3b8405f9167001e3b847628317001e3c6c7708421211e026404a80bf0bb6010495f89570bde3f7c1ea83d9139e06342b885510d2e12c437180db056a4eea06dc86302fa41e44b94017801e0fec00b89cf01b60acc0a340db81b63b8478d8041018e05e200bc01707f6036c0078f1b1dc20c5c058816d0692218443193f306821df415a90eb123e06fc0bc85df105616f435e81dd030208b4aac811f05c106060ee86470cfa0aa484d811b098105e60588f1b1dc245c4947826704c2091c7d6853f1dd505b605883a501b63c6c770877927e6216c4328341027645c494780a904cd04ee06d85d1101206040bc8cbd21761b94adf912d2df9032605483488163587c13082471f79005e0078f1b01b6005c1fd8ee11baa1804a3f808707aa0f440f680b11c0201048b880c721ed02c689c86b72b99021e7708f1b28fe37b404380b11fd2086480c40b186a6091c10c8f8c81530e8c303408784c2092c7cc82191f0d005e0078f1b1dc251fc848804105fe0fec00b89450182031c6f682191db223b41258ff2802f3b8478d80410382))))) (q (q (q (ReplayFast.packedGroup 6 0x7a20f5c02720221c9c80c875508aa187410491151ee107a62938f1b1c0e04a20f2c1e31e86149c808872703ca079c05a91391e363b3493891df1c6a5204148901f0d3e3dc40fb89da83cf078c72741e583ca078c7a181c7080e082c86c41e583c601e4727891722721adc0ef41e38006077e0e393fe83af07fc1989152839f00ec311821f0c0207120e3c00f2045070e14880c280cf019c9ed4197801e100a065d0a9005e4cd435680cb2482396c3a786310dc249ec9f4854d0a96232a0a9d083024d032e854802f266a0af46a28819104230da033c25904be3952017d0a90c6200fc0178067103220840658d850dba01943568d6924b9052604b80951ad2091487440cb80ce1b3c40d90a91c6a3c8a033c02f007e42a486186df24825b3c6b48245049a12f425f86a907724134099801f1e4609146b4800f032e1f643f087df1e3201649ec8219045e1cec5cb40658a72091435683a0805f00bc85490ca805f00bc40d90a9218635a412281c702a6070c31886e1097a1d2c3a792c51d7a152403386311036071c370800f00c9019e0a482451ad200fc48b80670cae195423892892aa20594065819c80cf08a478890f6805f206c86190a91ad209140e38153038600bc42c9542805f182c40d8631038e1b8425f803f21d24134099800f003e01943ec87e1005e078c0334065888a182c40d86311d7a21a42a4860d0b0a019401741c790361aa4366821d1bb1054e007881b218642a431886e10956091425f8d6907421d8c2e19107209a054c43481c702661d043a5874f007e0ff4b4780a9076a117c95781ed1e221a220e3c39b2d1d054e01f83a10cbe1d8c3c387e702a5070e30481c319d612fc30586090e8242a486182451ad254849628149038e00fc931946312b9071e049904d055620fc40341c38c1618c437084bf09561d3c85490c3048a35a401f87db10b2070c28b904d0b8604cc00f41c383d200ba0e0cda7218d06e60738bf106fe403480b82b1174a13f45738bfc83671b5402080c1012a21dc6d380bf290a1b44004868f2672020c29493ef1f4a43b421e86bc834b0dfc07390170562141481f8ae7173d067e9998128833721a4791419990d63c8a0cbc86f1e45014e1fc8052830f2194205417d82fa393a0c0c2f7071105f61e38f1a82f31894173416b8d1a05aca3f8397011605e43ee8d751e36234cae680971f921a34a3f8397007e022c00f817d059220dc17b417d812e00fc8858e6b0bb6474c0bb801b03ca030a0bcc16b0d1a51fc0bc911911121efc0bdc265062905e60b5868d28fe0e5c04595cc82d7393c33f868d02470714022812322f605ac848873e82471a44091909b0e7d048e3178595024605ac4af416f8db23f7a0b6cd0119f213dc59f4169873a083a0acd28d0a6101f601b809300f9050e9b4902a82170e5408583bc827b5a44821872d208104ee13f818507e230aa07fd08d23161b2479d84c881f318c4b2340f593e2039c81f40eda6664982072c7851601036e42a8824818f1b4c478403d8506185a00ec18518a1005684686fc801f005400e80c71342003c727801d007a51d430180c7002a094c12040c7807a003c00a80c71c9e007401d80db1bda51d43018241013a243c09385290f05036e0a19494818f00f400e8015001e047c1fd8e350c061acca3a9129018e0f544ce40c7891a031c42e886510c626a2063c60906820e1caae87df034a036a01ec01d002a003c1f683fb007a51dc10f80ed07aa0a5c14c80c701ea039408f87550681039600e9477001e0fb407240f5870e047c07240c787f6031c076c01d007a087ca3b80ec81cb03d413182611d0e397471f873701c903b600a800f07da5204866967f01da03d607a810f04be021c7b8901924a23b3207ace411cc23a7c74d81050e624942076c3ed04c609847438e5d1c7e1ca4072c10524a100f600a899d002a0fec0078e4f1c6a182400e8037012e0f541488229007a1f7c05c80c1010612349f980ed20bd00f61fd83d5007a0c8c17b90ea81b700f419182da803b005400e80db01ca005400e899c81cb455c1fd40db81b6005400e96b91339036e6f6800f003a22dc45980c984c20834797401d802a0fec064801d11c2048200ec0c9003a0fec1d280151c6a01043018609038a08b406d83d7052e0f540948751219e039429284b506821a4c3e688610fca0d2434a813a81cb4fd400a40dba9020052064c0151dbe032406ac4a5028d032600a88e107f5031e1ea831680e7098412f8de8803b0fec00a88e1003a048400a83fb062e0a441e8823b14ca08f200ec01507f60a44a4040179e363b846ea947f0c7202c200ac00f1e3600547708f0507f642a418d8041002e273c913801d00e602a4130888a8153024c95f80d7003d01ce0078f1b1dc20054782831b2152005c91383fb139e0f441ec83d500821e4c2aa85590f6e032454482b3028e031c92180c11506026419e956d150900760078f1b1dc20054782831b2152005c91383fb139e0f441ec86391baa07d4020801d00e6087c3c985550ab21edc05480c980c60a8a054ca7d04660db47758e171f023ae417780ff004a013444b888100d901ce770822d2272222c054817b14fa08cc7af827b1d7100761108559003a017e4da8a7c803b08cc1b68f81065e3d7a00bc00f1dc23c6c00a86391baa07d478282e92152) (ReplayFast.packedGroup 6 0x407c141802501ee00d403a8e2b017a402484f9091096207648088fe91602115400e4075804a047c10f901118ea42442269008806b001401580872032407c0118ecd004a41fc01a909118ee402426880bd2022047c715403588920014043901900463b3480f8283004a03dc04181d91c563fa4580801d891e0d74b4682ca800b00946df8dc3000a3dc401a801d0d0e088414a947f1dc1007680c8035000a3dc432980231d9a00940e88ee100ea047c31183f32022408cb80829f0e76003c7ff83f1003901d601a8025000a3dc40e88ee10082008c7668f9b012209d407b8dbd1b8238ac094804d0436033c09d829f1ffe11ec1f88185019a223c448887f1156408c0078c4d184a07647f48c3906660cd403a81ab035a115c22585cd2bf904ee01a8025000a3dc40e88f9b1c56008c09480cf1dc2010476687212046003c4228fff08f604ea067c21b00463b34026809104ea03dc266851f0a36033c84f888f201221fc014888683a3194c14a846925e20fccaba4035800a3dc478d8e4f012e05fc14a8242800b00d4002820103ee38aca3b8f42800b00d40028e2b28ee1c62002c03500463b3402880f700d604a409090cf201200a40368035004601ac0948121219e4024323871900463b34028827b10f622ec0e8832b1102239443e88f700d6072c01285ff28fe0ba47f483e3065e00141b48fcf1e061f34850908510164082037c62b130d0016174862f0402008c766827b00a20094854831920423f3c19781d1117222f445f88d111ca220cb8b8367000a1f349f6806e806b406401a8ee11e36077c08f8e2b2032080c0e580f705ca4024116909083bf008c766802501ee079a01ac0231d9a406401280f7006a38ac0ef811f03cf40444c8873b1819077e0118ecd11c622fc449827b00a2009407b8e89011e23d406684cd030a3ffc14c8721108a408a01ac06b004604840948097040603dc1729009096248ea011c03502363b849998035023a38ac08d8e8900463b84727802501ee36fc6e1901f03c6021c0ef81371ee1077e1498686826f0804027827d14d100d6811800f2022009448e81e703d240440129023001e247439d90190c5a1ccc80f86471b7e370c2358b4b0256010c01a81eb095221b4437909d02de210437b845d026e05da01ad0112046003c012803503bd07a60f4901103c61cec80c8733203e191c811800f004a36fc0f5886d10de427441e8fff07e251940f680df20fa3b8443a8f1a83db0dbc3b98dd12e7d07ae34882a11fd20f8c7b881ff081107a680881e32046003c01281e789a6037c0ef41e3a046009402dc00f123900d606f8d8f01ce16da012c05b1c5600d480c821b1fd20094811800f07f22ad201ac05b1c5600d4012864d2046078ca278fe9042e079c85680dd001e3fc42fa41e780b6079c0944017803e025c00b41e383ce016c4bb8034813f085c7f4405b806a016c012809f0a52047cba08e4e813f027c3aa81e328ee393a0f1c09f0eaa078c076d47701d9027e01a805b004a50eca35829f052a1c247ff8ee11e36010408f83db07e251dc80c875b001e1054038c2191fd100d601281e30e4e03dc7b880351c5601c480493fb2032027c3aa81e902323b34928909107e23c6c2c48ffe83d301c48048025021b4244727409f823e506c72740719ee201c480c80351c56027c7668119023a21e4770409f8406186c31f80351c561c9c07b805104f6238c92888bf11820fb444989250cd61134808811f1d12519443840719ee200d471581e300e23c6c8948e4e80e33dc401a94771c5501260ff8fe8806b081401281e3009200d422480712012427c78d8e4f23c24a12038c72701ee259c227901903ce4042024c029004e40248488f42806b013c012872701ee01c44428925006a40644b381fd0412027c8048f430c3201248108d932cf500d607b90230e8a1e0480f4025804a0f8c01a40eda2523c6a012c02501da4062012c10d1c5600947708e8903ea078c07b868f0442427c7b8900903ce4044092844f266618dc80f8a5310f5079e3a8902281db043471580251dc2078c32d822d0cda3b3409285292046427c07681ec821b0094770872701ee087c1128f7120320f8c9288ecd266604743aa40258e4e03dc0869019004a38ac08c821f1d9a3dc41f19250804b043480c872701ee0094804896703d63dc2012c3e3021a078c39380f7213e1124294875503ce40640fa92511ee244547cd81e904ea00941658f03119a42a44a180b10cdd07ae086901903f6046c8118ecd0e9207aa0fdc029021a406422983e303ea1c9c07b8755222a3e6c0f481e783ce3b320f4c27503d104360fa81e301ee1a3ca3b8221210e38ac7b89009009e00a481187450ea2407c808810d089e444a01ac03520323c6c727809703c644a406081e71c5608ac0218ecd222a07b680481eb817a407a01acf1b1c9e3d0c0fa81e30e4e03dc341868f250a402401a91291c56079c76690230e8a1d4480f90110506113c0f4c2cb284a01ba0f3c1e303ce3b8478d80412479079e0fa81e30e4e03dc999901f0cda3dc47958e2b22520474727822510f107963368f7083c703dc6df8dc30a4e408c80881e31e86079471581e903ce071c78d81eb0e8a07b434783e328ca449437c844f09fa402462684bb2c2e030a0f6c1e31e860794715820d038e101c0f4c1e303ca)) (q (ReplayFast.packedGroup 6 0x266a024c049089e091c70c4047808e012422682471f7501261238fae808f091c7da40398d7a178c4344035926e07ca016c3af01ce018c3ae8a6b0776435a015c7090df600ac96f8709005a21743a4884500564bc4523870925e200c471f8e79006a3a02018c263000900ae01688450e92217438480050056092c75a84cf00623e5a01ac27f07de2962015c7070e123b840168745003a0104497802b006a08b2016c70909ae4bc4419402b8e120074015885d09ae520c419402b8e0e1c24015802d054200d401c821b092900e601c82011eea1d147b740399c5e1d14714402d80561c04384801d005a1d143a488450072011c51882b70329011e10180b3020a0fcc75740399d96403c7fe8031820e09fc1f88a58805b00ac3808709003a3b4c01c802d203a1d1c80b8107146100b610d82031c5e0fcc7ba402b8e1200ac0188ed3005a00e6384827b04ea3dd447d8fa080631c1c38482a101e200d47ba8e2f00620f7c9998fa102260df452640318e12400c13c8c6480571c1c3808709003a1d244228031054203c401a8039290631946ff859f1d9e00aa01cc03501e214b42cf403580ae346c0778ee0806311e452380b329060fcc44582c118c500b60828a4c805704547b6401d9c9e1dec7278f1b012e00744698fc921ba00ac5c88709012e3f24ac585ed055a21442b78583066e55a2015c7091e36393c04b8fc92b164fc40be801d0bda31fc14b91c710a215bc11a953f054d00762f68e4f0f2e1c2400e8f1b012e00ac1498297238e05f47e4876110a215bc0168683046a1e92016d139045500ae3cb8f1b0e1220bc002802b05221eac016825d1d5900b60fa8727005a0974789402d80a20a32015c7970e1200ac4b1884c805721743cb8709005621442e08191033900ae42e8472803b21649154005a046003c1f1801d000a0652013c0470e3d0096047805104f65c54471401d804a007480f802726663c6a013c01d203e4ccc0ea8005003a407c81187490a5e3b842588f611ee2024c4168fff1f3609cc26f848d004e0214715814300f9009e0ea801d203e02340898e2a804b0414766402384fa0fbc0eb401d803a065c7158113000a0f8c0ca401d838e00740128ee10046001401d92be8047009400e800500461dd47b840239d9a3e6c13b86a5004600743728dbd1b82072c320967700a20aa445c88bd118251dc46888c3124a23cc80c8087047241947f486f309aa1cd4417902121521e9c8448f0305d23f3c1b5832f025e0dc41f482d7030617dc3af815d0206081c2c892c724990096118801d00761b94a3b9019010e18f4012821f1fd23dc40138ecd0056408439a893f117629544708ffe8057007401d823128ee40647f4821f1ee2009c766809d00ae02ec13e863d000a42a42738f0305d20c6c7e7922706220cbc186902b1172230414b84cd11a223cc7ff90510bf206d41f783c51871009e13e863d004600740db8dbd1b82238c02888b9117a230445d88d1124a23cc4648735204242a42738f0305d20c6c7e7832f025e06d416b85f70bfa1d7c6b3943312b21bcc3e8843302e2057448c889d118a261413693a701fa0b2a012c025021e041474491391d990096011800508f1008e00e809f1c563fa410c9477203100767a18023004a009c00e8e2b00ae393c0fa808904264062013c0231c9e3c6c002802705260a5c7b88fff07e244e471581131e56408c00786ae804f008cb3f8f1a804b3d0c7f4820b004600947158fe9006a015c7a18005004e3c0c0188f1b005600b40d78627201211ac93b402d804a38ac01182231ee202747a18f03006200d48088005115a22c445d889711560a2c7ff82972ac200b403e8e4e805b060c781812d028a039c0318117035900ae7a180271e0600c401180251c563fa401a805720221b94002901920a6187431e96a5116a24943358449089a49dc80440279fd2009c80c802b115a3c6c0128e2b0072008c01a8057044602ec7b8812d026a3f3c19781d3117200b446894588057009c80c80251c56008c7f48035202222ec78d82231ee200ac39980ea805700e47f4802300560c741b28fce8057015c24d802a804f008c0128e2b1fd200d48088f430cb6187431e872f005a22d449286690cd60d6c0139020805b3d0c0d7802d22723a2201ac0571e86342c1828f03007204d4015c0bb00fa093a013c449089a0dd4804402580463c6c0f280231c9e3d0c1069011022a009c0028781089e402402192be80473b340118e2b020200140a340239c9e00dc00286f0803b08447f4400580463b3400e8005203e0a0c811800f07c62b1a00ec005203e008c766801d1e863c6c72781e30e66021c8089023023e003c715820d004a00ac7b882911ffe0fc40c28c252e021c4c23d402b803a3d0c7278005203e078c3999011023e38ac01380f7026d009600e8f43000a078c0438e4f203e1ccc80890cf2012189c08f8e2b041a008c766804d01ee089c7a1802703b23fa4036887d115e06bc7ac8d0b060a412c781401d803a3dc402480231d9a0144002901f285a22fc44180250e66021c01a947f28ee00aa01ad01101ee0894715802b219e4024014806c8057008c090402580463b34002901f285a22ec464828301ee0f8c165401d803a078c0028025010e408c1df82210c5e1f7c091401d8056406403880050056021c80c80231d9a) (ReplayFast.packedGroup 6 0x2941c18f48814b065c048817502ba1f344379571032e02440ba815d0f9a21bc052818101ce064458040a5832e02440ba815d0f9a0544035886f013e1644073805f07c21e4480180a5074e2f245e680e5178a501448091f48123065c048864283230ae45cc417d874e05f2048c2c3012105f61ae8fe0812302446064157977a103c3874091832e47ac404809102ae1c540a1806f25560abc0a64091ace2215489d8269084e027c0be809100c640340c88be503022f1a0c8c0632ce244ec42a840f01f22f0c0c0c35d1fdd02460be806300be027c0c0809106fe2f920c0d13b00be0dfc07c409186fe065c0dd885503021b9438086fb0e0e229404884991049060642a930f23d6104c8c1951b0b061f142d68f79087d05f60cb809f00be44ec42a8269084e05f45f38bbd071640320bec19704d244ec3dc885501ce304c207837f201902460cb809117c505d60cb864282c3415438483e10732057407381611f1e231c53d83a71fc1058606e81a9028d057618f917f094601bc0ae8021029a456415b815a82bb0c7c251815d02ae130c04f8171073205820b8c0e7150905862e593f110061fcc42c940b125244cc40886bb0c221d4a0aed17f24a60c7c3dd939b2bc5056e0738a7682af130c073831f151e48cc0738a7d14ee055c15c8356801b24f4006883882af2164037913b23b61e5494b94b9084e023c5988743034a06e204fc157032e056c04f8cd882b7065c1bd415781ce2a020a8c19702b500ae0cb910f24ea21bc1da802a829b05340738a74829b065c204414b81ba04a20a4c74b0e9a01da0a2c4531d0d050e0cb8c9300c62e7209dc0370076393a09cc1970c2a2fb204fc197013d04d60cb93351c9e1ab415e8d450b5e04d40618241001a396c40b884f10d104d67278451266a393c42f8859131e04160828320825f1d3cb6740cb8196453c99a40cb8efe0b9c065877f05ce060436f40cb8dbe032c19040ef80a24cd41228d6902f6032c19082e70272453c48a80ef0fc21952028c05106860412077c0ef122904b67278e351e3503ee07d81028247065c5d44115853e3dd207dc0fb264a003484c839e81f70e7c26b93f51dbe1bfc8574077a01a38bc227901680df045442c87bb05924f4498f87010df64a643f5868d00de187c0a8807701f5045608a885929a904560cb859510b20b240a88d95070a3c1a07fcda50e021bec32f40cf9c9e033c77040f9832e2f8403187b8819f04aca3b8878817b0ca47358c808167065c674850b0a1e3442052c1970165023e0cb840a807b065ca32400b832e023c31c803d038a51d40528e751dc2206c43787df019e002c7708cd103de38041e680bc819f065c73a886b1dc2431440283cd233a33440e2800b28ea4b340f88e01017b065c06c8155172d02960478639007a0714006812d011e00f484880a50bbe206c79b40a5832e023c31c803d28ea21bc97a87df032e0ff423680bd172d023e72d93351c9e206c07c403d832e42a431c80ff1b4e0c6c0de8123007a3b8440d9241079a21bc43588050fb21f7c3f09399011e0f84083408f832e21ac7708cd10dde023c25983fd020e05841ef92270296007c052940f069a2472047cee119a21bbc786810707be489c0ba814b003d00f60cb8da7019e00f408a92f5011d04560cb803d019e369c091881b011f00cc061403d832e033c091881d10de4bd43ef8197219a59fc1fe8005011e098c39b8e3f007a3a2a067c197024603fc31c81f504de045440e886f10d64bd43e687df0f1220bc46d83fd000a023c49180ce822b065c09180ff022a06f46d38639025e21bc43592f50fb21f7c019914b211a246c26484c7038610b4233822c825f065c09180ff022a06f46d3863910362054019908d0b86132426380a1085a1194233822d03b6007c0b993fe8247065c6d386391cea135cb2385df1032069a08ac1970f361e844378e7525ea135a07fc1972152462c273800d022a048c2ed89af025a03fc437412da132135a091d0a92316045409185df09ce00341b990a92316045409185df01ff206c07f412389ce00343d68240822b0e7c770881b233a0eccb22410f832e166a083c19727fd0416065818082071144078d3c304c23d6a077c08d126103ae3f487ef0f7a197a067c2631d1500c612f8030819b092c7c340bd800a1cdc04740bb8d820012044c2470111023e1318e86811309847c640878bbe1af4043878d104d021e35e84352381003e0cb800f010e1e5424d9335001e3c6c04384bd28261e5447e40879e361b5c044800f08163c8c40d8817011e4cd425b84bd016e02d404380bb08ea01ec00f40bb801e022478d86d71e46206c40b9335010e102c25b80bb049a245c84984d3081a039c11b40879ade14ec04389be817712dc12680b302ae4302059c4d31239027e676806317bd0246073806319f5023e78d8f23102e206c2058089001e35bc99a8245029243a40438917011e1a6cac088e90ce1023e40d8817010e459cae68564810f35bc099897d064d02162408440801f003c0448356801f3c8c99a8f1b001e02dc39380870dae206c40b8d69048a02144df408da66a12dc78d40898daa3c6a007c00f0815021e6b583dd001f003c7914085810a053417d408592fa04cc135407da6d21e4c23d407587520eb2038ca6b1462018c407405186860c82026c9a31ad6))) (q (q (ReplayFast.packedGroup 6 0x65c3b941c3832e07320dfc19712c106860cb81a0837b065c2ba41bb832e268a0dcc197037506de0cb8312836b065c4c941af832e10aa0d6c19709a506ae0cb838e8353065c4ba41a7832e1ee20d2c1970fa9068e0cb8a6a833b065c4c64195832e0b420c7c19722c9061e0cb8baa82f7065cbaa416b832e369a0b1c19719fd05860cb8c8e82bf065c65c415d832e33ea0adc19710dd052e0cb8d068283065c5924139832e2c2209ac19717cd04c60cb8be0820b065c53f40eb832e2fa2067c19710d502e60cb886c813b065c1f24075832e2e72034c19716f5017e0cb8a9c8097065c1f340398a76030a01ac9870641006e2d2822b0299006600c85b10b7616d42e08035097a006c61b9334803700d43668633095e462c848801b0d1a3474075890302b61d043cd865f213610f4873821f0cb1006e0cb80350daa12f400d80190b8216d42dd85b1186e25d201ac019006a2fe4293808e806b00642da85bb0b6212c401a8f1b011e00e402587550eae041c061812d0c12052c23582f31b9605aa025cf1b012a477a01cc1970032023c02193ff0096062c36c40358032010c01c80950171006e89d80190b8216d42dd85b1006a424402f8e4f1e3612c404a90670df64fc43aa94d9082e54fc06185c10c1e567400d831480bf00d48488019097a1b348339334806b065c01a86cd0df64edc00693fe8073065c00193fe806b00d43698074806b006483380351cea12f441940358032419c89d88590072010c25884bd012a3c6c8c5805f0e8a42543848845099e01a40cb802d006901a63b8898080bf065c00c9067007212f478d918b012a12c4021860d0b821d549db8851044a088433b909b07421e3cad795b9156e050400f856d0ae201a40c5855b21f100e699a81070006023a00cc19700be04c406784af0c661b3436a809d0e821d2c00c8139026a00e4434883f020a24ec0cb836302be087c180815c82bf065c1b1822d03c2057601683aa826b462c68e815b0f36197c84d81870106439a082c83f107654ac1c09438803304c4067809d00be04d499a874b2a56426496d80190f16041204ec0cf013a057409cc1970272369c467415d813a017c09a409d819e11440cb80cf09721b5431984af0262017c047815d2cc21a34112877712ea049404e8fc882bb065c2d9815f02ba426c0b0871b12e9058668e929f0ce6184a0aec19701060494999894112e9055e489825f11bd033e0cb8157019e148c02f81310a4e12b409c8da70942170c0ae84d682bf211c478415d8c761d447708187032e00e4b368fc903ba3f4c11640cf80be033c047415780be393a098c05f212204c42578e4e8263424402f8131026b351472782bd119d04c6098805f2122065c09a819c826304c4848805f266a16cc2dc85af0a7a049a098c05f09b6424493d805f897612f4098808f0dda017c8488fec80bf12f402f860300eb18ec096405f811e12ec25e86ed02623fb40cb84bd011e12ec37681310962462c001805f1a3a055c3ad8755007220f43828fc907d201d4267405f832e16cc2dc804302ba055c3ad8755007241e432887050c9e5d443b8883d047e017a0abcfc902ad0576346875520f2241c3cd865f255219449cf415b8d1a241a0abc1970cee00e4419414f81620072098c4bd0262234c09cc5350012426a098c197095212ec6d385c281f3065c07c8157013d035e0cb8b2a81230e64002407188ea027a02fc19705a20f9c2674035832e1d6c3aa8869108a1c241d584ce804f2ac4006401d803a2a32010d2b9013d00760cb86ea801b05d400682bb029900360cb800d014a024402f809f003a0134037815d0b220d6401081390eba1ed49a291bb0bb22f9a010c197003a013400680a500de0574048805f1e920cfc2ac401d832e02441fe8021003a0f8401a81970566009a01ac19700e1008600e83e1001a029401080e5006a2164422814e806b0df4141827b1f4240944738f74804300741f0800d014a039409880d7004205740158fef108a3fac13b827d1f0e00d47b1402190b200841be8a351f4104c600680a51da604c4760414f82ba00ac1418fea828734a43a78d1481cb056c0a1401d832e0034052801d0b02160c0af814f01ca00b20a7c00d014a400c7f0813190b200ac0ae40e58e122144401877705ce4e742f181bf02f608bc19087a30c6204ec0a7401d832e0034052809100be007435f815d00563f84016870926d2063c2e088510ade1ec43e082e701ca039c0be8bc902c22f32072c19700563f847e183711f0e00b40c785b102721d741a5833916b60a4c0ed8cab0bad00ae0cb88c70c850076341868d0eee23c43a2874b10a21f04015817b1e36007472787a5012e0b4c96c9369136d00ae0de884f032e00b416984ce801b0294048816507be204c0ae8181005639dc072800c8057065c0ca8091014a204c0c083df0262159c2ea927500560ed43a48745000a068c8078ffd02c6427c803849107e203e20cac197013e0244052881302ba06041ef865b0cce053400681310ace175493a802b076a1d244ca81a31a2a058c84f400d832e05941ef85a70f8e569c851927d05b200344098195224206fc46f80b10bc60ed20cac16507be26042d387c72b4e428c93e82d9001a4cd437483ff0323245405f4181832e0ff20aec197063e1c52072c9810d450296048805f02ea) (ReplayFast.packedGroup 6 0x16402a8b4a80b31b7c6c286bd038101560058003009e487c25e852900b1013e027805480fb06ac0d384f900ef05740738c0a80db01045a580c0809f01b4001800b0286027c29486752c62013c99c81d528d2040a036c147022e000c76e800a80b31d3c08040038006051c231800b00b2010400192be80b3000c0a38113116d000e001805586ae00f4161802982ea017a011c0050796092c9fa8f96800700a400580030032008c03b8103009e027a011c0290006006400580172672008a001c0290016000c02a87570eaa1a3c00b405580aa3c6c014819e80ab000c014800b009e48fc848404f83aa4ce4a3f40298052149c29480038016013c001805382064fd4419404f8086427c03e4029805200141ab81d7001600040c6911503b500a600283570d860de400590cf016a149425a800100523c6c0838fc900b100a60018357001600143968029019a4f5c7f54029800a1cb4161824b001617fc17480170442000c02981f501ee01547ca8f9d1eba00a41a8804f00da1f341764055800a1cb4161800b0bfe0ba400b82210006014c0fa80f7012e38d48ef84291ee6402c3e6804f0052074c1b44053801600141258e0d012e0d5c39691df1c59008e00180050046389c39c83568047002c04f80050496008c04b805323be0592029c00306ad008e7ca844f1f2d000e393809f0016005c0fa80f7000a014c29381d50e8a0974125819700aa37d471682210006386c0bd8e0304fa008c711829702310156002825d013e03dc02a844f0052404c1e58221026e3db202ac09f03ea03dc802900b1e7a1a841108f6b04fa3cac02a80e709fa2a22029c727013e002c00b81f501ee001404d87510e8a097412581970156014c802900b1e7a1a841108fe31ed609f402a802313b613d427e8ff91d8e0a5c64c405383ea113c0149013079608847f28f6d009e09f402940ab84ba4fd46fa409b813e002c002825d03860422005c09b000a06d40758155013e079c26b800b04c61d440a28e828017026c26b80eb000a0d5c36080ab1942002c8de80cf026231a40a54131813600143608155001a335a055c09b000a02ac1ab86c303ce055429581a501aa037c09840a3a6664ae407080a282ab02ac09580ab0a520d5c04d80050d8602ac2928378826306840d740eb8136001477080ab01d6079c294846506ae075c99980d481d7026c727909f0156041c0068010813703ac99a81e7026236cc098809f01d6026c06c81e108a6078a098c0eb03ce02ac29493350c6a14949ca809b01b205541ab409b83ce03ac3778d4901561d3404d81310a4a1a9c36f800103be429c0c480b901aa041c016c0dd03165c0c01683628313079c04d80eb0e9a02ac29286df03be352409886ef214e00043ee846101aa0624083409b83ce1d3407593350156026c06a81e90002214c0f5852b01be041a0f5c011020d07a60f380d501361d3407593350c6a1bbc6a484292b020d4436e8649000202e440b88510a3a062c083409b83ce1d3407586ef1a9202ac36f971b22c633444d284b30a361aa48538001019e1f743f293991a26035404d818b02ed079e09580aa83cb1d2c73a41e39bca092470641e19d0609247ca41df903e0002098c6290e9a149436e40eba7160352056c5df1f9220aa055c147022614b46f281b505820b1405580ad000a04c407584af0e9a1d3c0ef4101828e38bc08181010a8a3b4a0efc5231a52027a0edc24b0e6e3e620ebc72d0e6e406a0e1d3f5000a092c7068f9908a63e520dac2631bc90636116801682f7380c7168e2709de37aa090c3f71cb9035609080d482cb1ce4396901282a3054410b820b1be9054670d820d1e6104660da8a76821322dc18584531e79004e00980930399005e00b808e813b197404e405d9146073200bc14d002e017203dc1cd020d005e00b81db0276010408481f91e361d4428a92c880bb076c03d81192486053400b80c1247a025c78d895728fe07140b58601020e07342b885810b06059417a805d023e14a43a4809f0552075c15d81c280bb2d2c238805c82334244021807da3fa3c6a03dc01703b6023c05a80b70a4e041c00c8dd10006053478d88a3031a44e4aed81f880b300340bd4017811e0d5c00b81db000a0534236811f00c1005e08381db00b2007434d807d006e046403d86b7002d01f6a3f8059029a076c03e8571017205440fc864d1cde440cae991ef031901f60a681df03c2160c03e81f883c305340ef8059241a076c78d81f90a2a01f40c9834710864efa0efcd6d041a34ea03ec5ef05f20594b808f0080b31f743f285ef03b601f408c86b728ee03b44698059122d01f63ef81db28fe053478d81f913760a3c1948323007e436c03e41db83b60afc0a640bd8fbe02f20eed1fd0182270436f8d69048a205c8264117822e044c71341db829a1d2c0ed874b290a3d0410c8f3083b7053410584dc82933f8c7f2844d1fcd050e0a4814283af380c7b584531edd075623a8d15013d074e799806c83a314a404f41cd8d6e25320e5c43b013d02463608090804313cc2838020832f3e547cb844f089a38347cc94770e963c6a07fc68b10b236943dd859727d603fc3cc84310c12157a088c84b022226f476b41639822039c0b1402d832e00b20b6c19702d906660cb81988337065c0cd404d832e01320e0c197038103d60cb80f4838f)) (q (ReplayFast.packedGroup 6 0x213c4cb80110aee16042c193950cb20c241544043857a35147279335002630dc40b80ae8063410471c8453205d00860528010803700c42a98e868027177c02a80490036023c2d680131dc213cc43c812700420d5a009c0490bbe015402d85dd251e006c022813b011e13cc060806d013e020c0218013020d01b62ef804900a6207402d93f500aa006c224809306ae01340a7404589e6000c23a809f00da4fd404d83528037023c02485dd0bbe016c947805528ee006c04f804500db000c036844f00e501b6018808a808b51dc279806c8037016c04785dd0bbe4a3c02a85ad008a4ce41ab807d22da006a022c05b28ee18bc04780490bba177c947805509e60534a3f81c509ae3b840928045103a028c17882bb02d901262ee85df00b601542d6881f104201240a380bf012e027c0a3928f09e639d49fc80b30eb25c84a3b868f1356042c27d40b39cea4ccc08840978a2214240d3404980b6208440f85df00aa012473a93f9009a007404b947702ad025e73a84f30e19012602d86351042207c2ee85df251e01542d6804127ea48f404b804d0366007404f84f3009251dc02388de80930124001409789e60d5c94584ed00f9016e02a84f30bbe16bc2d685ab0b52025c72780f1002a3c6c05f881d0d8a44a40948021072e016a04bc81f08a1024e04f80b30a0e069a010c07d2666037c01081be80ab01540188055014e177c40f88210126396c31a94771cea51d49fc929f02ae0072049c05504be000a02ac055011b05d4083402380460f2c9fa8261296d022e74882611d0501568bf805529aa039c2ef881f011644a49fa8003002a0e440dd408b811652dc13080228117047c037c3f700050156251805510aa022c41084d680ab17142ee80e70946013400e8055098617cc493913d00de0fdc742406f809a007407385dd0bbe14a404f808d00de30549d38bd4811b039c60393a717a501be2a18f1d027e1dbc037408b90aa036c74c8743082501be2ee85df00de207c727928f05e101be72d928f0779019654780e701ad00d633b8683006a022a026c85f009a1e5407d404d90be2094081804d1cea3da43f4404da7024aaca42404b80de456407f800c807f0fdc80b402f805e02e406e8106805f00bc0bf8393020d00be05c8f1b0d5605fc3078609009600bc1ab95171e360664126843500f900be01f802f0126183c1738320809702e4049817f0c124cd478d84b7023e046c154804b0d96490c0cd963f03e1012e78d802f01261aa4307860900963c8c99a8f1b096e206c0ee89c112fe06f408383610099012e99a96cf1e3500fe78d93350c12183c046809701720d5c049817f00ca12fc3b6804b032a0aac08d80e1007d019629d80931e361aa43558065009617bc9af40659e364cd404b86090c1e023405c809302fe0aac08d80e101ba065403240978c1e182448a914e811b10d48a7406586ae032401fc0cf00fa40a2017c02f0266025c78d9335005e12fc8a7402fa66a00fc05c817f0c12180c78d8621017a17b41c9802f097a023425f80b500ca05dc1dc402f8c0618243078f1b0d52024c05e802f0126032c78d402f8bda4cd478d843500ca1b140178264817b4cd401f8f1b0c1e182405e86cb086a077479140bd817a066a064cf1b0d9a066205ec17f266a00fc05c862105520b343078f1b01de066205ccf1b266a02e4307860912721aa40bf8f23019e056c9cc83e1062d02e630786090321025e78d86a90d56182430180651ad2170a049c09302fe517c99a913905520aac0ec9335006e025ca118347068a3c6c30786090c0601946b480ef0b0a0d5cb6a9335006e508c78d87ef0a1a4f6440d812f0e76093204bc14d0c123c6c00e805106ae441433193d88127183c3048603128e3c6c04b9587012602e488186cb0335024e0bf9335017a0c8c24d83290a2600fc049862124c502f6ac3814d0372054205cc097029a1f7c9094097845e05340b482191cbe082c6fc408791d21adc083401b86ae00f40e340159e36393c04b8015116e04ec89493932272006c00c80859ba2059c083401b9c9e005445b8f1b27260d5c00d8685070d006e7278015116e3c6c04b91cd27260f2c89c91290276021400d80bd01e1006e7278f1b002a22dc9c991291ba2393c78d8015116e44a446980870036177ca9b408586ae503423584bb035a57bc042892101e500560358003002a0602043c15b01e1005678d8e4f012e032400a910b229e534200ac06b1c9e3c6c05c8015025a1824301908d0006234c0b58019010e10746e880cd2c361d4404f84530615032678d8e4f290201acac3814d0192000a05cc0971f921e548de910b0651005600a801b817203c200ac12d0c1e18243018e4f1e36520404b8fc9128e00548de910b229e05e4193401581e204b4301860f0c12393c78d9481128e007404b8fc9236a234c0b5881d002a006c32d955d085203d40478003021e04a4279869d0a4a05dc5ff802b1e3e156207ac293044d006e09686030c1e18247278f1b2902251c04b91df0036432414888510b06064c08340cd84c20332075d49302a5033612c8f4e8157112407a84f500ed026e22a844d1c6209547084059803234b202ac58f0b16304a027c7f91505010e2c08571212219ea005cba301ce0582000c0cf0001000e0058003009e010c25e8633085e02fc06080950132) (q (ReplayFast.packedGroup 6 0x131408380430022004c004803b00ae02c2006c03500be016400c84c50da61b3400680c70e821fd2006c05f006a00642628107001a0074021801107be00a4a9581e50056052202bc057012a4da400f40398d5a030c04180cd0011004e01c908300250186841803880a7001c0674043806a004402f8019098a010c99a90830161010e02f80350032131436686d30022010c73a965900da02b402a89508087420c06e894a806b010c01a805f00c2014c6ea80230191017e008805c806b010c008803500ba00cca3b8023079500d60218093015200d400c805f015e51dc011808480bf44e40194035800e01941ab850f006a44e40608002806b0d5c27f850f000e0194360804300be0e6400280730069017e1ab850f0281010e008804300bb0d5c027c2c3056a01d2021c0930022006402e801322720064008809300ba004c054804f0085004e001824700250176a4987230ea9010e0038065029a017402182af00e90176044803d8052005a01ad61300ed0046008803d0032131401a808f016100d6019927b21324f8473a821f0e8202041544011807a00d4054809300221d6c014805d002d004604980a90022521402ec0332272013e03c804e8023024c054803d003200d422880110e8244e484c945f009f0174083403d80520d5c01a803d009e021c02f80bb0e76395a05dc03506ae001c05480bb019e019e427810680bf00d4027824d00ce0b0c14d8299015205bc02f8ec9030a3fea05dd01d0e76405a044c75b27c2040a040c099020d00d601a80e7005f18a40118081011200ba01ac00701c203a4054809301ce005400780bb051e01e489c83571376007c3469541019600d2074ce4f01cf51dc01940e181c251fc064c01503720322070c10d0989037e26b80871cb500260338009089a395a038c0891ce901b6031806d00e1037602a803881a318cc31680bc81971784083404180820de40a080770346208c068404f81961cec399901a8043041c025806507063f9415b806500960e0c07280990f220f843848ec102fa3fac2688048802701c401080128083010402740db8082067206bc04114ed034e0208a8881a3010460e4075808201d2066c6330101032e0e4900e817701940dc80ba8193005c08140c38c6a0222060c3a3073204d205fc097015d02860508356817b0e1c3aa835680b7016c1ab402d9f5257ec01640b5813202d41f09236815b02b403840b9815a0d5a05bc70b06ad02d61f08099032502ce0e584ea8163049c0a340af8252051a034c069028d018e0318146815b07440a3405580aa051a054c0b7028d029629381468147146c0a340a18a42051a04fc11d028d026e08f814680ff01fc0a3409981ba051a03cc079028d025e06f8146812b03440a34093816a051a047c0d3028d022e0b981b6801b204c006402581fa0092044c0072c8d021e00383cc8107001c8b14081800e1b6a03ec0070dbd01ee0038cea80e7001cb8d406d8836027a034c525013d018e040809e80c31a3c04f405b8d16027a02ac083013d014e340809e8097415409c404982be039c5e2404781ce2a42022c0070351010e1cc8002805b00b4032400d801a012c42c87bb290d0106073808c807b01840024039824a051a003c007011d008e3a581028043384c22684551c21004e7d88fab089e3852008c475013e000c0098011112a113c12c8df8802711d404f80030026008422a87e280431fc40014013889a114c6f340098012097c0d840099d06096c79e40078012001c01c8013023e011c0014013807a002400380391e36010401080c11696008c0218357009a00740768f1b0082255c00981070bde02c440a925c8087024ca7c807c807b00840038053001100e60038009004244a49fa8003002a06e2010c0390a4e149400380430042005201cc045001202dc09480390152041a01cc009008a04a4001816b016e004c02480390e7a0a5ca69803d031e0e2c0344049808a000c003804781120fd4082838b027101160038043002a002405a811f2272021c1834043801202d40038013008a3f240218829001e23a40dc8016808b002400380131e361e9c8c5882b01d206e408f80028087002405b80130a76001c05a80ad09ce35d4061873d020d003e0dc8002800f002400380b52132001c00480b5006644e400780872909001e0048033023e00dc06091fd008a18d4a42808328ee50749c0816b012a0264921914f2272004c0218817103641340e085772b9a073400387d68087027c02394d50086041c07c900c808b004c6b48245209a205c7914043a50615c403d4033800600a608381830052039c1bf8a7c802309647a8400980123b8401980430026041c2f78011105618e4aa780a102e6381c20f80d48023041c00484d71dc2010c00987fd1f9220540088e072286049c06a857128361a549f4873e805b013400e40098086012400486d50a4a008601081068013012402280430c6a004c9ca80550a52002436e93f910021aac6a485c3020e00b40419474805b000c06a810f031600b4031818706c501560248045020e010c31a80550e9e1b749fc852b0d56037c496947501a90156a958e74809301140218635002604ac09380eb007651d40418d491cea1bbc083881701be034436c800d031600442454045820e010c31a80130bde0374b80812701aa073ca3b803b28ea) (ReplayFast.packedGroup 5 0x11a001c03280010006004404840038246041c00580010066002404f804b000a003404680650706000c1ef800f003a004c015801f1fca05341bc80ab00a90026000803300960014006808d00ca0e0c00183df07c2211400a800f003a02c40048e4f283600aca5e8378802b000468b8037002e1adc03c80e520ae117a001c0010066000c68b803708f5000e0198005000600ec02b847a8007393c99a86ad000655bc05a824280175354046400581a600041bc81070032001400580990d6e028400a80b7016200dc2214005811a001401080a1012e005435b8037004614c4493913d008e035c22183b70dca006a011c097014202cc2df848902cd008600c800a800b00640028097001705c404640058002006405880a10172058c00280490f6e0102002c0b10142002c27985c900965d14002801c8033023401081070046031401280d500d602c405c858d0a6224ac47f845909ee116c493913d011a5334025879d00324e9c02340198c36031405880b90a6224a4899808d003a006403287f70706588c35d84971dc23a041488d67024100960468023018a009404d806e804b13dc01280af007e015401e402389ee023401180b9020e008404c83f71d9100962c680b1014e14c449588ff1252241449389090a0a172423f8023254a127406286e50d7602bc4e180bc8047056426c4015814202fa002c00100320194019838d0d8e5adc002806300aa016c03d93e1029a0854083910d002a038a009c0970025008606b856309c1007e0108356803700b41ab4019809a0d5a00ac05106ad004e013835680231c9c03e400f90b20d5a006c85506ad00263a7835680071d041ab40018246001c0048069014a0d5c000814d0cca003401987fb01360042000c0290006000400780128007002404d8002801f003c04080d4801f01fc0334001802601940068009014a0d5c0678019001e000480e8e8f013e01fc3988ed3020e40940c180e3004a0452007c0650012029406780190146003c06f80148033003400480a506ae01a425884b701361b040184015801a00240528357027a12dc12f8ea480270024052805c80230364061801a801f535406d400d801202941ab804f01ce00240178e4f002a026c00740098022003401a800906ae014c00986b101a201c2009c009001a014c01a80de802300d4262800d0012010c01c80531ce900260068035008600440838019098a1b4c36680230026002402c803b212e4f8403c821f01620254841801f008a022c481809c804700d400c84c5002259640118e7528ee018202cc0350032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32922 : (runProg 6 (evenMask 217) (s32922,get4 s32922 0) p32922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3139 109),(R Z7773 u94 94),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),(R Z4700 u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z5167 u78 78) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2506 113),(R Z6796 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3355,Z180,Z180⟩,⟨(R u24 Z1157 24),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z1918 109),Z5522,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,(R Z7001 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u24 Z359 24),Z3656,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1319,(R (R Z4998 u12 12) u76 76),Z1319,Z1319⟩,⟨Z2057,(R Z5774 u112 112),Z2057,Z2057⟩,⟨Z2818,(R (R Z7256 u64 64) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z696,Z3883,Z696,Z696⟩,⟨Z1522,(R Z5066 u78 78),Z1522,Z1522⟩,⟨(R u107 Z2239 107),Z6406,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2970,Z7584,Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z35,Z3201,(R Z7792 u94 94),Z35⟩,⟨Z1019,(R (R Z4745 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1774,(R Z5190 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1193,(R (R Z4929 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1970,(R Z5593 u112 112),Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z7032,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3735,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5014 u12 12) u76 76),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2085,(R Z5828 u112 112),Z2085,Z2085⟩,⟨Z2837,Z7418,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4068 u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1538,(R Z5107 u78 78),Z1538,Z1538⟩,⟨(R u45 Z2307 45),(R Z6498 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2991,(R (R Z7604 u64 64) u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3242,(R Z7845 u64 64),(R u65 Z67 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z4765 u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1827 107),(R (R Z5263 u93 93) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z6897,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3506,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R Z4966 u12 12) u76 76),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z1990,(R Z5700 u112 112),Z1990,Z1990⟩,⟨(R u22 Z2749 22),(R (R Z7128 u92 92) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z477,Z3794,Z477,Z477⟩,⟨Z1385,(R (R (R Z5031 u12 12) u76 76) u112 112),Z1385,Z1385⟩,⟨Z2176,Z6036,Z2176,Z2176⟩,⟨Z2868,(R Z7456 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (R Z4116 u12 12) u76 76),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1586,(R Z5129 u78 78),Z1586,Z1586⟩,⟨(R u109 Z2327 109),(R Z6587 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),Z7630,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3303,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1110 22) 24),(R Z4863 u112 112),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1869,(R Z5306 u112 112),Z1869,Z1869⟩,⟨Z2645,Z6955,Z2645,Z2645⟩⟩,⟨⟨Z336,Z3581,Z336,Z336⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z4982 u12 12) u76 76),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2034,(R (R Z5745 u93 93) u112 112),Z2034,Z2034⟩,⟨(R Z2785 u86 86),Z7200,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z554 107),Z3858,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1426,(R (R (R Z5047 u12 12) u76 76) u112 112),Z1426,Z1426⟩,⟨(R u43 Z2216 43),(R Z6198 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2921 113),Z7498,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z971,Z4244,Z971,Z971⟩,⟨Z1618,(R Z5149 u78 78),Z1618,Z1618⟩,⟨(R (R Z2381 u78 78) u112 112),Z6718,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3090,(R (R Z7733 u92 92) u94 94),Z3090,Z3090⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,(R Z7778 u94 94),(R u1 Z18 1)⟩,⟨Z999,Z4724,Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6802,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z1164,(R (R (R (R Z4916 u12 12) u76 76) u78 78) u112 112),Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R (R Z5537 u93 93) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R Z7005 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u16 Z364 16),Z3680,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1323,(R (R (R Z5002 u12 12) u76 76) u93 93),Z1323,Z1323⟩,⟨Z2062,(R Z5782 u112 112),Z2062,Z2062⟩,⟨Z2822,Z7270,Z2822,Z2822⟩⟩,⟨⟨Z761,(R Z3980 u78 78),Z761,Z761⟩,⟨Z1526,(R Z5071 u78 78),Z1526,Z1526⟩,⟨(R u43 Z2243 43),Z6418,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2976,(R Z7589 u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3208 u94 94),(R Z7807 u64 64),(R u1 Z39 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4749 u12 12) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1779,(R Z5224 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z6851 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3471,Z256,Z256⟩,⟨(R Z1197 u88 88),(R (R Z4933 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R Z5612 u112 112),Z1976,Z1976⟩,⟨(R u113 Z2712 113),Z7040,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3759,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5018 u12 12) u76 76),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2094,(R Z5846 u112 112),Z2094,Z2094⟩,⟨Z2841,(R Z7434 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4081 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1574,(R Z5111 u78 78),Z1574,Z1574⟩,⟨(R u109 Z2313 109),(R Z6550 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2995,Z7612,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3258,(R Z7851 u64 64),(R u65 Z71 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z4779 u112 112),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z1837,Z5268,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6913,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3545,Z309,Z309⟩,⟨(R u24 Z1221 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z1994,(R Z5715 u93 93),Z1994,Z1994⟩,⟨Z2755,(R Z7139 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,⟨(R Z1407 u92 92),(R (R Z5035 u12 12) u76 76),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨Z2874,(R (R Z7460 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R Z4148 u78 78) u93 93),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1590,(R (R Z5133 u78 78) u112 112),Z1590,Z1590⟩,⟨(R u45 Z2331 45),(R Z6594 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3045 107),(R Z7695 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z139,(R Z3313 u112 112),Z139,Z139⟩,⟨(R u22 Z1114 22),Z4876,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1877,(R Z5363 u93 93),Z1877,Z1877⟩,⟨Z2650,Z6964,Z2650,Z2650⟩⟩,⟨⟨Z346,Z3589,Z346,Z346⟩,⟨Z1307,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1307,Z1307⟩,⟨Z2043,Z5753,Z2043,Z2043⟩,⟨Z2796,(R Z7218 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R Z559 u76 76),Z3863,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1439 u12 12),(R (R Z5051 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u107 Z2226 107),Z6300,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R (R Z7530 u64 64) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z981,(R Z4532 u93 93),Z981,Z981⟩,⟨(R Z1622 u93 93),(R Z5153 u78 78),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6727,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3100 u92 92),(R (R Z7737 u92 92) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3182 u64 64),(R Z7783 u94 94),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z4737 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1754,(R Z5177 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3386,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1185,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1185,Z1185⟩,⟨Z1955,Z5545,Z1955,Z1955⟩,⟨Z2674,Z7018,Z2674,Z2674⟩⟩,⟨⟨(R u24 Z369 24),Z3707,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R (R (R Z5006 u12 12) u76 76) u93 93),Z1327,Z1327⟩,⟨Z2067,(R Z5791 u112 112),Z2067,Z2067⟩,⟨Z2829,(R Z7401 u92 92),Z2829,Z2829⟩⟩,⟨⟨(R Z774 u80 80),(R Z4032 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u22 Z1530 22),(R Z5080 u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u43 Z2250 43),Z6428,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2983,(R Z7595 u92 92),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3232 u64 64),(R Z7832 u64 64),(R u1 Z43 1)⟩,⟨Z1042,(R Z4754 u78 78),Z1042,Z1042⟩,⟨Z1784,Z5234,Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z6865,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3493,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (R Z4938 u12 12) u76 76),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1982,(R Z5653 u93 93),Z1982,Z1982⟩,⟨(R u113 Z2719 113),Z7091,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,(R (R Z5023 u12 12) u76 76),Z1365,Z1365⟩,⟨(R Z2101 u112 112),(R Z5865 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u24 Z2847 24),(R (R Z7444 u92 92) u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4092 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,(R Z5117 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z6574 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,Z7618,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3263,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1102 22),Z4789,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1852,Z5273,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6938,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3555,Z328,Z328⟩,⟨Z1266,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1266,Z1266⟩,⟨Z2006,(R Z5721 u93 93),Z2006,Z2006⟩,⟨Z2771,(R Z7143 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3826,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1411 u92 92),(R (R Z5039 u12 12) u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2203,Z6086,Z2203,Z2203⟩,⟨Z2883,Z7474,Z2883,Z2883⟩⟩,⟨⟨Z957,(R (R Z4172 u78 78) u112 112),Z957,Z957⟩,⟨Z1604,(R (R Z5138 u78 78) u93 93),Z1604,Z1604⟩,⟨(R u45 Z2335 45),(R (R Z6599 u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3072,(R Z7702 u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨(R u24 Z1149 24),(R Z4897 u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1884,Z5378,Z1884,Z1884⟩,⟨Z2654,Z6968,Z2654,Z2654⟩⟩,⟨⟨Z350,Z3596,Z350,Z350⟩,⟨Z1311,(R (R Z4990 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2048,Z5761,Z2048,Z2048⟩,⟨Z2807,(R Z7239 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u45 Z634 45),Z3874,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,(R (R Z5055 u12 12) u76 76),Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z6330,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2947,(R Z7535 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R Z986 u81 81),Z4576,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5157 u78 78),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u16 Z2450 16),Z6779,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3104 u92 92),(R Z7744 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3189,(R Z7787 u94 94),(R u65 Z28 65)⟩,⟨(R u24 Z1007 24),(R (R Z4741 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1769,(R (R Z5184 u78 78) u112 112),Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z6817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3418,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,(R (R Z4925 u12 12) u76 76),Z1189,Z1189⟩,⟨Z1964,(R Z5561 u112 112),Z1964,Z1964⟩,⟨Z2678,(R Z7026 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1341,(R (R (R Z5010 u12 12) u76 76) u93 93),Z1341,Z1341⟩,⟨Z2078,(R Z5802 u112 112),Z2078,Z2078⟩,⟨Z2833,(R Z7413 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u22 Z1534 22),(R Z5103 u78 78),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6440,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z2987,(R Z7600 u94 94),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,(R Z7839 u64 64),(R u65 Z63 65)⟩,⟨Z1068,(R Z4760 u78 78),Z1068,Z1068⟩,⟨(R u43 Z1802 43),Z5248,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),(R Z6880 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3500,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u24 Z1210 24),(R (R Z4946 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1986,Z5665,Z1986,Z1986⟩,⟨Z2731,Z7103,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5027 u12 12) u76 76),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5990 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2856 24),(R (R Z7452 u64 64) u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R Z4103 u12 12) u76 76) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1582,(R Z5125 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z6582 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3028 107),Z7625,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3295,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u22 Z1106 22) 24),Z4816,(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1859,(R Z5293 u112 112),Z1859,Z1859⟩,⟨Z2626,Z6942,Z2626,Z2626⟩⟩,⟨⟨Z332,Z3569,Z332,Z332⟩,⟨Z1283,(R (R Z4978 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2018,(R Z5734 u93 93),Z2018,Z2018⟩,⟨Z2781,Z7167,Z2781,Z2781⟩⟩,⟨⟨(R u43 Z531 43),Z3842,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1417,(R (R Z5043 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u43 Z2210 43),Z6118,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2891 u88 88),Z7484,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z967,(R Z4188 u78 78),Z967,Z967⟩,⟨Z1608,(R (R Z5145 u78 78) u93 93),Z1608,Z1608⟩,⟨(R u45 Z2339 45),Z6662,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3079,(R Z7711 u64 64),Z3079,Z3079⟩⟩⟩,⟨⟨⟨Z173,Z3328,Z173,Z173⟩,⟨(R u24 Z1153 24),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1888,(R Z5408 u112 112),Z1888,Z1888⟩,⟨Z2662,(R (R Z6992 u92 92) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z354,Z3635,Z354,Z354⟩,⟨Z1315,(R (R Z4994 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,⟨Z2812,(R Z7247 u64 64),Z2812,Z2812⟩⟩,⟨⟨(R u16 Z682 16),Z3879,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1490,(R (R Z5062 u78 78) u93 93),Z1490,Z1490⟩,⟨(R u107 Z2235 107),(R Z6366 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,Z7553,Z2958,Z2958⟩⟩,⟨⟨Z991,Z4640,Z991,Z991⟩,⟨(R u24 (R u16 Z1642 16) 24),(R Z5161 u78 78),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3121 45),(R Z7769 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3143 109),(R (R Z7775 u64 64) u94 94),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),(R Z4704 u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R Z5169 u78 78),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2507 113),(R Z6797 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z186,Z3357,Z186,Z186⟩,⟨(R u24 Z1158 24),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1924 109),(R Z5527 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,(R Z7002 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z360,Z3671,Z360,Z360⟩,⟨Z1320,(R (R Z4999 u12 12) u76 76),Z1320,Z1320⟩,⟨Z2059,(R Z5779 u112 112),Z2059,Z2059⟩,⟨Z2819,(R Z7261 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z724,Z3884,Z724,Z724⟩,⟨Z1523,(R (R Z5068 u78 78) u112 112),Z1523,Z1523⟩,⟨(R u107 Z2240 107),(R Z6410 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,Z7585,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3205,(R (R Z7793 u64 64) u94 94),(R u1 Z36 1)⟩,⟨Z1025,(R (R (R Z4746 u12 12) u76 76) u112 112),Z1025,Z1025⟩,⟨Z1775,(R Z5191 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2529 49),(R Z6848 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3456,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R (R Z4930 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1972,(R Z5598 u93 93),Z1972,Z1972⟩,⟨(R u49 Z2688 49),(R Z7033 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3739,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5015 u12 12) u76 76),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2087,(R Z5831 u112 112),Z2087,Z2087⟩,⟨Z2838,Z7419,Z2838,Z2838⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4072 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u22 Z1539 22),(R Z5108 u78 78),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2309 45),Z6518,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2992,Z7608,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3244,(R Z7847 u64 64),(R u65 Z68 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4766 u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u107 Z1828 107),(R Z5265 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),(R Z6900 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3519,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R Z4967 u12 12) u76 76),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z1991,(R Z5701 u112 112),Z1991,Z1991⟩,⟨(R u22 Z2750 22),(R Z7134 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z478,Z3795,Z478,Z478⟩,⟨Z1397,(R (R Z5032 u12 12) u76 76),Z1397,Z1397⟩,⟨Z2177,Z6042,Z2177,Z2177⟩,⟨Z2869,(R Z7457 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R Z4120 u12 12) u76 76),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1587,(R Z5130 u78 78),Z1587,Z1587⟩,⟨(R u109 Z2328 109),(R Z6588 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3041 107),(R (R Z7688 u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3305,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1111 22) 24),Z4864,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1873,Z5330,Z1873,Z1873⟩,⟨Z2646,(R Z6961 u92 92),Z2646,Z2646⟩⟩,⟨⟨Z340,Z3582,Z340,Z340⟩,⟨(R Z1304 u81 81),(R (R Z4983 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2035,(R (R Z5746 u93 93) u112 112),Z2035,Z2035⟩,⟨(R Z2786 u86 86),(R Z7201 u64 64),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u107 Z556 107),Z3859,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1428,(R (R (R Z5048 u12 12) u76 76) u112 112),Z1428,Z1428⟩,⟨(R u43 Z2222 43),(R Z6200 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R (R Z7522 u92 92) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z972,Z4248,Z972,Z972⟩,⟨(R Z1619 u93 93),(R Z5150 u78 78),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3092,(R (R Z7734 u92 92) u94 94),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3176,(R Z7779 u94 94),(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5173 u78 78) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6808 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3375,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1166,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1166,Z1166⟩,⟨Z1939,(R Z5539 u93 93),Z1939,Z1939⟩,⟨Z2671,(R Z7006 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u24 Z365 24),Z3684,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1324,(R (R (R Z5003 u12 12) u76 76) u93 93),Z1324,Z1324⟩,⟨Z2063,Z5784,Z2063,Z2063⟩,⟨Z2823,(R Z7271 u64 64),Z2823,Z2823⟩⟩,⟨⟨Z764,Z3984,Z764,Z764⟩,⟨(R u22 Z1527 22),(R Z5072 u78 78),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u43 Z2245 43),Z6420,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7590 u92 92),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3209 u94 94),Z7815,(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),(R (R Z4750 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1780,Z5225,Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z6852 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3472,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1198 u88 88),(R (R Z4934 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1979,Z5615,Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z7044 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3760,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1360,(R (R Z5019 u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2096 u112 112),Z5860,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2843,(R Z7435 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R (R Z4083 u12 12) u76 76),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨Z1575,(R Z5114 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R Z6554 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,Z7613,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z87,Z3260,Z87,Z87⟩,⟨(R u24 (R u22 Z1099 22) 24),Z4781,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1847,Z5269,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6916 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z3546,Z310,Z310⟩,⟨(R u24 Z1226 24),(R (R Z4971 u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z1995,(R Z5716 u93 93),Z1995,Z1995⟩,⟨Z2762,(R Z7140 u94 94),Z2762,Z2762⟩⟩,⟨⟨Z505,Z3818,Z505,Z505⟩,⟨(R Z1408 u92 92),(R (R Z5036 u12 12) u76 76),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2200,(R Z6066 u94 94),Z2200,Z2200⟩,⟨Z2877,Z7468,Z2877,Z2877⟩⟩,⟨⟨Z936,(R Z4152 u78 78),Z936,Z936⟩,⟨Z1591,(R Z5135 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2332 45),(R Z6596 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,(R (R Z7696 u64 64) u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z141,(R Z3314 u112 112),Z141,Z141⟩,⟨(R u22 Z1115 22),(R Z4894 u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1879,(R (R Z5368 u93 93) u112 112),Z1879,Z1879⟩,⟨Z2651,Z6965,Z2651,Z2651⟩⟩,⟨⟨Z347,Z3591,Z347,Z347⟩,⟨Z1308,(R (R Z4987 u12 12) u76 76),Z1308,Z1308⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨Z2797,Z7223,Z2797,Z2797⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨Z1467,(R (R Z5052 u12 12) u76 76),Z1467,Z1467⟩,⟨(R u107 Z2227 107),(R Z6310 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R Z7532 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4536 u93 93) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1624 u93 93),(R Z5154 u78 78),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6739 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3101 u92 92),(R (R Z7738 u92 92) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,(R Z7784 u94 94),(R u65 Z24 65)⟩,⟨Z1004,(R (R Z4738 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1755,(R (R Z5178 u78 78) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3388,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R (R Z4921 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1956,(R Z5546 u112 112),Z1956,Z1956⟩,⟨Z2675,(R Z7021 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3708,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1330,(R (R (R (R Z5007 u12 12) u76 76) u93 93) u112 112),Z1330,Z1330⟩,⟨Z2069,Z5792,Z2069,Z2069⟩,⟨Z2830,(R Z7402 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z775 u80 80),Z4040,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1531,(R Z5081 u78 78),Z1531,Z1531⟩,⟨(R u107 Z2270 107),Z6430,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2984,(R Z7597 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3234 u64 64),Z7833,(R u1 Z44 1)⟩,⟨(R u22 Z1044 22),(R Z4756 u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u43 Z1789 43),Z5235,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z6868 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3495,Z269,Z269⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (R (R Z4941 u12 12) u76 76) u93 93),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1983,(R (R Z5658 u93 93) u112 112),Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z7092,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R (R Z5024 u12 12) u76 76) u112 112),Z1366,Z1366⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5867 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2850 24),(R Z7448 u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4096 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1579,(R (R Z5122 u78 78) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R Z6576 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3005 43),Z7619,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3291,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1103 22),Z4790,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1853,Z5274,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6939,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z3561,Z329,Z329⟩,⟨Z1267,(R (R Z4975 u12 12) u76 76),Z1267,Z1267⟩,⟨Z2012,(R Z5722 u93 93),Z2012,Z2012⟩,⟨Z2772,(R (R Z7144 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R Z510 u78 78),Z3829,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R (R Z5040 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨(R Z2888 u88 88),Z7475,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z958,(R Z4176 u78 78),Z958,Z958⟩,⟨Z1605,(R (R Z5140 u78 78) u93 93),Z1605,Z1605⟩,⟨(R u45 Z2336 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3073 u64 64),(R Z7703 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3322,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1150 24),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1885,Z5381,Z1885,Z1885⟩,⟨Z2659,Z6969,Z2659,Z2659⟩⟩,⟨⟨Z351,Z3613,Z351,Z351⟩,⟨Z1312,(R (R (R Z4991 u12 12) u76 76) u93 93),Z1312,Z1312⟩,⟨Z2049,(R Z5763 u112 112),Z2049,Z2049⟩,⟨Z2809,Z7240,Z2809,Z2809⟩⟩,⟨⟨(R u109 Z657 109),Z3875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1487,(R (R Z5056 u12 12) u76 76),Z1487,Z1487⟩,⟨(R u107 Z2232 107),Z6334,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2950,(R Z7536 u94 94),Z2950,Z2950⟩⟩,⟨⟨(R Z988 u81 81),Z4580,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u24 Z1636 24),(R Z5158 u78 78),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2456 u64 64),(R Z6783 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3105,(R Z7750 u92 92),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3195,(R Z7788 u94 94),(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),(R (R Z4742 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1770,(R (R Z5185 u78 78) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3420,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,(R (R (R Z4926 u12 12) u76 76) u93 93),Z1190,Z1190⟩,⟨Z1965,(R Z5567 u112 112),Z1965,Z1965⟩,⟨Z2679,Z7027,Z2679,Z2679⟩⟩,⟨⟨Z383,Z3719,Z383,Z383⟩,⟨Z1342,(R (R (R Z5011 u12 12) u76 76) u93 93),Z1342,Z1342⟩,⟨Z2079,(R Z5807 u112 112),Z2079,Z2079⟩,⟨Z2834,(R Z7414 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1535,(R (R Z5104 u78 78) u93 93),Z1535,Z1535⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2988,(R Z7601 u94 94),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3238,(R Z7841 u64 64),(R u65 Z64 65)⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z4761 u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1815 107),(R Z5253 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z6883 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3501,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R (R Z4947 u12 12) u76 76) u112 112),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1987,(R Z5667 u112 112),Z1987,Z1987⟩,⟨Z2734,Z7105,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),Z3774,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5028 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5994 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2859 24),(R Z7453 u94 94),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z907,(R (R (R Z4104 u12 12) u76 76) u112 112),Z907,Z907⟩,⟨Z1583,(R Z5126 u78 78),Z1583,Z1583⟩,⟨(R u109 Z2324 109),(R Z6584 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3031 107),(R Z7626 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3297,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R Z4844 u112 112),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1862,(R Z5303 u112 112),Z1862,Z1862⟩,⟨Z2628,(R Z6945 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z333,Z3572,Z333,Z333⟩,⟨Z1284,(R (R Z4979 u12 12) u76 76),Z1284,Z1284⟩,⟨Z2020,(R Z5735 u93 93),Z2020,Z2020⟩,⟨(R Z2782 u86 86),Z7191,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u43 Z532 43),Z3847,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1418,(R (R Z5044 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u43 Z2212 43),(R Z6134 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u88 88),(R Z7485 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z968,Z4216,Z968,Z968⟩,⟨Z1615,(R (R Z5146 u78 78) u93 93),Z1615,Z1615⟩,⟨(R u109 Z2360 109),Z6690,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,(R Z7726 u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z174,Z3351,Z174,Z174⟩,⟨(R u24 Z1154 24),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1889,(R Z5411 u112 112),Z1889,Z1889⟩,⟨Z2663,(R Z6993 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z355 16),Z3639,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,(R (R Z4995 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2053,(R Z5769 u112 112),Z2053,Z2053⟩,⟨Z2815,(R (R Z7248 u92 92) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z683 16),Z3880,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1491,(R Z5063 u78 78),Z1491,Z1491⟩,⟨(R u107 Z2236 107),(R Z6368 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2959,Z7557,Z2959,Z2959⟩⟩,⟨⟨Z992,Z4684,Z992,Z992⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R Z5162 u78 78),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2496 49),Z6789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3125 45),(R Z7770 u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3145 109),(R Z7776 u94 94),(R u1 Z5 1)⟩,⟨Z997,(R Z4708 u112 112),Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5170 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6798,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3359,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1160,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1160,Z1160⟩,⟨(R u109 Z1925 109),Z5531,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,(R Z7003 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3672,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1321,(R (R Z5000 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2060,(R Z5780 u112 112),Z2060,Z2060⟩,⟨Z2820,(R Z7263 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z732 16),Z3885,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1524 22),(R Z5069 u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2241 107),(R Z6414 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,Z7586,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3206 u94 94),(R (R Z7795 u64 64) u94 94),(R u1 Z37 1)⟩,⟨Z1031,(R (R Z4747 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1777,Z5198,Z1777,Z1777⟩,⟨(R u49 Z2530 49),(R Z6849 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3460,Z244,Z244⟩,⟨(R Z1195 u88 88),(R (R Z4931 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,(R (R Z5603 u93 93) u112 112),Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R Z7035 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3756,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5016 u12 12) u76 76) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2088,(R Z5838 u112 112),Z2088,Z2088⟩,⟨Z2839,Z7421,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4076 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1572,(R Z5109 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R (R Z6534 u92 92) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2993,Z7610,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3246,(R Z7848 u64 64),(R u65 Z69 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z4767 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u107 Z1830 107),(R Z5266 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2600,Z6904,Z2600,Z2600⟩⟩,⟨⟨Z300,Z3527,Z300,Z300⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (R (R Z4968 u12 12) u76 76) u93 93),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z1992,(R (R Z5712 u93 93) u112 112),Z1992,Z1992⟩,⟨(R u22 Z2752 22),(R Z7137 u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R Z480 u12 12),Z3799,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1403,(R (R Z5033 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2178,Z6044,Z2178,Z2178⟩,⟨Z2871,(R Z7458 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4124 u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1588,(R Z5131 u78 78),Z1588,Z1588⟩,⟨Z2329,(R Z6590 u94 94),Z2329,Z2329⟩,⟨(R u107 Z3042 107),(R Z7689 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3308,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1112 22),Z4868,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1875,(R Z5335 u112 112),Z1875,Z1875⟩,⟨Z2647,(R Z6962 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z341,Z3585,Z341,Z341⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z4984 u12 12) u76 76),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2038,(R Z5750 u93 93),Z2038,Z2038⟩,⟨Z2787,Z7216,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),Z3860,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1434 u12 12),(R (R (R Z5049 u12 12) u76 76) u112 112),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u43 Z2224 43),Z6226,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7526 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z979,Z4276,Z979,Z979⟩,⟨(R Z1620 u93 93),(R Z5151 u78 78),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6722 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3095,(R (R Z7735 u92 92) u94 94),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3179 u64 64),(R (R Z7781 u64 64) u94 94),(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),(R (R Z4734 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1731,(R Z5174 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6809 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3382,Z194,Z194⟩,⟨Z1167,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1167,Z1167⟩,⟨Z1943,(R Z5541 u93 93),Z1943,Z1943⟩,⟨Z2672,(R Z7007 u94 94),Z2672,Z2672⟩⟩,⟨⟨Z366,Z3691,Z366,Z366⟩,⟨Z1325,(R (R (R Z5004 u12 12) u76 76) u93 93),Z1325,Z1325⟩,⟨Z2064,Z5785,Z2064,Z2064⟩,⟨Z2827,(R Z7277 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R Z772 u80 80),Z4012,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u22 Z1528 22),(R Z5074 u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2247 43),Z6422,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R Z7593 u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3210 u94 94),Z7827,(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4751 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1781,Z5228,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z6853 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3488,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1199 u88 88),(R (R Z4935 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1980,(R Z5643 u112 112),Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R Z7073 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,⟨Z1361,(R (R Z5020 u12 12) u76 76),Z1361,Z1361⟩,⟨(R Z2097 u112 112),Z5862,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u24 Z2844 24),Z7442,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z4084 u12 12) u76 76),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1576,(R Z5115 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z6569 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,Z7614,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3261,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1100 22),Z4785,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1849,Z5270,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z321,Z3547,Z321,Z321⟩,⟨Z1254,(R (R Z4972 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1996,(R Z5718 u93 93),Z1996,Z1996⟩,⟨Z2763,(R Z7141 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3823,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1409 u92 92),(R (R (R Z5037 u12 12) u76 76) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2201,(R Z6068 u94 94),Z2201,Z2201⟩,⟨Z2878,Z7469,Z2878,Z2878⟩⟩,⟨⟨Z941,(R Z4160 u78 78),Z941,Z941⟩,⟨Z1592,(R Z5136 u78 78),Z1592,Z1592⟩,⟨(R u45 Z2333 45),(R (R Z6597 u64 64) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3052,(R Z7697 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3315 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u22 Z1120 22),(R Z4895 u112 112),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1880,Z5375,Z1880,Z1880⟩,⟨Z2652,Z6966,Z2652,Z2652⟩⟩,⟨⟨Z348,Z3593,Z348,Z348⟩,⟨Z1309,(R (R Z4988 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2046,(R Z5756 u112 112),Z2046,Z2046⟩,⟨Z2804,Z7225,Z2804,Z2804⟩⟩,⟨⟨(R u45 Z622 45),Z3868,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1468,(R (R Z5053 u12 12) u76 76),Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R Z6314 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R Z7533 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z984 u81 81),(R Z4544 u93 93),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1625,(R Z5155 u78 78),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6744,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3102 u92 92),(R (R Z7739 u92 92) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3185,(R Z7785 u94 94),(R u65 Z25 65)⟩,⟨Z1005,(R (R Z4739 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1756,(R Z5182 u78 78),Z1756,Z1756⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6813,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3413,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,(R (R Z4923 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1959,Z5547,Z1959,Z1959⟩,⟨Z2676,Z7022,Z2676,Z2676⟩⟩,⟨⟨(R u24 Z372 24),Z3710,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1332,(R (R (R Z5008 u12 12) u76 76) u93 93),Z1332,Z1332⟩,⟨Z2072,(R Z5797 u112 112),Z2072,Z2072⟩,⟨Z2831,Z7406,Z2831,Z2831⟩⟩,⟨⟨Z776,Z4044,Z776,Z776⟩,⟨Z1532,(R (R Z5083 u78 78) u112 112),Z1532,Z1532⟩,⟨(R u107 Z2271 107),Z6434,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2985,(R Z7598 u94 94),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3235 u64 64),Z7834,(R u1 Z45 1)⟩,⟨(R u22 Z1050 22),(R (R Z4757 u78 78) u93 93),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R u43 Z1792 43),Z5243,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z6870,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z277,Z3496,Z277,Z277⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R Z4942 u12 12) u76 76),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1984,(R Z5661 u93 93),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R Z7098 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,(R (R Z5025 u12 12) u76 76),Z1367,Z1367⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5868 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z7449 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4100 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,(R Z5123 u78 78),Z1580,Z1580⟩,⟨(R u109 Z2321 109),(R Z6578 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3009 43),(R Z7622 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3292,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1104 22),Z4791,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1856,Z5276,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6940,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3563,Z330,Z330⟩,⟨Z1275,(R (R Z4976 u12 12) u76 76),Z1275,Z1275⟩,⟨Z2015,(R Z5729 u93 93),Z2015,Z2015⟩,⟨Z2774,Z7154,Z2774,Z2774⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3830,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1414,(R (R Z5041 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2205,(R Z6097 u64 64),Z2205,Z2205⟩,⟨(R Z2889 u88 88),Z7479,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z959,(R Z4180 u78 78),Z959,Z959⟩,⟨Z1606,(R (R Z5142 u78 78) u93 93),Z1606,Z1606⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),(R (R Z7704 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3325,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1151 24),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1886,Z5386,Z1886,Z1886⟩,⟨Z2660,(R Z6970 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z352,Z3620,Z352,Z352⟩,⟨Z1313,(R (R Z4992 u12 12) u76 76),Z1313,Z1313⟩,⟨Z2050,Z5764,Z2050,Z2050⟩,⟨Z2810,Z7244,Z2810,Z2810⟩⟩,⟨⟨(R u109 Z659 109),Z3876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1488,(R Z5057 u78 78),Z1488,Z1488⟩,⟨(R u107 Z2233 107),Z6336,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2952,(R (R Z7538 u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z989,(R Z4604 u112 112),Z989,Z989⟩,⟨(R u16 Z1637 16),(R Z5159 u78 78),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2490 49),(R Z6784 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3108 45),(R Z7759 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3196,(R (R Z7790 u64 64) u94 94),(R u65 Z32 65)⟩,⟨Z1009,(R (R Z4743 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1771,(R (R Z5186 u78 78) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R Z6843 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3427,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,(R (R Z4927 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1967,(R Z5579 u112 112),Z1967,Z1967⟩,⟨Z2680,(R Z7030 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z386,Z3722,Z386,Z386⟩,⟨Z1343,(R (R Z5012 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2081,(R Z5818 u112 112),Z2081,Z2081⟩,⟨Z2835,Z7415,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4056 u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u22 Z1536 22),(R Z5105 u78 78),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2300 45),(R Z6446 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R Z7602 u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3239,Z7843,(R u65 Z65 65)⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z4763 u78 78) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u107 Z1818 107),Z5257,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z6888,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3503,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R Z4949 u12 12) u76 76),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z1988,Z5671,Z1988,Z1988⟩,⟨(R u22 Z2743 22),(R Z7119 u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,⟨Z1382,(R (R Z5029 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2155,Z6010,Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z7454 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z923,(R (R Z4108 u12 12) u76 76),Z923,Z923⟩,⟨Z1584,(R (R Z5127 u78 78) u93 93),Z1584,Z1584⟩,⟨(R u109 Z2325 109),(R Z6585 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),Z7628,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3299,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R Z4854 u93 93) u112 112),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1866,(R Z5304 u112 112),Z1866,Z1866⟩,⟨Z2633,(R Z6950 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z334,Z3574,Z334,Z334⟩,⟨Z1290,(R (R (R Z4980 u12 12) u76 76) u93 93),Z1290,Z1290⟩,⟨Z2021,(R (R Z5743 u93 93) u112 112),Z2021,Z2021⟩,⟨(R Z2783 u86 86),(R Z7192 u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z533 u12 12),Z3849,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1420,(R (R Z5045 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u43 Z2213 43),(R Z6136 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7492 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z969,Z4224,Z969,Z969⟩,⟨Z1616,(R (R Z5147 u78 78) u93 93),Z1616,Z1616⟩,⟨(R u109 Z2361 109),Z6713,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3083,Z7728,Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z177,Z3352,Z177,Z177⟩,⟨(R u24 Z1155 24),(R (R (R (R Z4910 u12 12) u76 76) u78 78) u93 93),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1890,(R Z5516 u112 112),Z1890,Z1890⟩,⟨Z2664,(R Z6997 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z356 24),Z3641,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1317,(R (R Z4996 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨Z2816,(R Z7253 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z685 16),Z3881,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1520,(R Z5064 u78 78),Z1520,Z1520⟩,⟨(R u107 Z2237 107),Z6385,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2962,(R Z7578 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z993,Z4688,Z993,Z993⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5165 u78 78),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2499 49),(R Z6792 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3134 109),(R Z7771 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3153 u93 93),(R Z7777 u94 94),(R u1 Z9 1)⟩,⟨Z998,Z4712,Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3372,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1161,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1161,Z1161⟩,⟨(R u109 Z1930 109),(R Z5532 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R Z7004 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u24 Z363 24),Z3677,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1322,(R (R Z5001 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2061,(R Z5781 u112 112),Z2061,Z2061⟩,⟨Z2821,(R (R Z7264 u64 64) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z750,(R (R Z3976 u12 12) u76 76),Z750,Z750⟩,⟨Z1525,(R Z5070 u78 78),Z1525,Z1525⟩,⟨Z2242,(R Z6416 u94 94),Z2242,Z2242⟩,⟨Z2975,(R (R Z7588 u92 92) u94 94),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3207 u94 94),(R (R Z7796 u64 64) u94 94),(R u1 Z38 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4748 u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1778,Z5223,Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R Z6850 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3465,Z247,Z247⟩,⟨(R Z1196 u88 88),(R (R (R Z4932 u12 12) u76 76) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z5606 u93 93),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z7036 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3758,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1358 u94 94),(R (R Z5017 u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2091,(R Z5843 u112 112),Z2091,Z2091⟩,⟨Z2840,(R Z7422 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4080 u12 12) u76 76) u93 93),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1573,(R (R Z5110 u78 78) u112 112),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R (R Z6536 u92 92) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2994,(R Z7611 u64 64),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3252,(R Z7850 u64 64),(R u65 Z70 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),Z4774,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1833,(R Z5267 u93 93),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6908 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3540,Z308,Z308⟩,⟨(R u24 Z1219 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1993,(R Z5713 u93 93),Z1993,Z1993⟩,⟨(R u22 Z2754 22),(R Z7138 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z485 u12 12),Z3800,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1404,(R (R Z5034 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2196,Z6050,Z2196,Z2196⟩,⟨Z2872,(R Z7459 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z933 u81 81),(R Z4144 u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1589,(R Z5132 u78 78),Z1589,Z1589⟩,⟨(R u45 Z2330 45),(R Z6592 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3044 107),(R Z7693 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3311 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1113 22),(R Z4871 u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1876,(R Z5358 u112 112),Z1876,Z1876⟩,⟨Z2648,Z6963,Z2648,Z2648⟩⟩,⟨⟨Z343,Z3586,Z343,Z343⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z4985 u12 12) u76 76),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2041,(R Z5751 u93 93),Z2041,Z2041⟩,⟨Z2795,(R Z7217 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z558 107),Z3861,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1435,(R (R (R Z5050 u12 12) u76 76) u112 112),Z1435,Z1435⟩,⟨(R u43 Z2225 43),Z6298,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2930 113),(R Z7527 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z980,(R Z4520 u93 93),Z980,Z980⟩,⟨(R Z1621 u93 93),(R (R Z5152 u78 78) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6725,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3099,(R (R Z7736 u92 92) u94 94),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3181 u64 64),(R Z7782 u94 94),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),(R (R Z4735 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1742,(R Z5175 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3385,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1174,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1174,Z1174⟩,⟨Z1953,Z5544,Z1953,Z1953⟩,⟨Z2673,(R (R Z7008 u64 64) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3694,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1326,(R (R (R Z5005 u12 12) u76 76) u93 93),Z1326,Z1326⟩,⟨Z2066,Z5789,Z2066,Z2066⟩,⟨Z2828,Z7288,Z2828,Z2828⟩⟩,⟨⟨(R Z773 u80 80),Z4020,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1529,(R Z5078 u78 78),Z1529,Z1529⟩,⟨(R u43 Z2248 43),Z6426,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2982,(R Z7594 u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3211,(R Z7829 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4752 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1782,(R Z5230 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z265,Z3489,Z265,Z265⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (R Z4936 u12 12) u76 76),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1981,(R Z5645 u112 112),Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z7086 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R (R Z5022 u12 12) u76 76),Z1362,Z1362⟩,⟨(R Z2099 u112 112),(R Z5864 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2846,(R Z7443 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4088 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1577,(R (R Z5116 u78 78) u93 93),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z6571 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,(R Z7617 u64 64),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3262,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1101 22),Z4787,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1850,(R Z5272 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z6937 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z323,Z3553,Z323,Z323⟩,⟨Z1255,(R (R Z4973 u12 12) u76 76),Z1255,Z1255⟩,⟨Z2000,(R (R Z5720 u93 93) u112 112),Z2000,Z2000⟩,⟨Z2768,(R Z7142 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3825,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5038 u12 12) u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,Z6074,Z2202,Z2202⟩,⟨Z2880,Z7470,Z2880,Z2880⟩⟩,⟨⟨Z954,(R Z4168 u78 78),Z954,Z954⟩,⟨Z1603,(R Z5137 u78 78),Z1603,Z1603⟩,⟨(R u45 Z2334 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,(R Z7701 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3316 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1148,(R Z4896 u112 112),Z1148,Z1148⟩,⟨Z1882,(R Z5377 u112 112),Z1882,Z1882⟩,⟨Z2653,Z6967,Z2653,Z2653⟩⟩,⟨⟨Z349,Z3595,Z349,Z349⟩,⟨Z1310,(R (R Z4989 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2047,Z5757,Z2047,Z2047⟩,⟨Z2805,(R Z7238 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u45 Z628 45),Z3873,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1471,(R (R Z5054 u12 12) u76 76),Z1471,Z1471⟩,⟨(R u107 Z2229 107),(R Z6316 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7534 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z985 u81 81),(R Z4572 u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u24 Z1630 24),(R Z5156 u78 78),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6763 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3103 u92 92),(R (R (R Z7740 u64 64) u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3186,(R (R Z7786 u64 64) u94 94),(R u65 Z27 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z4740 u12 12) u76 76) u93 93),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1768,(R (R Z5183 u78 78) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z6814,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3417,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R (R Z4924 u12 12) u76 76),Z1188,Z1188⟩,⟨Z1962,Z5550,Z1962,Z1962⟩,⟨Z2677,Z7023,Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3713,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1333,(R (R (R Z5009 u12 12) u76 76) u93 93),Z1333,Z1333⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨Z2832,(R Z7410 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4049 u12 12) u76 76) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u22 Z1533 22),(R Z5084 u78 78),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u107 Z2276 107),Z6438,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,(R Z7599 u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3236 u64 64),Z7837,(R u65 Z62 65)⟩,⟨(R u22 Z1051 22),(R Z4758 u78 78),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u43 Z1793 43),(R Z5247 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z6878,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z3498,Z286,Z286⟩,⟨(R u24 Z1206 24),(R (R Z4943 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1985,(R Z5662 u93 93),Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z7100,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3771,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1369,(R (R Z5026 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5978,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2853 24),(R Z7451 u92 92),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z883,(R (R (R Z4101 u12 12) u76 76) u112 112),Z883,Z883⟩,⟨Z1581,(R Z5124 u78 78),Z1581,Z1581⟩,⟨(R u109 Z2322 109),(R Z6580 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3018 43),Z7623,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3294,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1105 22),(R Z4794 u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1857,(R Z5280 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6941,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3566,Z331,Z331⟩,⟨Z1278,(R (R Z4977 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2017,(R (R Z5733 u93 93) u112 112),Z2017,Z2017⟩,⟨Z2777,(R Z7162 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨Z1415,(R (R (R Z5042 u12 12) u76 76) u112 112),Z1415,Z1415⟩,⟨Z2206,(R Z6098 u64 64),Z2206,Z2206⟩,⟨(R Z2890 u88 88),Z7483,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z960,(R Z4184 u78 78),Z960,Z960⟩,⟨Z1607,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1607,Z1607⟩,⟨(R u45 Z2338 45),Z6658,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3077 u64 64),Z7708,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3326,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1152 24),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1887,Z5399,Z1887,Z1887⟩,⟨Z2661,Z6988,Z2661,Z2661⟩⟩,⟨⟨Z353,Z3633,Z353,Z353⟩,⟨Z1314,(R (R Z4993 u12 12) u76 76),Z1314,Z1314⟩,⟨Z2051,Z5766,Z2051,Z2051⟩,⟨Z2811,Z7246,Z2811,Z2811⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3878,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1489,(R Z5059 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z6350,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2957,Z7548,Z2957,Z2957⟩⟩,⟨⟨(R u24 Z990 24),(R Z4632 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R Z5160 u78 78) u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u49 Z2492 49),Z6786,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3115 45),(R Z7764 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3198,(R Z7791 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1018,(R (R Z4744 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1772,(R Z5189 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R Z6844 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3451,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R (R Z4928 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1968,(R Z5580 u112 112),Z1968,Z1968⟩,⟨Z2681,Z7031,Z2681,Z2681⟩⟩,⟨⟨Z392,Z3733,Z392,Z392⟩,⟨Z1353,(R (R Z5013 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2082,Z5819,Z2082,Z2082⟩,⟨Z2836,Z7417,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4060 u12 12) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u22 Z1537 22),(R Z5106 u78 78),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2301 45),(R Z6493 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,(R Z7603 u94 94),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3241,Z7844,(R u65 Z66 65)⟩,⟨(R (R Z1091 u81 81) u86 86),(R Z4764 u78 78),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u107 Z1819 107),(R Z5258 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z6892 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3505,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R Z4951 u12 12) u76 76),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z1989,(R Z5699 u112 112),Z1989,Z1989⟩,⟨Z2748,Z7125,Z2748,Z2748⟩⟩,⟨⟨Z459,Z3793,Z459,Z459⟩,⟨Z1383,(R (R Z5030 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2175,Z6034,Z2175,Z2175⟩,⟨Z2867,(R Z7455 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z924,(R (R Z4112 u12 12) u76 76),Z924,Z924⟩,⟨Z1585,(R Z5128 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z6586 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3035 107),(R Z7629 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3301,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u22 Z1109 22) 24),Z4861,(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1867,(R Z5305 u112 112),Z1867,Z1867⟩,⟨Z2636,Z6952,Z2636,Z2636⟩⟩,⟨⟨Z335,Z3575,Z335,Z335⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z4981 u12 12) u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2032,(R (R Z5744 u93 93) u112 112),Z2032,Z2032⟩,⟨(R Z2784 u86 86),(R Z7193 u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u107 Z551 107),Z3854,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,(R (R Z5046 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z6182,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2908 49),Z7497,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z970,(R Z4236 u112 112),Z970,Z970⟩,⟨Z1617,(R Z5148 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2363 109),Z6717,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3089,(R Z7731 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z179,Z3353,Z179,Z179⟩,⟨(R u24 Z1156 24),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u45 Z1892 45),(R Z5521 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2665,(R (R Z7000 u64 64) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u16 Z358 16),Z3654,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1318,(R (R (R Z4997 u12 12) u76 76) u112 112),Z1318,Z1318⟩,⟨Z2055,Z5773,Z2055,Z2055⟩,⟨Z2817,(R Z7255 u92 92),Z2817,Z2817⟩⟩,⟨⟨Z688,Z3882,Z688,Z688⟩,⟨(R u22 Z1521 22),(R Z5065 u78 78),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2238 107),Z6386,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,(R Z7579 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z994 24),(R Z4696 u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5166 u78 78),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),(R Z7772 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32922 ok32922)
