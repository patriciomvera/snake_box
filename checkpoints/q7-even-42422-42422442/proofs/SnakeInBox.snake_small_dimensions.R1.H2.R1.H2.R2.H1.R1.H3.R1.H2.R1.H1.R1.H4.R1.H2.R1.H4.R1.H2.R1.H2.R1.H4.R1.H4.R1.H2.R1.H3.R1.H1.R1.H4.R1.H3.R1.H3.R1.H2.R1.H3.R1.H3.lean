import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s19373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527172385566955733016) (lf 57349) (lf 57349)) (node (lf 16174686381) (lf 1004403883382341674) (lf 16174686381) (lf 16174686381)) (lf 1843423) (lf 141304224686305)) (node (node (lf 11610988677) (lf 139650191949950) (lf 11610988677) (lf 11610988677)) (node (lf 12953575607) (lf 855780696961564720) (lf 12953575607) (lf 12953575607)) (lf 132506789404873) (lf 3195205)) (node (node (lf 10330573028832560988168) (lf 1080987068085960800) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7047028805) (lf 17114718439) (lf 1134996726496591896)) (node (node (lf 15637717129) (lf 9371954912317672259668) (lf 15637717129) (lf 15637717129)) (lf 1098997070630109380) (lf 17114783987) (lf 954873085252239432))) (node (node (node (lf 7158066364012550996100) (lf 9371900836136794882072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838485) (lf 140752455073840) (lf 12013838485) (lf 12013838485)) (lf 1892581) (lf 3293443)) (node (node (lf 1006739465) (lf 927853684967718988) (lf 1006739465) (lf 1006739465)) (node (lf 140200551833759) (lf 140753327358060) (lf 140200551833759) (lf 140200551833759)) (lf 16040960235) (lf 3318163)) (node (node (lf 999887088878010510) (lf 7600977398250670227520) (lf 999887088878010510) (lf 999887088878010510)) (lf 1679437) (lf 132507192074417) (lf 105564660326464)) (node (node (lf 15772000427) (lf 1004399483322499084) (lf 15772000427) (lf 15772000427)) (lf 1728663) (lf 9445854497302812229816) (lf 1008922877850550356))) (node (node (node (lf 13221798021) (lf 918834390145531934) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 1099008066416705644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 3522847)) (node (node (lf 46730922074131) (lf 918839889314283584) (lf 46730922074131) (lf 46730922074131)) (node (lf 1153027620231119008) (lf 1153029269497610302) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 139104127639725) (lf 3285391)) (node (node (lf 352291) (lf 9298239982621621616704) (lf 352291) (lf 352291)) (lf 131405532717199) (lf 9224480056519836713138) (lf 107215270101056)) (node (node (lf 11879669927) (lf 1044957718626762766) (lf 11879669927) (lf 11879669927)) (lf 5973286937) (lf 2072701) (lf 1135043456478969976))) (node (node (node (lf 10268778629) (lf 9298077834343338311710) (lf 10268778629) (lf 10268778629)) (node (lf 2039993) (lf 1153018271025725452) (lf 2039993) (lf 2039993)) (lf 16443547813) (lf 3260721)) (node (node (lf 2080579607) (lf 954875283403079756) (lf 2080579607) (lf 2080579607)) (lf 125908377247941) (lf 1957999) (lf 3506557)) (node (node (lf 1368199) (lf 9372062992111659581512) (lf 1368199) (lf 1368199)) (lf 925773) (lf 16712114405) (lf 136352529563768)) (node (node (lf 16040583311) (lf 130856850292846) (lf 16040583311) (lf 16040583311)) (lf 1007643) (lf 9445881521099197104318) (lf 1008900884732313624)))) (node (node (node (node (lf 155659) (lf 9371846792941266337816) (lf 155659) (lf 155659)) (node (lf 168228701880338) (lf 1071979318270083114) (lf 168228701880338) (lf 168228701880338)) (lf 1843297) (lf 141303956250817)) (node (node (lf 1171471) (lf 954868685662224448) (lf 1171471) (lf 1171471)) (node (lf 12953575607) (lf 1071953479075741744) (lf 12953575607) (lf 12953575607)) (lf 132506789388489) (lf 3457357)) (node (node (lf 2080595987) (lf 1117024661198012528) (lf 2080595987) (lf 2080595987)) (lf 1044953874296258756) (lf 1974385) (lf 100066161614878)) (node (node (lf 828759099600830600) (lf 1004384089891045384) (lf 828759099600830600) (lf 828759099600830600)) (lf 974937) (lf 16577781943) (lf 1117002671837872200))) (node (node (node (lf 2483134469) (lf 9372026936926361485336) (lf 2483134469) (lf 2483134469)) (node (lf 16443187349) (lf 1071979319209607224) (lf 16443187349) (lf 16443187349)) (lf 1876131) (lf 3195157)) (node (node (lf 122889) (lf 1080977171810222158) (lf 122889) (lf 122889)) (node (lf 35738356260913) (lf 8707718983484380266544) (lf 35738356260913) (lf 35738356260913)) (lf 16846282987) (lf 3490145)) (node (node (lf 10805829785) (lf 9298077853035035983936) (lf 10805829785) (lf 10805829785)) (lf 100344827939107644646129676) (lf 141303419314353) (lf 112163273670732)) (node (node (lf 1925291) (lf 950363984375562252) (lf 1925291) (lf 1925291)) (lf 2023623) (lf 2056315) (lf 1144030864524427348))) (node (node (node (lf 9597689991) (lf 1116992773750194206) (lf 9597689991) (lf 9597689991)) (node (lf 12953526455) (lf 720654014831771656) (lf 12953526455) (lf 12953526455)) (lf 7315693637) (lf 3260709)) (node (node (lf 10268876947) (lf 1080969475899916352) (lf 10268876947) (lf 10268876947)) (node (lf 1614019) (lf 1153052362060709992) (lf 1614019) (lf 1614019)) (lf 139104396091597) (lf 3252619)) (node (node (lf 1400995) (lf 8265060189303468556360) (lf 1400995) (lf 1400995)) (lf 1071978770998018190) (lf 66528306045013) (lf 112163273752652)) (node (node (lf 12819243151) (lf 1004399483859370004) (lf 12819243151) (lf 12819243151)) (lf 16711885013) (lf 140754468946164) (lf 819742003800817688))) (node (node (node (lf 900803497552822404) (lf 9298167906335885885470) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819259563) (lf 1153025967741452302) (lf 12819259563) (lf 12819259563)) (lf 7047274567) (lf 3326259)) (node (node (lf 10268893319) (lf 1135019268498227276) (lf 10268893319) (lf 10268893319)) (lf 8412634141899923931268) (lf 132507192090831) (lf 3441023)) (node (node (lf 12282290311) (lf 9298086866831360507980) (lf 12282290311) (lf 12282290311)) (lf 696403) (lf 16980549845) (lf 918839888039215168)) (node (node (lf 1071961176731369614) (lf 1004399484933111844) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1728715) (lf 141304359002353) (lf 864791194214334488)))) (node (node (node (node (lf 1335429) (lf 9298077831044803428376) (lf 1335429) (lf 1335429)) (node (lf 16308953267) (lf 122607358148656) (lf 16308953267) (lf 16308953267)) (lf 123709958062240) (lf 9482770506747171700928)) (node (node (lf 10671480971) (lf 1135012670757371968) (lf 10671480971) (lf 10671480971)) (node (lf 1564855) (lf 855785095008075832) (lf 1564855) (lf 1564855)) (lf 15638241481) (lf 3473749)) (node (node (lf 1310868) (lf 1144050657008795768) (lf 1310868) (lf 1310868)) (lf 1044953874296258696) (lf 62129856913457) (lf 878307491057238046)) (node (node (lf 1044936280432230536) (lf 1004407179635572744) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 103367511432038938879508502) (lf 13872496543863466164280) (lf 1008918477656555596))) (node (node (node (lf 9463472261) (lf 864785697058848798) (lf 9463472261) (lf 9463472261)) (node (lf 134152768077972) (lf 17181696060) (lf 134152768077972) (lf 134152768077972)) (lf 1892515) (lf 3326229)) (node (node (lf 401421) (lf 1144030865128407124) (lf 401421) (lf 401421)) (node (lf 1441187619047669808) (lf 1153049059767681072) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1941613) (lf 3228003)) (node (node (lf 123708011454623) (lf 9150512907644345892928) (lf 123708011454623) (lf 123708011454623)) (lf 130305886822541) (lf 1153054011597586608) (lf 123158389948512)) (node (node (lf 130303739125901) (lf 1099000914021089292) (lf 130303739125901) (lf 130303739125901)) (lf 6510288981) (lf 16980599027) (lf 1135030262339436640))) (node (node (node (lf 10134610055) (lf 8265006123018195828766) (lf 10134610055) (lf 10134610055)) (node (lf 136902151184567) (lf 882793497022201864) (lf 136902151184567) (lf 136902151184567)) (lf 15906709733) (lf 3211559)) (node (node (lf 10268876933) (lf 927851486615552072) (lf 10268876933) (lf 10268876933)) (lf 46734412161093) (lf 139104127590573) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 8855365006862502707272) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 647241) (lf 16712114419) (lf 116560447692884)) (node (node (lf 11476983951) (lf 122606553661476) (lf 11476983951) (lf 11476983951)) (lf 15101272217) (lf 2089087) (lf 8264852997332330070040))) (node (node (node (lf 13624254603) (lf 109963377999944) (lf 13624254603) (lf 13624254603)) (node (lf 16778772650) (lf 828752502127525924) (lf 16778772650) (lf 16778772650)) (lf 16040927463) (lf 3277117)) (node (node (lf 10671546503) (lf 1080977172481310798) (lf 10671546503) (lf 10671546503)) (lf 5302198343) (lf 16175194343) (lf 107213927677976)) (node (node (lf 15637733541) (lf 9298167931624653324364) (lf 15637733541) (lf 15637733541)) (lf 1990867) (lf 8523817079) (lf 1008913531800387648)) (node (node (lf 167133284139057) (lf 1062972118612672548) (lf 167133284139057) (lf 167133284139057)) (lf 6510321741) (lf 141304358969569) (lf 954863186761908248)))) (node (node (node (node (lf 1335431) (lf 9298086838244058185752) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 1062972119417978928) (lf 16308953267) (lf 16308953267)) (lf 876645) (lf 9482761497348356702400)) (node (node (lf 113810124955783) (lf 1080973873275338824) (lf 113810124955783) (lf 113810124955783)) (node (lf 2089151) (lf 140750240350270) (lf 2089151) (lf 2089151)) (lf 16712016073) (lf 3408215)) (node (node (lf 1302559) (lf 8265042170506912530496) (lf 1302559) (lf 1302559)) (lf 13758980235) (lf 7584161841) (lf 12215222307)) (node (node (lf 1342130965958639626) (lf 1099000913752653832) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 2023641) (lf 141303956283625) (lf 1117004870861127756))) (node (node (node (lf 10000375941) (lf 1080958479173025822) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 1099000917779185732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990851) (lf 3490073)) (node (node (lf 12013707411) (lf 1144046258291196016) (lf 12013707411) (lf 12013707411)) (node (lf 141300197695649) (lf 1153055656837546032) (lf 141300197695649) (lf 141300197695649)) (lf 139104396091627) (lf 3228009)) (node (node (lf 1008911880453079192) (lf 8855446067257749012544) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 129756131000460) (lf 16846332147) (lf 138551552737404)) (node (node (lf 1062946280693907620) (lf 1004399483456716814) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510288969) (lf 17114816747) (lf 1144037463741677664))) (node (node (node (lf 4899151881) (lf 9298059819944828796958) (lf 4899151881) (lf 4899151881)) (node (lf 1581241) (lf 1153029265873731592) (lf 1581241) (lf 1581241)) (lf 16443613413) (lf 3260715)) (node (node (lf 14295408773) (lf 1117002670965456968) (lf 14295408773) (lf 14295408773)) (lf 125907840344261) (lf 8855504637150434525356) (lf 3219847)) (node (node (lf 15369347237) (lf 8855446071655795523656) (lf 15369347237) (lf 15369347237)) (lf 7583932489) (lf 139104933028069) (lf 123158390030432)) (node (node (lf 16040419471) (lf 122607358967856) (lf 16040419471) (lf 16040419471)) (lf 1007709) (lf 14093884494345342271550) (lf 900814493675225112))) (node (node (node (lf 909820592747806859) (lf 123157517533280) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 173731159212093) (lf 140748629737510) (lf 173731159212093) (lf 173731159212093)) (lf 66528037642313) (lf 3440961)) (node (node (lf 1253401) (lf 1008922876978135124) (lf 1253401) (lf 1253401)) (lf 15503843527) (lf 140203773485263) (lf 918823944382414872)) (node (node (lf 11879620745) (lf 9298113889528636407886) (lf 11879620745) (lf 11879620745)) (lf 102762974726248130400632900) (lf 16712130803) (lf 1144019869408149568)) (node (node (lf 1581233) (lf 1044957720237375526) (lf 1581233) (lf 1581233)) (lf 8389369933) (lf 141304358772929) (lf 1135007171857055768))))) (node (node (node (node (node (lf 90117) (lf 7822320290746845429784) (lf 90117) (lf 90117)) (node (lf 132504104607917) (lf 122606955495466) (lf 132504104607917) (lf 132504104607917)) (lf 1827023) (lf 141304224686273)) (node (node (lf 13758472325) (lf 900825490133680192) (lf 13758472325) (lf 13758472325)) (node (lf 1581247) (lf 882802294725836848) (lf 1581247) (lf 1581247)) (lf 136904835915977) (lf 3293509)) (node (node (lf 10330573028832560971784) (lf 1117015865104990304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57729259970569) (lf 16040911055) (lf 1135014318682636312)) (node (node (lf 15637881009) (lf 9298276029010826690656) (lf 15637881009) (lf 15637881009)) (lf 972894631594852500) (lf 16577880247) (lf 1008916280780783688))) (node (node (node (lf 1089541) (lf 9298167903037351002136) (lf 1089541) (lf 1089541)) (node (lf 16443138213) (lf 1004410480989077554) (lf 16443138213) (lf 16443138213)) (lf 1925349) (lf 3318163)) (node (node (lf 3288457229) (lf 1117004869317623884) (lf 3288457229) (lf 3288457229)) (node (lf 17114325151) (lf 140753461575790) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3375457)) (node (node (lf 999903581619609750) (lf 8265060184905422045248) (lf 999903581619609750) (lf 999903581619609750)) (lf 59928551710789) (lf 141303419347177) (lf 107215270019136)) (node (node (lf 11611234443) (lf 1004400582834143244) (lf 11611234443) (lf 11611234443)) (lf 1827015) (lf 9187586568371679461560) (lf 1080980471888609364))) (node (node (node (lf 1105927) (lf 954863187164561438) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 140753462091886) (lf 1515577) (lf 1515577)) (lf 7852597349) (lf 3178789)) (node (node (lf 46730922074117) (lf 927847088569040960) (lf 46730922074117) (lf 46730922074117)) (node (lf 1153027619828400288) (lf 1153049060707205182) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 139104396091621) (lf 3482023)) (node (node (lf 417827) (lf 9372026958916594040896) (lf 417827) (lf 417827)) (lf 1071978770998051014) (lf 2007157) (lf 109963377926216)) (node (node (lf 12819243179) (lf 1071979316391034894) (lf 12819243179) (lf 12819243179)) (lf 8120901657) (lf 14020088513050675347548) (lf 1135043458626453624))) (node (node (node (lf 110511187370117) (lf 9371873817837565493278) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711622809) (lf 140746884087820) (lf 16711622809) (lf 16711622809)) (lf 15369543845) (lf 3162419)) (node (node (lf 2080563219) (lf 1008918478931624012) (lf 2080563219) (lf 2080563219)) (lf 117111747289221) (lf 69826572574799) (lf 3359103)) (node (node (lf 1892519) (lf 8265069198701746569292) (lf 1892519) (lf 1892519)) (lf 794697) (lf 16712114389) (lf 139650191876222)) (node (node (lf 855780697633505422) (lf 17181696160) (lf 855780697633505422) (lf 855780697633505422)) (lf 104576584825608356753915930) (lf 9445881518900173848766) (lf 1080958478770372632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7600977376260437671960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1378164161560985618) (lf 1099000916034355242) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1585320401457348696) (lf 141303956119745)) (node (node (lf 2080497675) (lf 1008911881190768704) (lf 2080497675) (lf 2080497675)) (node (lf 140200686117047) (lf 140749300826160) (lf 140200686117047) (lf 140200686117047)) (lf 16175145189) (lf 3375445)) (node (node (lf 2080595979) (lf 1135039059707527280) (lf 2080595979) (lf 2080595979)) (lf 972888033719779464) (lf 62129856946281) (lf 100066498166814)) (node (node (lf 1044936280432230564) (lf 1004396184519131144) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 729111) (lf 9372063017957968363702) (lf 1135017068199903304))) (node (node (node (lf 2483200005) (lf 9298275989428408090648) (lf 2483200005) (lf 2483200005)) (node (lf 16443023509) (lf 140752455139384) (lf 16443023509) (lf 16443023509)) (lf 1925351) (lf 3227925)) (node (node (lf 401423) (lf 1117005968829251662) (lf 401423) (lf 401423)) (node (lf 35738356228145) (lf 1153029268558086192) (lf 35738356228145) (lf 35738356228145)) (lf 16040943819) (lf 3514795)) (node (node (lf 12953329823) (lf 9371864829330008408128) (lf 12953329823) (lf 12953329823)) (lf 130305886871749) (lf 9445818464107210014896) (lf 113262785298510)) (node (node (lf 97318390292621) (lf 1004407179904008204) (lf 97318390292621) (lf 97318390292621)) (lf 1630359) (lf 8523849851) (lf 1144030866671910996))) (node (node (node (lf 10134560903) (lf 1135007172259708958) (lf 10134560903) (lf 10134560903)) (node (lf 1515703) (lf 6493893499862860808200) (lf 1515703) (lf 1515703)) (lf 7315693605) (lf 3309861)) (node (node (lf 10268876947) (lf 1135012671428460608) (lf 10268876947) (lf 10268876947)) (node (lf 1630403) (lf 1153055660595642472) (lf 1630403) (lf 1630403)) (lf 139104396091565) (lf 3375481)) (node (node (lf 1466531) (lf 8855355999663247949896) (lf 1466531) (lf 1466531)) (lf 8781650092016033906830) (lf 13724936103172250681444) (lf 113261912113187)) (node (node (lf 16040583345) (lf 1004410478975811604) (lf 16040583345) (lf 16040583345)) (lf 14564368537) (lf 140754468946156) (lf 7379409281792660979736))) (node (node (node (lf 2885804043) (lf 9371954882630858309662) (lf 2885804043) (lf 2885804043)) (node (lf 16845791403) (lf 1153055654555844622) (lf 16845791403) (lf 16845791403)) (lf 7047274535) (lf 3211577)) (node (node (lf 12282175639) (lf 1144026467752984652) (lf 12282175639) (lf 12282175639)) (lf 8412670170696942895236) (lf 16175194347) (lf 3506559)) (node (node (lf 15503646887) (lf 9371900864724097204300) (lf 15503646887) (lf 15503646887)) (lf 942163) (lf 16443547861) (lf 918841539252813888)) (node (node (lf 1071961176731336846) (lf 1004403882979688484) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 2056395) (lf 141304359002337) (lf 900819991233363992)))) (node (node (node (node (lf 1597573) (lf 9371864807339775852568) (lf 1597573) (lf 1597573)) (node (lf 1466515) (lf 1004407182319927344) (lf 1466515) (lf 1466515)) (lf 1153045214564909216) (lf 9482770506747171569856)) (node (node (lf 113810124955787) (lf 1144019870012129344) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292319) (lf 140749837697080) (lf 12819292319) (lf 12819292319)) (lf 136905372803273) (lf 3490133)) (node (node (lf 1310860) (lf 1144052856032051324) (lf 1310860) (lf 1310860)) (lf 1044953874296242312) (lf 7584210993) (lf 900827138461597726)) (node (node (lf 1044936280432214152) (lf 1044957718224109576) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1777875) (lf 13872496543863466033208) (lf 1008918479804039244))) (node (node (node (lf 10000343173) (lf 900814494077878302) (lf 10000343173) (lf 10000343173)) (node (lf 134152365310100) (lf 140751649882174) (lf 134152365310100) (lf 134152365310100)) (lf 1990891) (lf 3375385)) (node (node (lf 401417) (lf 1080987067414872160) (lf 401417) (lf 401417)) (node (lf 106115691389089) (lf 8781713125362212110384) (lf 106115691389089) (lf 106115691389089)) (lf 68726792478797) (lf 3309923)) (node (node (lf 12953329817) (lf 9371873836529263165504) (lf 12953329817) (lf 12953329817)) (lf 129756131049668) (lf 7852679219) (lf 131952939393136)) (node (node (lf 130304007577741) (lf 140752454778892) (lf 130304007577741) (lf 130304007577741)) (lf 5973385289) (lf 16980599019) (lf 1135030264486920288))) (node (node (node (lf 11208351879) (lf 7822320294045380313118) (lf 11208351879) (lf 11208351879)) (node (lf 12416639129) (lf 1071944681372106760) (lf 12416639129) (lf 12416639129)) (lf 16443580645) (lf 3162411)) (node (node (lf 1253525) (lf 954873084379824200) (lf 1253525) (lf 1253525)) (lf 46734412128261) (lf 139104127393965) (lf 3506553)) (node (node (lf 1417381) (lf 8265096218100487585864) (lf 1417381) (lf 1417381)) (lf 794703) (lf 139104664576213) (lf 116561320263764)) (node (node (lf 16040419495) (lf 122606687879206) (lf 16040419495) (lf 16040419495)) (lf 16711885001) (lf 14093884496544902529118) (lf 9297870665461944008728))) (node (node (node (lf 11476787339) (lf 112162401255500) (lf 11476787339) (lf 11476787339)) (node (lf 16778674346) (lf 90170691387428) (lf 16778674346) (lf 16778674346)) (lf 16040911015) (lf 3350935)) (node (node (lf 12282224791) (lf 1117005969500340302) (lf 12282224791) (lf 12282224791)) (lf 13893181639) (lf 140203907735759) (lf 100066498117656)) (node (node (lf 11879637129) (lf 9371954907919625748556) (lf 11879637129) (lf 11879637129)) (lf 1728659) (lf 8121147495) (lf 1080971125838446656)) (node (node (lf 1450157) (lf 1071979317867429924) (lf 1450157) (lf 1450157)) (lf 8389402717) (lf 141304358969537) (lf 1008906382290452504)))) (node (node (node (node (lf 1597575) (lf 8265096191712208519192) (lf 1597575) (lf 1597575)) (node (lf 12416606373) (lf 1071979318672736304) (lf 12416606373) (lf 12416606373)) (lf 942181) (lf 3162371)) (node (node (lf 13892706439) (lf 1117002670294368328) (lf 13892706439) (lf 13892706439)) (node (lf 17114325151) (lf 140750643003460) (lf 17114325151) (lf 17114325151)) (lf 9150666052579048063176) (lf 3424599)) (node (node (lf 10551960982613777399830) (lf 9150485886046581620800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15772278987) (lf 132507192107241) (lf 12215222435)) (node (node (lf 1342130965958639626) (lf 1004384090159480844) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1777815) (lf 141303956185273) (lf 1135019267223158860))) (node (node (node (lf 11074117765) (lf 1116987276192055326) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 1062977070374420584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990819) (lf 3522841)) (node (node (lf 12013723795) (lf 1144050656337707128) (lf 12013723795) (lf 12013723795)) (node (lf 141300197630113) (lf 1153025970560024632) (lf 141300197630113) (lf 141300197630113)) (lf 132507057873101) (lf 3342697)) (node (node (lf 1335331) (lf 9150593972437638709312) (lf 1335331) (lf 1335331)) (lf 5302181903) (lf 16443662515) (lf 139649520787582)) (node (node (lf 1062946280693907596) (lf 1004403881503293454) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8120967257) (lf 2089211) (lf 1117024662070427760))) (node (node (node (lf 10268778631) (lf 9371846796239801221150) (lf 10268778631) (lf 10268778631)) (node (lf 12953526425) (lf 1153055654153191432) (lf 12953526425) (lf 12953526425)) (lf 15906676933) (lf 3178801)) (node (node (lf 1745045) (lf 1135017069474971720) (lf 1745045) (lf 1745045)) (lf 112713432342661) (lf 9298240007368015970476) (lf 3391869)) (node (node (lf 1324114368157466630) (lf 9371954905720602493000) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 630857) (lf 139104933028053) (lf 131953610481776)) (node (node (lf 12819161231) (lf 122607895838776) (lf 12819161231) (lf 12819161231)) (lf 761883) (lf 141304358985919) (lf 918828892184739864))) (node (node (node (lf 1155085) (lf 131953610555504) (lf 1155085) (lf 1155085)) (node (lf 21207416893) (lf 140748898172970) (lf 21207416893) (lf 21207416893)) (lf 13282196226605860044900) (lf 3506497)) (node (node (lf 10330428896601853558792) (lf 1080980471016194132) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 13893165191) (lf 17114718443) (lf 918841536568459288)) (node (node (lf 15637815461) (lf 8855446074954330406990) (lf 15637815461) (lf 15637815461)) (lf 102762089264516544363790356) (lf 17114800375) (lf 1144021520621748288)) (node (node (lf 1974449) (lf 1071979318001647654) (lf 1974449) (lf 1974449)) (lf 794719) (lf 141304224751857) (lf 1144014371111813144))))) (node (node (node (node (node (lf 155653) (lf 9150485864056349065240) (lf 155653) (lf 155653)) (node (lf 16174817457) (lf 1004410480452206634) (lf 16174817457) (lf 16174817457)) (lf 2089183) (lf 141304224555201)) (node (node (lf 13758734477) (lf 918839888643194944) (lf 13758734477) (lf 13758734477)) (node (lf 12953575583) (lf 1044931881311469616) (lf 12953575583) (lf 12953575583)) (lf 16712016103) (lf 3342661)) (node (node (lf 101715631349897) (lf 1135030263614505056) (lf 101715631349897) (lf 101715631349897)) (lf 119310502109321) (lf 17114718415) (lf 1144003925751349272)) (node (node (lf 15637815433) (lf 1004379691844468744) (lf 15637815433) (lf 15637815433)) (lf 1098997070630109332) (lf 17114783975) (lf 1080973874818842696))) (node (node (node (lf 1409359877) (lf 9371954879332323426328) (lf 1409359877) (lf 1409359877)) (node (lf 16443138197) (lf 122607895019576) (lf 16443138197) (lf 16443138197)) (lf 1990885) (lf 3547567)) (node (node (lf 122893) (lf 1144026467081896012) (lf 122893) (lf 122893)) (node (lf 1581121) (lf 140753864228980) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 3408225)) (node (node (lf 999903581619609742) (lf 8855355995265201438784) (lf 999903581619609742) (lf 999903581619609742)) (lf 7315497029) (lf 132507057856689) (lf 109962706837576)) (node (node (lf 15772000427) (lf 1004403881369075724) (lf 15772000427) (lf 15772000427)) (lf 2023647) (lf 9445854497302006923448) (lf 1135023665269669972))) (node (node (node (lf 1006706695) (lf 1008906382693105694) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023577) (lf 5239505895649074839560) (lf 66524816023577) (lf 66524816023577)) (lf 7047258181) (lf 3195173)) (node (node (lf 1243006692703223812) (lf 954868686333313088) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 565315) (lf 1153055658179723332) (lf 565315) (lf 565315)) (lf 132507057823949) (lf 3359091)) (node (node (lf 1351843) (lf 9372081002112122585152) (lf 1351843) (lf 1351843)) (lf 999912930287337614) (lf 66528306159701) (lf 109964250497096)) (node (node (lf 11879669903) (lf 140752454795278) (lf 11879669903) (lf 11879669903)) (lf 15101272277) (lf 14020088513050675216444) (lf 1144052856904466556))) (node (node (node (lf 13490004101) (lf 8265096195010743402526) (lf 13490004101) (lf 13490004101)) (node (lf 16711688377) (lf 792721504877281294) (lf 16711688377) (lf 16711688377)) (lf 9003074085041038983332) (lf 3227955)) (node (node (lf 10268893331) (lf 1080976072969683020) (lf 10268893331) (lf 10268893331)) (lf 8412670172896167502018) (lf 13503521126143666995278) (lf 3383707)) (node (node (lf 12282290311) (lf 8855365009061525962828) (lf 12282290311) (lf 12282290311)) (lf 925769) (lf 139104664461525) (lf 139651064447102)) (node (node (lf 1071961176731369638) (lf 1004393987374891044) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1827019) (lf 9408965512754617893054) (lf 1135001674298916888)))) (node (node (node (node (lf 1106053) (lf 7822338305145354944536) (lf 1106053) (lf 1106053)) (node (lf 1499315) (lf 140752455024682) (lf 1499315) (lf 1499315)) (lf 141302345441441) (lf 141303419248833)) (node (node (lf 2080497671) (lf 1080969475228827712) (lf 2080497671) (lf 2080497671)) (node (lf 12953575583) (lf 140749435043890) (lf 12953575583) (lf 12953575583)) (lf 136904835899593) (lf 3391829)) (node (node (lf 10805747853) (lf 1144046258962284656) (lf 10805747853) (lf 10805747853)) (lf 1044945627757707400) (lf 7584211053) (lf 100066161877022)) (node (node (lf 1044931881714614408) (lf 1004399483054063624) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 778263) (lf 2039929) (lf 1135017070347386952))) (node (node (node (lf 4630683653) (lf 9372080980121890029592) (lf 4630683653) (lf 4630683653)) (node (lf 101167016476820) (lf 122608297689148) (lf 101167016476820) (lf 101167016476820)) (lf 1990887) (lf 3277077)) (node (node (lf 3288440841) (lf 1144027566593523790) (lf 3288440841) (lf 3288440841)) (node (lf 35738222010417) (lf 8707908134668730171440) (lf 35738222010417) (lf 35738222010417)) (lf 16040943787) (lf 3539297)) (node (node (lf 15100813471) (lf 7822347334334842257472) (lf 15100813471) (lf 15100813471)) (lf 112713566560397) (lf 1085498367919587504) (lf 116561320181844)) (node (node (lf 95119232770189) (lf 1004410478438940684) (lf 95119232770189) (lf 95119232770189)) (lf 2023575) (lf 8523833451) (lf 1080987068958376032))) (node (node (node (lf 11208302727) (lf 1144014371514466334) (lf 11208302727) (lf 11208302727)) (node (lf 12416639129) (lf 792721504474628104) (lf 12416639129) (lf 12416639129)) (lf 7852564517) (lf 3326245)) (node (node (lf 1220755) (lf 1144019870683217984) (lf 1220755) (lf 1220755)) (node (lf 1663171) (lf 1153055660864077932) (lf 1663171) (lf 1663171)) (lf 132507057627309) (lf 3408249)) (node (node (lf 160531180961796) (lf 9150503904843137646664) (lf 160531180961796) (lf 160531180961796)) (lf 5302231113) (lf 139104933028083) (lf 113261912113219)) (node (node (lf 16040468623) (lf 1044957719029415956) (lf 16040468623) (lf 16040468623)) (lf 15101272265) (lf 139105000128748) (lf 7526983234382605828120))) (node (node (node (lf 9597722763) (lf 9298275992726942973982) (lf 9597722763) (lf 9597722763)) (node (lf 12752142506) (lf 1153018271562596372) (lf 12752142506) (lf 12752142506)) (lf 7449927751) (lf 3178813)) (node (node (lf 10671546515) (lf 954876382914707534) (lf 10671546515) (lf 10671546515)) (lf 8412670172895966150788) (lf 140203907735783) (lf 3539327)) (node (node (lf 12416508069) (lf 8855446073854818779212) (lf 12416508069) (lf 12416508069)) (lf 1745107) (lf 9298276040563618513108) (lf 954868685058244672)) (node (node (lf 1450033) (lf 122606552842276) (lf 1450033) (lf 1450033)) (lf 137453853360330) (lf 141304359002305) (lf 918834389742878744)))) (node (node (node (node (lf 1138823) (lf 7822347312344609701912) (lf 1138823) (lf 1138823)) (node (lf 1990835) (lf 950367285326413872) (lf 1990835) (lf 1990835)) (lf 140752589668512) (lf 9482770506746634698944)) (node (node (lf 13892706443) (lf 918844286689706056) (lf 13892706443) (lf 13892706443)) (node (lf 17114325175) (lf 104464342564924) (lf 17114325175) (lf 17114325175)) (lf 16712081641) (lf 3539285)) (node (node (lf 1212556) (lf 7600959383852160712768) (lf 1212556) (lf 1212556)) (lf 13893214411) (lf 7584194665) (lf 918823944785068062)) (node (node (lf 163830118498314) (lf 1062972116733624328) (lf 163830118498314) (lf 163830118498314)) (lf 1827033) (lf 13872496543862660726840) (lf 1080976073842098252))) (node (node (node (lf 11074084997) (lf 918828892587393054) (lf 11074084997) (lf 11074084997)) (node (lf 134152767963284) (lf 140752455188542) (lf 134152767963284) (lf 134152767963284)) (lf 1925315) (lf 3408153)) (node (node (lf 3422724115) (lf 1135030262943416416) (lf 3422724115) (lf 3422724115)) (node (lf 141300197744817) (lf 1153051258790969392) (lf 141300197744817) (lf 141300197744817)) (lf 68727060930637) (lf 3178857)) (node (node (lf 15100813465) (lf 8265096213702441074752) (lf 15100813465) (lf 15100813465)) (lf 112713499443340) (lf 111830139851395719213236274) (lf 131954482970736)) (node (node (lf 130303739076749) (lf 122606285078542) (lf 130303739076749) (lf 130303739076749)) (lf 8120901717) (lf 2072827) (lf 1144037459110920227))) (node (node (node (lf 7305658333200028598407) (lf 8855337962174994251806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711622839) (lf 140748226887688) (lf 16711622839) (lf 16711622839)) (lf 15638241477) (lf 3195179)) (node (node (lf 14295441557) (lf 1008916279908368456) (lf 14295441557) (lf 14295441557)) (lf 97926681079912863791333380) (lf 9298240007368016167116) (lf 3539321)) (node (node (lf 1351813) (lf 9150539933640156676168) (lf 1351813) (lf 1351813)) (lf 925775) (lf 16980549875) (lf 123157516910627)) (node (node (lf 12819193999) (lf 122606956314666) (lf 12819193999) (lf 12819193999)) (lf 14564270233) (lf 14093884496544902398014) (lf 100067102097432))) (node (node (node (lf 13624270987) (lf 113261912883278) (lf 13624270987) (lf 13624270987)) (node (lf 137451705614506) (lf 1044925284241702948) (lf 137451705614506) (lf 137451705614506)) (lf 9076870068535266164902) (lf 3375425)) (node (node (lf 12282159239) (lf 1135020368009855054) (lf 12282159239) (lf 12282159239)) (lf 15503794375) (lf 17114734831) (lf 107214598766616)) (node (node (lf 15637815463) (lf 9298276018015710412876) (lf 15637815463) (lf 15637815463)) (lf 1744981) (lf 8523800691) (lf 1116999922857476160)) (node (node (lf 12953460909) (lf 140752454975524) (lf 12953460909) (lf 12953460909)) (lf 6241820749) (lf 141304358904033) (lf 1080963976328511512)))) (node (node (node (node (lf 1597579) (lf 8855392002071987912728) (lf 1597579) (lf 1597579)) (node (lf 12416606357) (lf 1099000916437008432) (lf 12416606357) (lf 12416606357)) (lf 876647) (lf 3195139)) (node (node (lf 13892837519) (lf 1135017068803883080) (lf 13892837519) (lf 13892837519)) (node (lf 12819292319) (lf 140753058922600) (lf 12819292319) (lf 12819292319)) (lf 7449976939) (lf 3490135)) (node (node (lf 10551960982613777399822) (lf 9298059838636526469184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13893197963) (lf 141303419363565) (lf 12215222339)) (node (node (lf 1417387) (lf 122606285062156) (lf 1417387) (lf 1417387)) (lf 1728711) (lf 9445854497302812360920) (lf 1135019269370642508))) (node (node (node (lf 13221601413) (lf 1144008873956327454) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 1071984269629177960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1597603) (lf 3359007)) (node (node (lf 945853788350218387) (lf 1144052855360962684) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 869299194036617376) (lf 1153055657374416952) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507057873069) (lf 3162479)) (node (node (lf 303139) (lf 9298167925027583557696) (lf 303139) (lf 303139)) (lf 7449731087) (lf 16577880243) (lf 139651064365182)) (node (node (lf 1062944631225090188) (lf 122605076447246) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288921) (lf 2056435) (lf 1135039060579942512))) (node (node (node (lf 110511187370119) (lf 7600977379558972555294) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711688377) (lf 6493893502061884063756) (lf 16711688377) (lf 16711688377)) (lf 15906676901) (lf 3211569)) (node (node (lf 14295408773) (lf 1144024268729729096) (lf 14295408773) (lf 14295408773)) (lf 125908377215173) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 1324114368157466630) (lf 9298239987019668127816) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 7584096333) (lf 16980582645) (lf 131954483052656)) (node (node (lf 16040583335) (lf 14966587452) (lf 16040583335) (lf 16040583335)) (lf 679963) (lf 9445881521099734106334) (lf 927836091439497240))) (node (node (node (lf 11610988683) (lf 136351657066616) (lf 11610988683) (lf 11610988683)) (node (lf 1564735) (lf 828759099197292592) (lf 1564735) (lf 1564735)) (lf 13282160193960349040712) (lf 3522881)) (node (node (lf 10330573011789929414664) (lf 1135023666544738388) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1646665) (lf 16040943823) (lf 927831143637172248)) (node (node (lf 12416491657) (lf 9298276019115222040654) (lf 12416491657) (lf 12416491657)) (lf 102762974726248130400632852) (lf 16712130791) (lf 918844288233209928)) (node (node (lf 16174817457) (lf 140752454991910) (lf 16174817457) (lf 16174817457)) (lf 1040479) (lf 141304224751841) (lf 7600923333064909127704))))) (node (node (node (node (node (lf 90119) (lf 9298059816646293913624) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 1044957720505810986) (lf 1466419) (lf 1466419)) (lf 1826975) (lf 141303956250849)) (node (node (lf 918828891447050372) (lf 927847087897952320) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114341567) (lf 1062946279820984368) (lf 17114341567) (lf 17114341567)) (lf 15638257865) (lf 3391821)) (node (node (lf 7969822186296669536392) (lf 1144037462869262432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 128106595131529) (lf 9372026984762366017742) (lf 107213927727134)) (node (node (lf 15637880969) (lf 1004380791356112904) (lf 15637880969) (lf 15637880969)) (lf 1098995421161226388) (lf 17114783927) (lf 1117002669690388552))) (node (node (node (lf 2483101701) (lf 9298239960631389061144) (lf 2483101701) (lf 2483101701)) (node (lf 16443187365) (lf 1004407182856798264) (lf 16443187365) (lf 16443187365)) (lf 1876163) (lf 3178773)) (node (node (lf 3288457225) (lf 954876382243618894) (lf 3288457225) (lf 3288457225)) (node (lf 35738356260921) (lf 140749300006960) (lf 35738356260921) (lf 35738356260921)) (lf 15906726059) (lf 3440993)) (node (node (lf 999903581552427150) (lf 9150503900445091135552) (lf 999903581552427150) (lf 999903581552427150)) (lf 59928551661581) (lf 141303419347121) (lf 109964250415176)) (node (node (lf 1400971) (lf 122604942229516) (lf 1400971) (lf 1400971)) (lf 1826967) (lf 9445854496202495295672) (lf 1135023667417153620))) (node (node (node (lf 2617368583) (lf 1080963976731164702) (lf 2617368583) (lf 2617368583)) (node (lf 171528109367320) (lf 6493884492663606050824) (lf 171528109367320) (lf 171528109367320)) (lf 7047258149) (lf 3227941)) (node (node (lf 1243039678052057092) (lf 1008911881861857344) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 581699) (lf 8781713156148537688168) (lf 581699) (lf 581699)) (lf 132507057823917) (lf 3277173)) (node (node (lf 1368227) (lf 7600977402648716738632) (lf 1368227) (lf 1368227)) (lf 1071978770998050958) (lf 68727597867093) (lf 112162401181772)) (node (node (lf 12819243175) (lf 1004396185324437524) (lf 12819243175) (lf 12819243175)) (lf 14564368585) (lf 141304224719085) (lf 774706007527112728))) (node (node (node (lf 13490135177) (lf 9298113863140357341214) (lf 13490135177) (lf 13490135177)) (node (lf 16711622809) (lf 140748226936846) (lf 16711622809) (lf 16711622809)) (lf 7449944167) (lf 3309875)) (node (node (lf 10671562903) (lf 1117004869988712524) (lf 10671562903) (lf 10671562903)) (lf 7822338331541218279556) (lf 140203907735787) (lf 3408255)) (node (node (lf 15503646887) (lf 9150512914241415659596) (lf 15503646887) (lf 15503646887)) (lf 925793) (lf 16980549861) (lf 900827140743299136)) (node (node (lf 1071953479747289230) (lf 1004396186398179364) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 2056415) (lf 141304359002361) (lf 1144008873553674264)))) (node (node (node (node (lf 1138821) (lf 8265060162915189489688) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1004403883784994864) (lf 12282388627) (lf 12282388627)) (lf 140752589668568) (lf 9482770506747171700960)) (node (node (lf 5301854223) (lf 1116998272247857216) (lf 5301854223) (lf 5301854223)) (node (lf 17114341567) (lf 101165807665208) (lf 17114341567) (lf 17114341567)) (lf 16712016101) (lf 3424597)) (node (node (lf 10738630796) (lf 1135043457754038392) (lf 10738630796) (lf 10738630796)) (lf 8560262138234951729288) (lf 7584211049) (lf 107214598815774)) (node (node (lf 1044936279761125512) (lf 122604673794056) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 974871) (lf 13872496543863466164312) (lf 1144024269602144328))) (node (node (node (lf 4630814725) (lf 100067102146590) (lf 4630814725) (lf 4630814725)) (node (lf 134152768077988) (lf 130856849883196) (lf 134152768077988) (lf 134152768077988)) (lf 1892547) (lf 3293461)) (node (node (lf 106505) (lf 1008922876307046484) (lf 106505) (lf 106505)) (node (lf 1441187619047702584) (lf 8781695110963702595632) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15772246187) (lf 3195235)) (node (node (lf 123705863954585) (lf 8265069192104676802624) (lf 123705863954585) (lf 123705863954585)) (lf 130305886871693) (lf 1153054011731804336) (lf 123156846370912)) (node (node (lf 130303739125925) (lf 1044957718492545036) (lf 130303739125925) (lf 130303739125925)) (lf 9076798002143725928598) (lf 17114833147) (lf 1117015865977405536))) (node (node (node (lf 13355786375) (lf 7600923336363444011038) (lf 13355786375) (lf 13355786375)) (node (lf 16711622839) (lf 855771899257929736) (lf 16711622839) (lf 16711622839)) (lf 6778560549) (lf 3162407)) (node (node (lf 14295408787) (lf 918844287360794696) (lf 14295408787) (lf 14295408787)) (lf 1613893) (lf 139104127590605) (lf 3424633)) (node (node (lf 160535408844834) (lf 8265069196502723313736) (lf 160535408844834) (lf 160535408844834)) (lf 647245) (lf 136905641320661) (lf 113262785380430)) (node (node (lf 12819194023) (lf 1062972117538930708) (lf 12819194023) (lf 12819194023)) (lf 16711950553) (lf 140754468897004) (lf 7822131139562495524888))) (node (node (node (lf 11476770955) (lf 105565331488832) (lf 11476770955) (lf 11476770955)) (node (lf 16778772658) (lf 792723705108496420) (lf 16778772658) (lf 16778772658)) (lf 7449927719) (lf 3244349)) (node (node (lf 12282159251) (lf 1008919578443251790) (lf 12282159251) (lf 12282159251)) (lf 1630279) (lf 132507192058063) (lf 94568939978776)) (node (node (lf 11208532105) (lf 9150593979034708475980) (lf 11208532105) (lf 11208532105)) (lf 1728707) (lf 2023543) (lf 954870336271843392)) (node (node (lf 7583834161) (lf 1004407181514620964) (lf 7583834161) (lf 7583834161)) (lf 6510321749) (lf 141304358969585) (lf 927841588997636120)))) (node (node (node (node (lf 1204359) (lf 9150512885654113337368) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 1004410480854859824) (lf 16308920467) (lf 16308920467)) (lf 843877) (lf 9482770504547611443392)) (node (node (lf 10671480967) (lf 954873083708735560) (lf 10671480967) (lf 10671480967)) (node (lf 1564831) (lf 17181179964) (lf 1564831) (lf 1564831)) (lf 16175145161) (lf 3359063)) (node (node (lf 10738630796) (lf 7822320312737077985344) (lf 10738630796) (lf 10738630796)) (lf 15772262603) (lf 7584194609) (lf 1008913529518686238)) (node (node (lf 163834346430498) (lf 1071979315988381704) (lf 163834346430498) (lf 163834346430498)) (lf 1777863) (lf 13872496542763149099064) (lf 1117004868713644108))) (node (node (node (lf 13221568645) (lf 1008900885134966814) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 1062972120760156228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925283) (lf 3424537)) (node (node (lf 10134659219) (lf 1144037462198173792) (lf 10134659219) (lf 10134659219)) (node (lf 141300197744801) (lf 1153052358302613552) (lf 141300197744801) (lf 141300197744801)) (lf 68726792429645) (lf 3211625)) (node (node (lf 15101075617) (lf 8855392024062220468288) (lf 15101075617) (lf 15101075617)) (lf 129756131049612) (lf 16577896691) (lf 136350985551907)) (node (node (lf 792728653582860428) (lf 1004392886386851854) (lf 792728653582860428) (lf 792728653582860428)) (lf 5973385241) (lf 17114816755) (lf 1144037461594194016))) (node (node (node (lf 1122313) (lf 9150485867354883948574) (lf 1122313) (lf 1122313)) (node (lf 136901614297241) (lf 140746615652360) (lf 136901614297241) (lf 136901614297241)) (lf 15638241445) (lf 3244331)) (node (node (lf 1220741) (lf 1080973873946427464) (lf 1220741) (lf 1220741)) (lf 117111747322053) (lf 9298240007368016167084) (lf 3187075)) (node (node (lf 1876133) (lf 9298113886230101524552) (lf 1876133) (lf 1876133)) (lf 6510190665) (lf 16443662549) (lf 123157517459552)) (node (node (lf 16040583339) (lf 116010289201200) (lf 16040583339) (lf 16040583339)) (lf 16711884953) (lf 14093884496544365527102) (lf 864785696656195608))) (node (node (node (lf 13624500363) (lf 116560447766612) (lf 13624500363) (lf 13624500363)) (node (lf 21206925373) (lf 140748495519780) (lf 21206925373) (lf 21206925373)) (lf 1908841) (lf 3408193)) (node (node (lf 6715326495144419672198) (lf 1144027567264612430) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 13490512007) (lf 16175194319) (lf 878307490654584856)) (node (node (lf 15637733513) (lf 9372081008709192351820) (lf 15637733513) (lf 15637733513)) (lf 64327135043605) (lf 8523800679) (lf 1135014321366990912)) (node (node (lf 16174686381) (lf 1004399485067329574) (lf 16174686381) (lf 16174686381)) (lf 8389369941) (lf 141304358904001) (lf 1116992773347541016)))) (node (node (node (node (lf 1597587) (lf 9298113859841822457880) (lf 1597587) (lf 1597587)) (node (lf 16443187379) (lf 140751649767472) (lf 16443187379) (lf 16443187379)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 927828394254614662) (lf 1144024268058640456) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 17114325175) (lf 1099008062188847212) (lf 17114325175) (lf 17114325175)) (lf 7449960491) (lf 3391835)) (node (node (lf 10551960982613777367054) (lf 9371846814931498893376) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8634004080183119200394) (lf 141303419363561) (lf 13087719596)) (node (node (lf 11611234443) (lf 1004392886252634124) (lf 11611234443) (lf 11611234443)) (lf 2023635) (lf 9445854497302812360888) (lf 1008922875703066708))) (node (node (node (lf 13221666949) (lf 900819991636017182) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 1099005867393450088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8929278100447367282850) (lf 3490079)) (node (node (lf 1220629) (lf 900825490804768832) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119024) (lf 140750642249788) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104127639757) (lf 3211631)) (node (node (lf 319523) (lf 9371954901322555981888) (lf 319523) (lf 319523)) (lf 113813078204559) (lf 16846315699) (lf 105565331415104)) (node (node (lf 1062946280693858444) (lf 1004407180038225934) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8120901705) (lf 2056427) (lf 1144046259834699888))) (node (node (node (lf 13490004103) (lf 8265060166213724373022) (lf 13490004103) (lf 13490004103)) (node (lf 1515673) (lf 140748226920460) (lf 1515673) (lf 1515673)) (lf 16443547845) (lf 3244337)) (node (node (lf 1237015) (lf 927853685638807628) (lf 1237015) (lf 1237015)) (lf 117111478853765) (lf 9298240007367613317292) (lf 3441021)) (node (node (lf 1499303) (lf 9298276015816687157320) (lf 1499303) (lf 1499303)) (lf 794701) (lf 136905641205973) (lf 136351656992888)) (node (node (lf 16040386703) (lf 122608298491966) (lf 16040386703) (lf 16040386703)) (lf 1007691) (lf 9445881521099733975230) (lf 954857689203769368))) (node (node (node (lf 13758472331) (lf 138550680322172) (lf 13758472331) (lf 13758472331)) (node (lf 69823350956063) (lf 96767761154096) (lf 69823350956063) (lf 69823350956063)) (lf 136905372803303) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 1144030865799495764) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729259987013) (lf 140203773452495) (lf 1008913529116033048)) (node (node (lf 15637880997) (lf 9372062995410194464846) (lf 15637880997) (lf 15637880997)) (lf 134704470204565) (lf 16712130743) (lf 954873083104755784)) (node (node (lf 12953460909) (lf 1004399485335765034) (lf 12953460909) (lf 12953460909)) (lf 778271) (lf 141304224751809) (lf 8265006119719660945432))))))
set_option maxRecDepth 524288 in
private def p19373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e062028b808ccb1b243324b4f969e0e2c1c48adc968b0dcc1d746a187962f521bdc36906f518861ff8b448ab70f242ad400b80161a843104b43852a2d0a5e6c5b517992d861ff8b6097ab15a45c24bd381c203fa5e6c29917991946202865097a30a445df4bcf86d202fc1be4ba786a60d7c4438ba711091a4e3558692820716d42ae85c881f7040c1c580fa8b731804207412f880204bc2dc4bcd880a2f322adc36d0ab50e061b6838096770db459d4bcd8bd213d42f0459d8afa11fc2ce4b43841a2d0a5e5c5670b99156e2ad8384978317ec5b94b4787fe2d1a5a1c24d16851b6e5e086da89db16ec2764add87fa2b725e1c3c317852ee65dc859296bf0ff45af4b9381ae008206ec0dd17252f2630181fd057d2f1e18a83ec978b13d430c4b7987f60fcc2d58b788a170fdc2854bc381fe193c2c94bc18dba1b3211cc20d038309b40e08237846e0eb411c450b8b5615c41b483b50a8e142a56ecadd02352efe2da84ec975b10142f68bac977b0da42a3837c977715a41c24b65880e2d92328c2950ca12d1608d8b4505611a36106824d0461142e1be868d0d261b7435586cd0dce1b842c785d30a16170a5dccafd0d992d2e1fd83bb07e62d2a323c36d0c8d0a3e14782bc976f0da41688378976b1b342c94bb3845204425d8cb770d951a5e372869707212ebe2c08585087d19fe1b680d507960e12207c401079a103a33ec67f0cf92eb62d785de975701640804ba98ad217225d3c4f305e60c541a14b798baa2de420544138c0a104a5d2c4070536048a5d1c5eb08252e86200812d16c92d9e1898b66973f0a0415e455f8522157a5cec37107d92d9e148826f04e208645b34b8586da2e125b0cb6101c21ab408d86418cfe19025cdc20d0afe0a4411d4b998d4e18de3688636972f12d45664b958afa15e421f4b93819e00825a3cb4702351aa62da85c88c7b19d433d86e50d5618f4354811b07b6102a5c7c407171d2e463198b6f01fd2b5620380e7052e2b525c7c29702452cfe20385b9852e2cfa2dbc5b90b6e10fa5c6c3710b6e15025c5c4050b760a6c2f24a9186da0e121c0c2d707012a0654882ad15012e261b68380970f1aac3544b8581aa0e122f1c405054613d42f144fb89f6140421f4b838aa2158421f4b8189ea17725bfc20d04d913b6106826e89cf139c276843e969f0ff420586a30dca18f43718b4e96fb0a441374b53876e0da45a94b7b87a6124c2d24b5596aa1a32305c401079e182a5bcc6a316ef1b943714b758b6a2dce26485ca96e315fc079820d049e08ea5b7c0bf02212db63518ad096d7034c0884b6981aa04425b3c1a9087d2d9614980f302452d8e0b582408c1704dc3054b61877a102a5afc5d50dc61b9433a82ae969310045a44b5d8802104a5adc2f306212bee57d85c496b31b7436d460b8c16104a347c6d10d1d2d5e1b483b106fa2bfc5684b558dba1b9a5a9c37d01fe2d4634686dd0c692d3e08d838f0ba92d3614c85de8be716ec2bd84050be60a1c2ef4b49879e2d225a5c5c508162bee57d86da8abf083411d455986da157c255843e8a9b15342ac843e8c7f1aac31f4b498bfa104a5a3c2af168b18f43728674968703ac2c3823a968316ac2e24b3f81ce048a26dc40109b505460178150967b0f1c1c14b3b85ae0e0a59cc2450786040232ac31d15d119462dd85870bbd193e36986398d5618e220bc0390041066624f819882b7011c09e864f02b6105c20e814f16660662327c13d0c9e194436b86d90c8619540a7841903312c261cb8399161119c63608670833301ac0cc4b378afe2cd61e984990b452cce32986428d071a843414b31962e190a597c32f07d92cb619683ec96570bdc010419580d60652594c49f032d2c9e09e844d029d065609e8194964b142426a4b05878e0eba014c029029b04f40a645a7807e2c122cfc59f0732169a35cc6c90d712c8e0a081948c37186c005461d8c3a002a590c62b0d9219ba58fc2cd07d911ee233851108f50bb6164833105d90cae19583ec963b189c331c6d70cc52c6e15482768c770404312c6250c752c6616482ec8d8f1b043634b178dae193a58ac4d51627128c25283ec8d63194436c86548c5f02d410440418592010423182e88c47188c31746538dae194a323c3c70709187e364864689bf187c358841e89b70f14208442389b6108c26f4b118282011c0ad49518dca18f24a3cb11128e252c1a78950928f0d841aa894696230d941ad835112c901de03b83ec961f14ec229856c961b01d41f64b0b85621b3c36886789613100420685dd07d60d0a579c40106da0f141d74aeb88020f3c3038412942f10045794a1588062baa4d5ca17142a0eba4d4c9a913560eba583c273062716fc2de843e861b0c4c1cb830c960b0b241bf845f05d912ae25584a907d92c0e18d83ed09520d2a580c3d5020d2bfe3528afd8dba1a3257dc6dd0d492be648084b512092bde18e834a831f05140a3818e871b0e3c1c685d495eb100c1798af3862a0d12578c5b515df06741384aed88022bae179834895d30bcc200834495cf16ec2f04ae58802103a571c5b50b992b8618a833295bf07641384add8baa2b6e31f86ab0dd52b6625f84cf087d2b5e26084d1087d2b56094812295a70eb41cc806701a6097c0834ad187f60ec41f7840a80e301c41f641978282065a567c13d02a1) (ReplayFast.packedGroup 6 0x222c5fd8067110d22461168b0f0469221e24b820f07aa0c441798353110d223e069820e911b01340c548898542048a437cbb906f9083e4378bd1041d221601e82e88faf1a4c2e1420f9122083c3eb8885076e0ef444484db1115221660a888d041e306444584db17c62bac20884151112220c44783970bea0fdc1ad83510a8e224c44288870b5615c418a834309c214742e983330dce0b3c5f64c1986c60d7c1a98883110a221c1798c17862a13dc1a14c15841e0d9c1b2888b17c6220a609c0db0221189e313837c98230e6c5c74c0f84962a4a606c57f0b49302e06d8114981305540434c07809201a2600c2a30bbf16ec2ef4bff8b6a0fb25fac5b517bf172c2e483ed08b2129426c4bcf8a862f3a418c5ab0ba51c8e1c785928423160c10885408dc30b3c370472187c2175236ec071010d083e1078bd110dd1b0e1e28ae4895710fc19cc31b09d20d0a107c3391106083c1ad8884867715c42d583910d321ba436f86d317e9083e19c888309560cec10746558b5615c42e9433b880221bc0fd815f06760d44443433b85220c5427b834303ca0eac1d4839d048209ac1f643398fae12ac1078bf1111e0f0c096883101c20ffc44883cd092e103c5ef85f5112616ac2b886c3110a0fe419c888910de1c84188806501b61b7408a85d515ba021c37583dd00da195431f8699110e0cec08f472185e60d3c443433997e2223c20785f5112615c424b83cd0fae0f0c07083ff06d20ce2361c4ab041e2fc4447840f0bea224c2b888910b560f345ef84970fae0f0c096883101c20ffc39087230d8622241b483f7067321bc36e85d50dce1ba457e839106f20bbc19c415d86d20c4418682ef059e05745f6cafd06f12cde019806886730b3c184420f911a083c1b28882841f12ac1078889078a223419c836111090ce619c810d1675083e255812d10622234448836506c20d544418885110e103c18a82f315ea0d0c0448bed079a0fdc3eb83b701c2126418482cf10de2cdc2a183790d16254436e811e81df03bc107431980fe0c62255c88b09560d8c44144ab911612ac5ff45638ae21752255cbfb0ac6222c39087230d8622241f784c90fae0ef4390872306a6221c18a82f306860ccc277840b05b216cc3528afd18010d062558341063d3016179834498070f1c5dd4c01859e0dec1bc80bf0a86045419885cc8ac7222c2b18bff86be22125fbc2d115fd158e5fd888b11220fcc3eb83bd0e421c8c1b183531106221c24b86c30ac60c54179888911260d0c2d584e108161a8c3528b7715fa174c2b8888f10de0f4c5fb8b368d87125c16b83c70d860c3218cc31906691b0e59d806500be04343614bfd8ae22de234dc69b0d6d2fee445836711192fe601b82e697ef150c18482cf06f1156607a855897eb174c2c785c309c22fce23b84b10a591b7612586dc97e30f3c3038ae497df0f3c2fe8ae497db14143084beb817e04525f4c4f7068d2bfe1f7854715a22bfc1bc4be795fa1a942054bb581da00825abc5710b5617525a9c39b02411b3e1e984990d9e0c3a107c20f01792d4622f82e896070c541a146e5876e151c1fb837d16a62bf41c78bb4883f0e1c02082348017002c20f46dd84fa1b5a313cb5101f9186e30d86268db316bc2ef46d782be1b4610682368d9f0ea42d146c984fa057c11b42e588aa0b92362c15702aa2c62361c335019e0c6401046c185e60c2235ec033006e0e0a35dc04f075d1ace2a184b10b851566077802086730b5c1c08339066a116418b84d68a9f153c2ac463d87f618f2357c3ef16ad1aae2018b0282a3113c0a8462f828618ba08ec3ff0239082e0a1820a8413050c104419b8282066a16ac2c505a9053e09e814e86fb0da41be437986d20de22eac3fd0ba9047e1ff811e8baf0ff42eb45d387fa174a34cc6ab0d3118ae364862a8d371b6434d461d8db21872340c6d90d0118a636c86288c8b1b6432246898d861a221c8c6d107211a7e36886ce87c71b741f146878dba1a1a29ac6e50a6919ce33986ba8d0b19cc342462d8d8218b230dc6d70c351a7636b86bc8a6b1b1429a441f8d66107a34dc6af083d0f8e34f83e287231a6c1c846998d3a0e420aec699072104fe09f815c82370ffc08d4381878e0e025f2c12901ce048a2ecc3fd0bb12cf61b68b3c974710145d144138802104a0ccc14103312cde12a8b3695cf10145734af788062bda172c2c905c90bae16482ea8a830dc42a040bd86e602f220ac40108290e1e1b6838687070db41c1431f859a0c7a173c2c905cd0ba616482e8868b100c1a2434788060d1a1a1c40306850d2620183488697100c1a545e5880a17922eec4050bb9178620285e08243101c0904123880e048a092c4070249177e20285de97c70f342084b8d8b022e325d3c0f3053a049e2038126870b0f241b680db0709158e2028ba6870b158c1c2463b862a0cda2cec63b0d59130e2fd855d0b3a172426185b297c32ec42c94bdf8a8e22245eec36d0a86036c1c244b9898612e42e54bdb8a861aa25ddc36d01b62eea25cc4b9175d130e26185670b9d2f6602b82cf06151b8623b83088823100420846938d261b825ebc57b0bde2d325cdc26301d62e6a5a6c4050b762d32205c3fb0815171636d85c48c9f0404327859497ab0ffc070811a8b6716cc2d8843e970317a42d78b808dc71b941fe86e30ba9)) (q (ReplayFast.packedGroup 6 0x193433886c70ce626cc4d189a7080a100403589b1045e14cc0cc85c10a96163430b82a504f1066620284010c1e097430a406b880a10042e3860f0b1a166423d89ae800f0e8c1d283a7072a1074003806b0356070c4d44007883a11bc0a989a1142627240dc89ff132a190c58b8653000e286c0ee81e113ee056c4dc4007893e06640cd89b9000e076c4f889f69393107450989a108de06c450c844b029e26ae3218b1703aa073c0eb89b913ee286c023c04713e1267e0268020883b0f9c13e8aee80d711bc0a981f3134206e44ff89950c862c5c3298b291436065c591841d000e01ac09f89b903be27da4cac13d07460e941d3839502a2053459389ab0056287419885a7139119864ca89cf148228dc32cc37f191511be0a9899f033a198423789f313ca166c0f681b88b3711c420184050942146c283446f88de07d42cd89ef193a27422cdc4e10806101c13e859a88df11bc32c89e583e627a232cc4e10806101c0f6859b83d207940368053013d11be4f3846f0b3627a2237c1c7162211bc4f2459b93ce127c0cb86530cb6196433889ed080a10040f681b90b3607c413c85090b8218544fa459b880a100415689eb13ea166c291861693e311bc09f466182a606744f3899f192e27c40d98c99010a27440868661057227d2330c2a513d227b411a8459193a27bc15f8b1b0b8e19b433886530cc22ca40f889f30a12323264ec2b713e932660a9899f13e232640a989f1080a100420389d113ea04e413186131937132c30b4c99836601f44f48403080e062c0b0809f015626da64bc4b1192d30e61258c38992f07cc0dc4b11838e072c0e489e513e626dc58886b1033132560368c9099270f9c10682729923012404f43d187a22d72647c22f06fe08b25d3c09d174d323625084d489df13bc17c834285c30c5426282e10665322e1838455006e0baa644c13517c5321e0428114990b123c2d14c83806e115418382e89903129c22e81af09b131fe06a838298fb05240a5826c984309646104c7b83fe0afa63cc05b004131de1e28b5c8d3704ac089461b892e2d6a1eec099012600821c8c69b08f90b1e0f281630625042e0a38145031901160128bd5023e0f740858109008a0e4406382c70c3531d61e180fe98e72b5c2e54c71833a06e2637c5ab0b262ec42e94b3b878e2cea636c3c7062131ae05e802098d300e401e838298cf0ef42054c6588fa19cc3264c6387360eac1874c6188be0c3a62fc60316e5222e1f7888a94db29b416a40ed81da048a5e1c5431785317626585ca98b706741364c1d879a30725dac0f1176931661da83bf10052ee60ff84229587151c5dc42e585ca2b0a5dccbb906f1315e2b8891298ab132c0df4c4f8776313a629c4cb037100fe01f8b1898a30f642054c4f876a0f0c40d4c4d87ea0df258fcb1f0689312e1f7837c963f07841a1445388a62c7a623c4c90996021a16fc57105bd1a4e3498b4097c316ac5f085d4988715c44834c3f8a8e21ba616c28315dd2f260ce8272975b07fc0df42df876a151c1fb886e81b30b7c06c8b3c96f70d241cb8ae48bdb17b41844b678a8e164a249c3d309260c22007c00f00d101ce0398020963f11442e748b3813a0d2a128c20f026e0942397c4f70a5d0946397820f04a230c4459428984920a245e448af8c0616d445748b38b6a21ec30188af8d520a0c137821f18891cce141826e8bdb00dc58c43b7985a17b42d785cb08b210141438ae704e22eb42508149073e2c7c5d7425184a20edc10746d7845a16f41fdc4610ad90ede14086d684a31f5443c820f184a1ccc12883b70e5e21dc43f80e107de0da41fd8ad10d461a943538b7710fa2d6434f854715fe22042b885ab0ba62d0434b858f08da09dc22282ff08fa1ae43374733841e1cbc3998c43041d1cce43d848d8bee0a1c132c4f515cd0946107872f091a099412888b316ce083a128c2510e6618240fe88ae96cf18241288c448e670d8c44c448d841e1cbc623857f04a20f4c61f85a516f6123424187330e6a2d9a61fc6090e661cd461f4c4984ba0afa623c72f04cb21ec107860904ca083c622c1fb187b0a0c15f472f841e04dc3974adb95b61762397c20f187a1cba2ffc5ff0205167e247859e8e5f0d9c107850910f20a2462182490e5e0706106860f03811cbe3978731187d310e14584ec987f0a24128820d187e09b411b80cd01ae31060d38169004130fe1288281187d30a63078249185130fe106826f046e08c42df8167170530f61b38c3110f130ee2b885929873057c0c54c3780be01940104c3582ae062a619c487092210fa618c281177d30be0b08188985b17b42d785c89857087c13741c183820afa614c2891841309e2dd826e8daf096436b4c25825620ba611c1a904e130860fc82be915f0a2415f43b7876e1f7c1de88ae876f0edc1d887e094db1a14326437795560ddc53644ff892a167a27cc4ff09f210fa447c45b05d11a660498120841f223c10781108c531a64369420f8c5204d41074c1f85f6026c50b4c1d892e0c4260dc5bb0bc930664428114982b0bcc1a14be980b603a41334be7807a0b9a445cbe706f9221e175845b066d220e09380978122025c010466b862a2fa2314c88711060d8c445424781c6091c06286290cd52fee1cb83ab020d2fb60c082349127123c21f426787ae099c0834887841e) (ReplayFast.packedGroup 6 0xe0a1e8c13507a1147e2da8ba88a2308545c644f18b5609fc5a744eb825204420d5c20d02ae06aa273c5f7057d12a62c285810b6e139c2f0434186da2c1203ac0750681124e11a822d0a7615b2242c2c908f7036c1c1447395020a9c1548a7c88e30a0c15e425b84b60af2237c6e716b2170a226c2c9059a0cca225c2c906fd05e62a381788883100c1d1441d81a6045a20dc38f02350f9e10282c287470b341b78bfe86ff0f2c63f433d8b5e1014183c2cd06de0fb2176c2c90596124a10dc15303fe064a105c76b05a21dba0eec24518e906ae11b8167062609ba0ccc153045d05e61fb87d706f905d60ce81b9044609b20b9c4851125056e23884a9087d053e23b8c38820b0f641f08b608057190437685d6804f04cc1284023807a116c176400989e213ac21f400789c6023c4e14003800a000c1074005854a112c002802b13c6001c2258005004600244f1802b054a0dfc18383a302ea070c0e4815a8047082c4ee4009889600144f1802b054a05ec004837f07460c1a004c44b000a00ac4f182a5000f07ec0044005800a041400d844b0046000c2018407013e106c0bc808f0e0d00160a7844b004600140cc81ab054a0f9c037827302e6009c0ee821b0a3a001c0c54105867a112c15281050882107219ec3e704f3052c0a4827282f3100c39541738896008c00281ab080605cc0a4806f0522075420d833d021a11043a7841c82e7008c22581ab192605cc036841b067a000c201887482e70f9c13982130296112c0118c93083a100c203801b013e100c20d833d0e9d053e152844b004606640048395074a100420286170b460e9c2038139020a2fb41334023889606ac1528401074e101c1ca8139020a041c011817902e608d40fd800904f2070c0a7444b84be09840d582a507ce1014200840702722ecc08889e30072087430b861304e617340378c4688830e9c10980bc82b726d44e989d502b627420a7c2a508020e9c2038395020a04e40838179046a00244fe89c5141a056c4fa4009829e0022003c223000d10760d582a508020e9c2038395020a04e4083803118f10e8e1d2840508020e5429385c70745082e10589de800b00145168a13055a289a20dc9bb137a0ab44dc441983aa09ca1d1c5a30c2d06ae0d58112800f0f9c1d2840508020e542e6800683570a940d5427984f228d21bfc3e70b9a0c1e1d2840508020e5430986150a52168a13cca2b054e28c210dc59b0a3e00220f8c221021a06da0ebc04d0092079a0ccc1991461067e03e802082ef023c4da40a3835a045201fc0e10c9d00a610d826e8007000c03d803f03ea00a4050c153036d00a601f81f50006067c050815304b2028c4f48a13135600a2051c0a302ee075a051c403080e028c4df80ad013e01244c8417783aa0adc0bb41d7857a27440ea81cf03ae00a44da89d304f227820bbc0a31389028613e819f007e07d4001815304b205dc05089e9014626da0bbc403080e074464881888143000c01486450cba00fc0fa825902a601ec5d682a5060e074c05080a5137227044e1851103e102860bb80a1137202b44c340a1814602844c643078316166c0f542799662011a002c00514220a9c507420b854e276a0edc163031500fe001807b007e06ae0828114833328ac1568a20829f101420085c70c290416200840700d7034c09c403f800601ec089402b93ba276415689da804f28bc50d82ad1451001e2d186128007001c059800280130f9c20284010c2a185c2ae85cc8007000c00381ed08de054c0ce81b9036e002450489970046270c0ad89fb02ee28f4223814f004e190a011c403080e3252004c403080e166c0048a071326008c64a89c08047166c0ad89f90046196c013c65303290026223814f0c861914329865d0012262c4c78027032a261a013c51903e20aa40f089908013100c2038c95088e053c322865d001214640f840238942100c20281df08e6141c284800903e1000e0ce80028013002405589bc80130a942008407055a02ac4da89bb020a04e2002c2a905562892001c46f000e01ac0f6815303720014321864b0ca61a0c00180b3004e00bc227819900460bf401580088047008c16a85130046100c200835106c625ec26689628047100c200835f069e0d6c4a740099652280c4c58a070a2607c415681871401000e002803d0662116c17482fd016600ac0014005829a00140a7400388b600f419882e90046127c17686430c92194c316819b0006002406d81aa804702cc011402b888e14442338c65029d009e5948a04801300f419882ed05d20dd4004802393160c1c5034009833600240634005889a111c227841b083211040118003000a009c015803f0336195c33281db139628e4112820b1445076e19882e90356169c51f8c83133106ae4c483071399066609e865f0cb6187c3298151029a053c00180270056110420c8447089a112c0cc81b1033600fe50289c714160cc41bf803e8333198451d406b800e07b42378153037e269c0db806b0a1231540d5865f0c3e05340cc814e83571014200840703e226cc15282ad0c2626944ce8263027101ae4d383a3074a0e9c1ca81ab029e01ac322865d03b60aa413489a883b7144c0f841ab880a1004223844d135e26c44d985990b8e183a0ccc44d1362111c4d7844f135a009c01589850cb2266a035c14f0c92))) (q (q (ReplayFast.packedGroup 6 0x309c138814b017206bc25381a309aa109c228818b032600cc4cf42bf83fe096415f8153033209a40db486b821a14242e082a506421634212822b175a0942147c5bb04e10a2e15d8175096a14242e0832110d62234145858d0b821424307825903fe0a3a446c2590b820b0c5dc8acc90d70f9c12c82bb02ea12d428485c106421634212886b050e20da435c5c10b1a183c550483783f20af21f3c0db05750a2e2118a9e82eb0964152811902ea04dc14583e70bf21ede0ff82c287cf036c152811902ea04dc14583e7017e219441b43e78c1a080c161428b854a04640ba813707ce1edc2fc82c1051621ea3dbc0bf01b60f9c3f182a5023205d409b87b710cb0a0411c8b9e906f1fd43dbc8fb040a24323abc399073608ea1f3c2a5023205d409b860d07cd11be2d5846e8cdb051411942bb8f6e0aea15ac2b515410aee12c82bb022219b415289b289cf054c11a42bb84b21d5c2c6866d0b820c84273842502220a9430782b7057609442dd8c2704e2052c1118b0f0426068c24981bf084e0204010821b911a086a3e8c45f0bbf00f458c4425884a177a336c66d0f6f04dc088466d84b219b43abc1f9187911be2378b568d3b0e541f6466d84b216342e084e70c1e10141b6832102220adc20f856b0aae1a7433646df82be078a34ec5bb184e01dc13883ed02960694166831f175e2682336c36d064219b2347c45908b60e1a212c42508661352336c5bb00ee09c44d2811489cf0a9408c850902ea04dc259c60d04b20f9a0d5c3b5077e254a0bac1c102ea059c1af81aa88db0bdc1884289864a142a0d5c84503560a2443442f187d609ba0d5c3f9108a1f441e180bf01b6035c1248865177a151c57e86cd106e080c273886b0ae2163c23b89bd1389059e1af81670fe60a04106875682cf070424681c102ea033406b81670356241430189b1045231120d5c249041a30c4140826d046e1ecc3d88c4082cf05d40e080d7019a036c07083c3017e0fe44ce8167040a23e4106828104da06ac11b42058b5615c41fc80e107860ffc1b48547177a05e43458afd0d1e12dc2598b770d2e1b3436f85d308da163c5a082770cde19b435c869d08fa0bc427241ab82921e8462041678786267448387b90f6e260410682810a8e09bc11b86270b7a16fc0b382050356015c02c843f032612444ad499d848609246218c3f11f11d5e136819d0fc117de323899c8bbf11642b6452182a622da254c2fb0695053e0a7858e82eb0d7c0ba89c10fe50b760ce81e482eb0d7c0ba89c104d70d6c46a417586be07040ba89c1115e24120bac35f03820c840ba826b0a86151c32389bf11f109ae19089bf04b21d5c3ac83f907860b744838c430b56164c3668b5903fa09ac2e142dd8bee26bc14385df13a62af42908399075212a422f830882eb090c1af81c1064226fc3ac8757040a125c14181750c8e2cf416e81150aae00244cac995058d09ae2588879185a054c1354175848605d411a815310f1193e32783491377026c0104175848617042c6887902a626ec0ba49d3850e2b9a4e8c21304e5273e0dc80869387270c0c949cd98d219224e5c05911b5272617a847489cf0a2c27349c7897a10fa4e2c21b02a6270e4468068858f0b1c138426b845a09ac0dc49c1864226fe12482810146092414089b8937b125c0a98c389377131c24940a3841a09b4051822c93730834136822d022a01be0378c08936f096415e45df850e177a4dac15318e126ce11a815304a126c630186a8935f17dc14382be935b15c448640f18246049403680f093571d6c3ae8020833f067c10749a984a6041a4cbc10904ee2c840624939827204420e0c1c106be24e21f1c3990bbd0c8e5ac8afd07f20ed42a3837906460f8a0e0c35f132e070448049a78e5626962dd836d080a0fb4257831f010e31a42828399183501de20285bb00ee09c220fc41f152107062e081c0934707fc15e43238646170a20fc3c7083d268627c8c1a932f265c48581c18492163414a828103812676020838693370514116499982662daa0c4c06502aa06224cbcc3106be24024cac649007600c40c94993820a17524c8c3990736157a363cbe70d8e0b9a4c7c5cd190208ba4c6c3cd16b51b8e39584010bd61b8a449c95116ee224a4c5c5b517912626070824504fe18845ab86e90dd618dc31f89879672029c08f498584fe2d1c1f08b5e929f029c15846e385322fd41cf85de8c4315c413f82b10c4219d41f086e2912709fc444c56307c22f5241cc95116ee04741f085628da30a44368447b878a11ea3ebc3c3048a165201fc3c3007d1b662f586d88db71b6c2e1472b853216ec577470f8ae22332385c0810d8f035c08b467180fa044a332c24b02a606221b7c2cb06de0eba330c37f07962d445c2465f8426039405e465d88ba136232dc3110616196622a8b188caf0a645a68bc518350f8e1b483f507c516462c883890b2d194e27b8c1482f30ed40bc464f812a2bda326c70b0e1e0082324c1a7033a021a20bc111019a105c089462d89ee2852172c2e51581187e25a88388bc30fe41688ac28b6f069c04345a78a86152a2cdc3970821152e1e280db152103c607880b7004114d62b88c6e8a670ee45fb421b84b2086a285c3b115fd0dae1b5853489db0f0c62c4295852a13b20a8c0f3111104f609e815087fb0ff42854529878a) (ReplayFast.packedGroup 6 0xb1e3008c5c807f01bc0708321007e26641638913112618cc4e58b38858f2624163833b8a8e23fa163c98907f203841e188dd127a23fa01fc06f048a03841908999041a0b1c19d85710c42224c0f686331672016401f889c86770a44136819d11790b1e10680e113120b1c2a3829104da067445842c7841a267c1fc83c306420a44163863515fa22c45db889e858f077405f899c840b116c0dc406f89a201ba0aec1150e561b720aac509079a163407f406f86c201ba07fc61115c901be4d283c3064203fc12182c702aa16d42dc8943126e23245df820d04fa09cc15d898f0d16150c62680bf00de04520aac243058e0f3407083c307fe0c844de836907ea055446588c9119a151c1028497017e04540fd833b05de0c2436287d10469055612182c7137a08342cb85710c52250424b81550a860664107415587ea0f3407083c307fe05540ae80bf00ae189a314c20d0642081405f803b822a00ec116459784860b1c4de83f5079a03841e18943128a151c24b8155017e189c02b89d482ab083411681550b2d0b1e1e6832101b2300c2a580db0bee12142a18557022a165c46588c9119a1cfc1fc84970c9207ec004852d096211bc13e82c68b2f270408a40ff934a18e42cb85b9128623242b880e107862efc106827d05761b2c319859301fe150c05f824b0461165e4d983f50b2e1c3c46583cd01c20ffc2a386288b2f0f344d983f506420834370859692bb02040f846e18ae20da407083c307fe18a42a1895d017e31d431986350c4a1a5c57e86d505de0dec370859492bb083408a86d3846600ee01d81f08c530da41e186288b2f0f341fa80e107860c844a189450a8e1b9405f86d30c6a189457e86d506f2165c16784770d82274a369c3c30202015c24b824b061a1b14116462992ba164c17786288c7326941e680e107860c8406c84850a96036c2fb8543022a271438785930d961b4c31c810100ae276415d827d11921cfc324827106260bd460e49d981c20f0c38785930da618e40808057079a250c24b89d596b6274e1a78932938b036c08a80d913830c844dfc20d03e30a440f8406f91920834116827302a601ba4dec9af118926ce46289b1849626be0af86d0923b0d6c48e49a586b6268645f820d041e267e1488c5a933b092c4dc499981b6045415fc3c518d20afa4c2c571130917b617983cd0bda2632228c45b08a20c224aec3c30b261b343698afd0c720de45ec810092a707bc4ae493f8b0e0a7c2f2493d85a20de434a862500b22ce21f3c245078615c413f83e6926b01f42ac464f85e6193a45ac1fb111b13dc29648898bea13cc20a8b0915c9208e10089bc8ccb17d42074141828219944118bd10fe51ffe2658ae28ccb050401987ff02320fe43f08665189e206c3f9886b8a8e083414a88250ae209fc5ab86e70dd22bf434f82b70b2602fc121851f82a608b20bcc1790041050601981190b1a050428f898b0e5624e41128ae319361aa228fc51f10f11cce13f89068a3f2f440a0c733120a147c39980330232163443c819d0e56184c09c8a7b0282011448348378e5621e23dbc0db0bed1cce28f82450066163439982950522184c1258aba8e67147c13e87330f3f083462d473384fe0a5445b4721846a11642494691808a22da28fc033118e2f44019851f118e090c08c893d041a0a5449f86c907f22d5c3738afd041e19940a98935045a02fc15b451f8066147c5e888c6897317a425c8b808d13159c2aa84fa8a3f00cc28f88c68ccb04e460945f78ad62a4228fc033127a0f0c190820d052a24fc2b8851f0b261b2c5bb820f16ae09f462d451f8a86151c49a80db0bee08ca268c72b041d011612280e107860ffc2b8827f0b56175415d86e90dd61b2c319863f0b262ce407f85470089129e2b284d10b99108e2b880e107860aec36586330b2603fc2a180bf07c6173215dc95116ee222215cc55905690ace1da886e806726640194175892608b42638174839f073c0c5424184b21eda019c1af04b200ca10ec5b5043a0ae41598c2b0d510876088821d057500ce0fc803308e20904152828315e209421f3c5930d9625445bb872117a900fe0af81530cca30e402b8477007d00ce01983e703ea22d21f3c033054a059c45a85090b1a30f4395860e87c70e1c323868f183109061208341826e304a02ac09b00a90afe1e28a9116a214a2120c0db04810aee2da8732856b0bdc1a04269828a05240db424180660c8408889bf120a090415c851e848315a420f4033835e00ca10dc5f9050e0f8c5ae41af84b206ba0f8c64904d906be09b8283106d05d613481b8806700cc1f385470f421e7c2a182bb02ea14242e082a50642163412c81f1035e096443288f883e3035c066842303fe06640a9824103e2068c253802109aa114410d424185860af4143860e835f04340d7417982d20902019c2bb07ce00cc09b8175096a0ad454f832107f205d428484b504b204dc05f85c1084607fc16182bd0bf209f42378b9f022601ec47f83b5177a05e434883df0d120ca41688be311b90ade1da8bbc856b05d406b8225026e16342e081130642142421284b5056e07fc2db82b504d90ade09b825908e10a2e12c883680670aec145810d07ce0a9401981af84a2054c5d64033857605d41f3828b10d6096408685090b820c842c6842303fe0afc30782b70b76)) (q (ReplayFast.packedGroup 6 0xc661ce83ec85730b5c59d831901b20ae406e452187b6102a276c085022512be2668085066d11ee1f9840a88df13d449f44438bea10521dfc38b0e450c3e13f8b7885cb102401942af8b0e0a942c6865684f70a4454c426b848a1fe20f6c2d103d9050612f84e68067050401981a5826a2daa019c1a5106e00ca0f6c3b507ea0de20f5c5f7175d06960198b430281018e0d283ec8067018c4838063028209ec019824301a60834290822c806700cc031895b02820c840f58443130107ae07583bf07ea0b441bc825315fa1b34257859280c700cc13580630486050419080d30077083401d41ab8522057c0fd81ea80c7050413d814101d60b9413f857100660c8403180d3049a0cec0d585930d9602ac41c40638ae218841c581ec806705041ea803300c60abc2a18b85120a151c47c42af80c6241c17280630e6600cc0a083d5120a0fe4237834f00ce2be430d88ee84f7150c0d6c0d30d19018e23d81408067050401983210b1a018c2a184ec80c7050419081ad076a018c15741ad84f606b41b0890080c716d4069806284f705040d6827b055f1a8447c427b85ca06b424b814100ce1ccc62185c107aa03e401983210b1a0dd413d824301a613b408a8b010fa2318a13dc3f506d20ffc43785930d961b3436a8afd0cfa0de415782cf05a609ec187866f05de18ac34b80e3018906b60a080d3035912be2b7855e835b16d40a0832100c70454075824d041a2c04139822d00c606b42db42e58066050425780d305ca231a276c0d3022a000c35085b507aa1aa457186170a46132c011830d0612018c1ce86dc895f00cc1ad891889270f54033825f02a62fec24982351122318223dc0d305c9110e06983cb0cc231a408a433b8796198435e810685cb03ac03382531601081607589a8828300cc0a0806f007e0b941b0820485cb00fc037835b0b7216d416387d8840b2f443fa419997a21faa037c199007e01bc39587e48333110c01f806f0332209c2c6882d0c2209fc36187f9081e207c190880708f20b4414882e4833301bc01f8199048626bc3fc419980de00fc102882d11120662178c1530b2d0816221806f007e08140cc881f076a09fc2b8832109ee0d6c4038aed011220e4365859508ee1f9445a84c70bd9081601f806f0e021c0c19080db1332036408a8649067606661a7881882bb010410282e880df110c01f806f02ba06642a382f106c22072178c5470642199441082f1079a125c36085ed08b622d20ccc58d033201bc1e68ae50c2200fc14a872b0fa907b6585859283330574221806f007e19940cc81ed05e30d3c257881483db1f9c19487fa833301bc332815d08860f341fc803f06420bc40f6824308f615c431386e70dd22bf434f86290c6a163c0cc84ec8c6b0ed441187f083330b3c1bc8199041a1fc20ccc58f08ee17b422f81988c5312bc3ef447b879a1fec10684970d8217b4362845f045d07b61fc81ed0c4e11ec37486ed09621a7c33e868683db0f3441083b50fce07b415886770cf22bf434f83790c6a16420f6c3cd03da125c0a9819d0d8222d401181b685e309f413f87fb0ca6083417844af876a18a20d2c5bb00ee09c4257831e82bb057403783cd090a036401f84010a96036c2fb8557022a0d3c37e87ef034a1f720aec5a700de1b0c2c680d906da1004190864f0c22036c2dd815c8c9f01bc22183f90c9e11ec258849711691a1e2c882b108ee07b4446464f80de00fc4448705079a12143f3819d067518e618983ec8c6b0b3c276c4770d8101be221803f00de13b41ad88030c52202439587d88c53151c1fc847b0c4e1b9c57e832506f1189e13f8b568bc308340cc4597840206fa23dc27f08dd110e01f820f033a1fa4211c29116fd0cee06c865309ee0fac4e8864e80df0c844cc403f86c200fc0378665052a0996395887a80df00fc190806f0b7609e420083a309721b8a037c361007e0a54190899900de055412285bb07860c8414c82650bca15bc48588d70bc223ea132c505128d05562fa80a78532099203dc3c5152100fe0378321007e01ec0aa8361014d07c61e682f3061505562da824501c215c413f83e71126108c2a186cb0c6617343eb8b3903ba11dc02b80bf061a008c08a40a7807e01ec2dc862680f700fc0aa803f05fa01bc12280e100f615c413f862113120f9c4c2889304f61b2c319866f0fae2ce435c8443014e11f408f846715b501ee037803f00f607c419d820d052209b40ce88b10a8e22f20f8c06f007e01ec07083c303e202fc0ee863515fa313447f88b106530a443cf41f180de00fc2c683cd00f60c8408a81f111021d8c486876500fa02040fb8649065211ec1098153046511ee01082b500be196a194c7d1065209cc2de856d08b20f7e0ac81b88653084c58782b5061107c608a820d0da616344ae87d111720a440f8826f006216f4194830c86770cec4894329891215b215ac2cb165501ee12280e1079a0c84242854b08f6036c2fb85430aae0b3c08a807b056a244c4408763121a0fe40ce81f70012165c31a86250d0e2d6436a859108ee14b425885c307be0ca22cbc7631672015c24b81530326307410f82f5160d0ad606c89be834b01f410680ef0ab2008415a8589087e0694583403f86c201bc12280e1007e1884449863301662ce201fc03f0b6a165c163862797a224322cbcbd11101) (q (ReplayFast.packedGroup 6 0x2ddc2e981fd09c2188c30d87f08c470eec23d86a70d3e1a945ac83f30a8e170c5f9858e8c371bcc37a82af06a61fba177c1cb0266062417788af08120a9428481671362186a140c2810492036c051c0a31371186e07085710a120eec1ff88e90e921d1c23d85ab16f2123435186a704fa23845bb869f03fa174c27080db1816096420f85430ad6163c23b899485df0adc17745e98c062dd2177c1cb081204cc15281890a12059c4d882ef01b6321c59d85cf86c621c21b4c49706110bbe07085710a120ffc177848d06d216e61b188d286d31d443a982ab06a623b2177c0e10ae20eec1ff88fd06d22b44351869705de0d4c60b88f48b6f069c5c94595862a0d1a0a7c15f029e08da157c36d08060c5427782ae891b0eec23d86a70d3e1a9457e86a30a8e12322b9c403178d123617f858e8397062445781ca856f062430184c90b9e2dcc15b808502660a942b482508397072c2048133054a06242848167136223ac0e589b1091a0eec23d86a515fa15cc0c4859516760d8c46e45958ec61d9447f850b059e0d4c47b84bb88060c542778ae1098a12ec144459180ae11dc186457387e60eec05f80db177a23fa246c9b11226072e246818982660d9c0e5857305061024152816711ca16340c4821d8c1e30820c4c2830b6a08741378271042608540d481a703f20624232c36311ad06263ad875d186606240b1843f15b2159c0ab82d908c906260c4819100be26aa0a7c5430446053a1c0cb3b070202fc5e143958b6a15a45dd839508f115ce0e5858d081230c46144469812a26ea17fc3f307760da45de850b0d2e00b4222846905fe11f416a86810d6d072e2dd828704e2072c2b9836d181601dc4d341cb850e309c10a85bb04f210142b9836d08f20fb42b582cd039515ce09982a50e56094224fcc8710fd072e18b81ca88f30db460580db165a0e1a077c0cd01dd109606d838685cb0c5460a42e1880613bc14442b787d60cda157c2e10c710aae18a84ef08060bcc19c8289098a0b645704289887e0c4c5ce426b85f20eba113c29116c508262d785e916e5072e5d785f6838f116c58c41c1838224920a6ca93029a2a2a0e1c38316a22a420cdcad90b99032e065865e832f00cc400419585322e8c1cc86d882f30a9c1558a7e828711cc54a40c784861652037c45b08b22e22023cb5716aa165a022c3b516cd00965b580251362050c1358047008a0a940378113018e204404287e4818f0f0c4498b90808f011413f85d1054a16343098a99018e2a2c0e181cb0392071c53d8aa314ce29e424f808b008e1ac40cd40c78b1a01142e882a50c26031c12f8a93029b0ab454b414381c21fe2063c025008a26c40a185d1054a09fc2c68613153221fc0a9819d14ee29ec5938b33018d050e1f387f8818f065c0ca849f14ce078455140c1910e0cd2022c045081200944d880c1006625dc08980851179011601280450182244a061c0310b6d03062dd8299004a09c40ce887e808b0a942c680451686184c126820d0d9209ea022c025054a1634157861308f220b2012c2a50b1a05e401285d10c4e184c3758b870b7203040228b6b0fe5011631386eb170e16e43aa804481832dac31386eb170e16e41068a8d028601146098c4f10360fdc43587e0804b2dac012817901821fcc1228c130c5623e2060c0c1077611ec3528afd07e6009460982e50fe103061dd847b0d4e18dc1228b6f17a502d62c9854710ed0096060814d048a0f0c0708509041a030c23d86a70d3e18dc5e98101004a082454680b50c5e199c33486230ce6031c2a3850b0b22164c22283030ae611f2061c24502f2163406186510f6a304c019898112e61a4437280bf190d060e3198b3881870a94061414d818205e410682090ca22a3441283bb07e611ec3528afd029a142c15b802d030508260bc82a50b1a030e30985bb08dd0306061858d054a05e430c8209044e151c55280c102f208243f983670fe9089e60986348413163415281790c32194423c882506ce20a20a6cc131041030e2c682a502f2186430d8547154a109414487ed018309143728a9301860304113821f14ee2a340a686430cc60822212c58d054a05e430c8651051211e440942898b1a0a940bc86190c360dd42a38aa5084a2a8414480328c37163415281790c32186c3148c1311c118a62c682a502f2186430d862906ba00ca314cc1311f5186e3288c13104211e61228c0e82f32dac0bc4183816a082458e80c482f305e431386e90c6e060c12280e116de31d20c1c17908f2060c26d8113010a1f7a0c1c17908f21024609818288f3189c3738afd07ee0b965b782b6830700cc406417985ca060c208839b0732136c20a85f508f209140bc862b11fd05e6122862b041a1eac3d4811102260a4406680d700fe05e223cc113010a1f9a0bac15302e9060e1728be3054a163430d84db0c222d740c182451526092c31488fe830720a4404847903de2a7454587fb0306264230dcc130c36091414a862b0c6b044c04288768c370a5408980850fa90b9630d82e51026091426d896b0c572dbc37246298a8e2ecc552431f80e20c7a30dc2e5052a186c12287ec8c371fb46098111017e1b94470429f83de0ac211fc15f0b0e0a7c11f45f789f6306a290c3bb04fe15c40708893020a1a8c2908adc8b730eec23d459787ee0ada16bc2d706fd) (ReplayFast.packedGroup 6 0x72e050833b014204cc01d835307c60e140e582f104fe16ac1c68ad108f60e2c1c483b90baa1bac31f811f01120f6a1c6c27f0b561a8c4a88b770bae0e34270811f0112165443a43e390fa0f860698c8685570e14062c91306a603143518ad10f4a1e9c4bc82ab06c6255a062c95116ee232c062827f023b047408f83e107190f6e453831507b505be0b7823c87b7229c60288968397230c39f87410556072a19dc0d3190e2202178c085099a0bc2191c29918350c6624a85a485df25445bb85d70bb20f8420d42d384fe19d433d863d16ee2e1c628838c856f2e6407e40a18142046420482a50271046e319863712a21a9c08d421d80ae1b3a0e0caf5039a0b92050c0a10232102409c872b04a216ec14382710352309c10a8279080a0c1c06d81c108f215ac15b41fd970e18fc08dcc6707b62f52050c0a10232102409c85ff0b6a0464204813918be30c401d83671211028608c84090272046c0fe838503f20944042819d014107f614184090439046e4d88119081204e401d811a83d716fc274807083bb038408f411b83fa0a0c08d81dd09ee037a0eec1fd0506046c63e81dd01be0fac58184ef05960c4c262833308aa14b20eec1fd0506046c0cfc07101bd046e3048c4881bf0d4c479407188060c5418c8b02808711740a984d8807701c40b3806b0086077400185b500760a5413c83a309720d7c1b388e48077034c01d817501a60d7c4708ad10d4625445bb88eb04fe158c1f0811b04be037c1b182ef119d05d606d856907c62b8a083c45d0469031e244817480e3059c26881dd01a6010c01d816700d6077435088c5008623040698115019616d413c80030746031c038810711822314063827900ba067a063cad10d4e1a7c38783bb020e0f54063407191821a840018071020f0d5c45f407187aa196c1ce8071056901ae08381670812046403541c1873212140f54175890210fa083c1190812059c09c8043020e05d40e082d3052a1cac1ae887a85a72d0c3958872838307041af803b11d107061dd847b0d462ddc31381c100760eec23d86a316ee189c1ae890c838300ec47541758812070401d835d1181041e08c840902ce04e402182d3020e2d0c083858d0812195c395839909ca21fc43988770a662b4c43841078076041c1dd832311d20fc4205887f0d46315c489819d03ee2ddc2c6827f0bb220e4270825f011205d40f443238776163423d86a316ee189c47f88eb0a6623742498880820f0f2c19180eb049a041c033833a86470c8c1af88e886470eec23d86a316ee189c1af88ea85a70b4c0b384d085a7059c0218119081204e4225803b023210240b3813900860b4a01dc24d00750b4e1dd84bf0d4a2bf407c83ff1182232c23b85a9118a142c2cb854705a60c8c4cb8b4a88ef1c3c1dd820f15de09f45bc88cc818f00f4018830b061a2fec23b80c688970f2c22584e58b76045414c89cd04e1112e1dd844b097f11ec20583f11251112e1e5811518d226fc353869f0b1a1024309867f0aae150c2b5844b07761c3c2c9858f048611dc2228009041e07dc297449f849a034c24f81ad041a1b5a1fdc3fb0459127e1068b7c808726c402142e3849a03bc1bf82e3059203541e58c0b041a01fc64781450042016c102448d82d21b42222c14b13350f660698114865f052c336428181a6321c10741dd82ce102408c813881c703840ee4043823210240b381390086038a0c4c31506320d2a071c58d01a6045400180e30b6a021413c83a3041e0624140832f0b9a144426784bf07b10cbe2c680d3022a000c07185b5010a09e41d1820f03120a042aa8567065e0fb418b83d9975e0bfa197c39f05ff0a6415bc2790bed0a061b3890c831310242e8827f0c2e172c1978b2f073a28cc58f820881c7034c08a8085041e038c440858d00060622123c1ef10f506262dd840903120fb418a820986ce0d4c4784189873e195a071c3bb0ae209fc5bc80b586ce242a021c1190812059c09c8189016a13242da85cd0a8609e410486a101a600140658115190e0e8c03f80830042220413f80430776038c568887681c715c428486a30d4a1a9c4a88b7710722bf434f85630bb20224047808b0b1e0f841ec85ad09c2119c272811b0d7e038c2ca88ed0e961d341bc837d005a18720c4c167016a0464204813909920eec35088c507de2b443528afd15c6150c1bc82cf15c20d4c46140b5823210240b38139016a034c64385710ade16342048657110102d605a81190812059c09c80d3093d0316044808f0cd623d205ac3bb08f61a9c34f86a316ee046420481670272034c0c480cb022a000c643807f0106091c3138281016a0c8415b80e3018a21da177c067160103161dd847b0d4e1a7c3528afd07e62ef42858547005a163c06284450c621a1418082d4856f090c284832107fe12343a887530b72008403380e916010a061b6837f065a0fb42dd8880848f059c08c84090272062406983bb08f61a9c34f86a515fa1a8c1f98281118a2ef42858547005a164c2c782470a120c841ff82fe85032cec0e5c363117d06260b38409023203e409c416788120a9409981890a12059c0e582ef056e1fb41408c3110210a0620482a502ce1fb42b883bb07e611ec5bc86a504fa2bf412482810146203405f8bbc856f0adc099818903960bbc4d8857107761fe423d85ab0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd4070811f0c821bb407e88e5007e175448485a90bfa15f42bc85cb15ae2f7a07ec09300d6242c14688c9014224241f3887b0a8612e2068c90101260e6420840c580d6242c244887a8127040c353869f01a2031442380ff120201ac485875b0eba0d7c04940d1851a232407e890901a21fd407f806b1216185c4d68bdb0711040e07f890100d6242c568836311f6300c46b40d1818a2b5442340938412024c47240c981a2032404b40fd81fe2404035890b0aba098459a8464818b01ac48580c5020623ec07e890d0b5e2ea207ec0ff1202040c47d81170fea0a34464852101fa242208bc06b0d42242a081c0c501fe2404080890900d6040c485410180760402062c0ff120201ac48580c5121a179c484803b022e23ec080c1010221045e01d8c1282030a344648ad10d4e18dc05f80e3022d031607f8901051a2324035890b0ba209fc30b80fd0fea031447d8ad10d460474177808909c20f5c2ae80d304c62dac57182350b4601c4640817b02e2079a07ec28d119209fc07f8901023203e41de80e102360b4c1c288fb15a20fbc35186a5023a2bf40808243043a02fc07e421d851a24e2080c901023603841de828d1192253c08040ff881201ac48580ff0aba242410e87f5026a034c20e84eb108e00cc472808510f508763ad875d05fe099410e884681e300e414b80f084cb01ac48580ff0aba24242a1828d11921d6c3ae826485ff01ac48580ff0aba24242a1828d11921d6c3ae812d108e09961f3890d0b5e17ac19d85dc82bb03841228620822f034c3fa40ff80d6242c146875b0eba1aa40d285fd0fea242407f8847007e239425c887a81ff04b410e406b851a232408b8481121201ac0968135108e1fd407f88fb0716136207fc06b04ca1d741e2854b0f6e03fc2ab85bb05fd01ae132828d0902242422c8243022e1704480861909a201ac1dd86a7108e1a7c60089ad10f601142c988fb0a86036c6058387033a07cc643864701020572132c4811212116412183990ade099448084d107761a9c34f80450b262f7447d42658732099407fc481051a170407f448184c2116622c887a81fb03f41be80590a862cd446b445982a6045c2e0819d03e606dc0dc810d010a020403e8235045a11641098c8d1356075c6174117822e1d6c3ae821d8902044208bc11709da21ea08bc84711ca13a4480828d11921344352887b0d4e18dc57e83f90b820094484875b0eba304c13081530e1623ec10e8117045a01f4109802106ae235c0f9805f185d087613080bf01a61fd4070821c89d30a3446485c1108e009448484e5879e104210ec3bd06fa0d5c1bd80fd0a86235c167821c89b3099448644d188f62b441af8363077a23ec47288d705ae1fd2146c283051a211c1458137120201c41af88e4851b1d743ad828d0256048c2688bb50e1621ea268c28d02560494036869a82630a140984335810a0cd2267c5bb053609c2264c1290241131601d80328313100c0c444c384c213fa25fc14b029209d2105c20b0ecd0c7e18f83ec89770a4c5b844b989a62b8a098c13109710e5606b839502250b06142812b058112e6088869b095f035c1ca42bd851a04ac15e449f87762ff2249c1350049122614b8af08903035c0898297072911be0968b5c85430a84237447980e22daa151c2a317c911de035802488e717ec081446f81e60b8219bc5b502262cbc18b40938b5e15cc18a839d06e60dc41a1834509f2026404984cf0042020c19b4179879e130a0a1c14308e605e4547445d8d1e0e1c5488331078e2212225c4550bbd106e29b853d04650cee344833a87830f045d5441986420dd416886c714a10ffe300841487f7035c040811487e30c6c1a543e38506268a1edc5130a1e2ac21dcc315095d0e5608680f0871f16ec56f8b8a871b04ac609438b8a8e0f9a1c4c3c3048a164a19dc5af0bd6172218bc5b50b950c3e0fb80090a550b8e0968be285c304b409142818b7617720f5c3cf0be22d720cfc3fb0461047613f8b7712a204720bac39502e9066e1d88c4a81bf0fcc27840b584fe138c17740a18b6a09e41cf83a50afa15e41f683a315b20c5c0cf4071816a01c420283a30b6a09e414c80a104de14042da8689042a066a050c405074616d413c829904e217940d485810b0a2ebc56c8bca80e302d45e88071016a16d413c80a1026600ec06f8bc10412100c2b983a306e2140c27e854d0335037e2da82790812037c201857307460dc40f586170b96140c56c41eb862a16d413c84c903d612ec2e6845f05c1067e2a685cc80e302d4050819f173616d45e080710411067e05a803b17a216d40cf4257883209ba062c0d50ab502d605a8295016a0a0401d80a10266031412b857b055714141914281816a0d4c395887484af102430c85bb06a6095c1f088aa84af15cc1cf8b4c818b02d45eb80b50b7600ec237872b10f902d6050803b0266031405a80a101a6321c0e5c367117102d61a981cb04ae2e6c05a4257881218545cd8281070a09fc2d5825707622b4418786a30ade0e3c4a88b77023e175c04484e10556100c18a8189069616fc16582f907ae034c131844517061682155c3e110e9095e1f0887683970b8c1f140c586a6095c0e580a1026600ec3e187c112fa0abc24f80c484af02840e5813317360aaa0e5c0a1039603ac171857f04ae157a171c2e3093d) (ReplayFast.packedGroup 6 0x220a1fec26119090f6611a85c70e410e8e12287d4838f00dc0e34393888e11ac23e438787261a721bbc36306ce252a1b7c36d07d90cf61b08367129107b62a381ec866b0fdc19a4249805e0922012c5c1004901d61f48074829f092c0a74335876a2b0a113c589044d08462de82108493113c536813c848f00f4011833118da223a10ec3771571048e20383ed0742048a0f5caa30a1a2a820bbcba5075a2e2a047c1f31369007e23b87b2800f054c4484005800e0e1c0028353048d00160d2801f03d61024019801f023207ac2c683070b7610e42178005026e09242c58401043a0f341c38335084e04dc16482cd086a12cc27684d70665001e002801f023207ac2c6838708720074213801b000e05dc3bb8771060e104c2dd856d0ede151c04f808f14d618441b483510ecd05de0038005003e04640f58177004a00cc3c9813907fa0f620bbc007000a007c0f580330926007c08c83070b7607ac2c6841308020e1c21c842f02ee0ca42c5821d079a05ec19ac3510ef905ee16482cd066905de002801f03d61ce4378873d07161cb2003c005003e07ac003820f021e1ce2003c1eb0b1a0014204801f02320e1c00e801b0076027c0478a670e56184a002c01f023207ac1c3801d0036001c002836f02f61dc41d1803b013e05da0bdc6030bd2059c39484c513c60e8a0b3c5b51859001e003801f02320e1c00e801b013e05dc1d14007867a059c2da8007060e1eb2003c435085e141c0b380070b8207ac1c3817b09c61ee4200848082f705ec25c433785221d620bdc58d02f60e8a0b3c01f007607aa003c01f03d6059c0038435085e0edc28383ff066e04dc3dc43ff826e1eb219bc3ff070d001e21a842f076e141c00f811903d60e1c00e801b0c0a0e8c0b387b90f5a027c003401f803e0cda1c1c5470a69007e00f8383025a12ee1cd84108707007c0968b8f003d08ae5c4822b0705116622c878087ff138c25c41eb87fe07ac00fc013003e007400d8707065219321ffc3ff066e11fc1c384bb0992181c1aa877289930cdc23f83cf15c912ee23f860b066d0ffe264847f066e12ec1c3835507fe19440ca87be8993132413f833708fe12ec0f58387003a006c04f808f052229a430383290e6913261aa8386897711fc19b83870026007c00e801b17e20d544d5448187461f1219bc481048f1d64194873083d712040f5847f09761d620f5c12d090211fc12381eb066d091e2e883cf048e0e1c21a842f167e132428485070026006c5f1806909c6294c37a80590e891326575806a8973290c1d142818af617bc140448186a60e1a23fc9b10ec111de2a387a088cb1e8c2a387bc88b3151c3c644438e2e00cc3c9441d8a8e1dba11fc243047d104e1e2848486d30b2416583cd06d10ffe2f886070f7d0ff60428730866f1ee43b280f3066d0e962bd85ef0bc50e462dd830788020c1a19bc57f066d0e3e122857100890e1e4d8874e800b00141d1436f88020e8a049c3bb01250cde20083cf06dd091e2bf840701e60dba078c4c7138d031609880c5025a10042da83a30226044413c80f082f304b46088b5c818b031409b8387018a0cdc0988135048e102438f871b00d618041c7817910f90e3e0198b7510e5091e1078509071e1f54123836502ba21c444085eb081d0e3e5f7887c870f0cdc417433b826a1f1a062c131066e0ffc062836500d50b6e188830d05b60ad219bcbd102610c660f7815c832b15fc12a819485ff02fc071423b8b06086411d42d382022db20cac3cf0c0e0c62098c9b110fd039e07384c8818b06945f181951132110c5f1889f032a22643ec8131041e0b4c44d82450786105420884db0c020e6c44b889d018a009413e82e110650b4e5f1819515d622620cacbe30fb204c410781ef05a620cc0ca889f02ba139444d419597c60b4c4198131041e07ac44d819500490bbe5d2829b075a0e3c09242d397c62d9443842c78a9215141c8413197c604c2124c24910c904c63928727058e04c441942c78c16226c2598899058e227420a85f9113e044405f83fd1826225a163c4090c16226c01988950802104c3028393066d0a360a38145031509962be847f0b4906a60d48274843b006c00f80f706dd082645c82af115905ee20084050c2d05c601e82e90c8e2c6208fc037111d046e2da82c6822f132c18b410f8b8211da083c8eb06522292081c1f3036d040613f82ee81ff2cdc0348031021d03f606a84ea81a30ed4062c5470ae22f82049c547111501ae04980d10af6242403581a5120203144238117020223ea035c0d101260e64035890b01fe211c07e812d174503f604980d10af6242414688c912021fd412283c30b021614035890b0b5e15bc1cc875b0eba2eec47d8ad10d4e1a7c2c9854301fa173207fc09301a215ec484806b121603fc480810102ea23ea07fc09301a216042c2806b121616bc3ad875d0bd6172c07ecad710f5034648680930ade0ea41cf806b12160a34464875b0eba0314423827f01a203f4484857d0af20e1447d8ad10d462ddc08e899301121fd41a988f10d5615740698263087e041c57140fd851a232406881010a4223ec08b87f481a30344044890101260ea404788f1142e2394035890b073e1aac3ad875d006624242fe857d0a9a1aa2068c901051a232413f80930ade0e941cf806b12161d6c3ae80d1026a)) (q (ReplayFast.packedGroup 6 0x93c4d7404f807e12fc07a8245027e0314027838b05be02fc0888137825a12ea07ac13f018a013c1ba858d0b8207140d286f10dde04dc019862704fe1f6c373804701a2063c05f82430746020c03f820d01de00840cf858301e904de378804f018a04dc3e38111099e0e520e2c03f027e06943f34137825a0cea01fc1c5052a04fc10d85f500d604fc12d882f027e04dc13b803f0436089c20685bb04f20c1c14c855f04de0a3c2648215034e21cc1b282db10e10a0e155887484ef04fc10d85f1052a21f2113c13f026e083c10d85f104b60a54062887d004a20ba10dc13f169a0e6457241c5852a04fc0d287d4826f04fc09b821a824f0a0c14540299866318c09381d1038a00a2104c261091e30d209fc9b110f102761308b9505960272071c2bb0c66038a04ec261013903ce06d811501de03cc212832f059200f414e40f38ad603cc149820d16fe09bc1138ba7000a04fa0d4c1a70351013e027825880f7189c1f386e90a8618dc17f807a809f013c25d8135825a136a027c04f0682083a027c277018a00941e28409090a00cc09a82850e76041c3f380e1048a2204027889f06a20d94104404f870215bc0274285878a12142dd84b9053209e42af85110f6e10fa13bc0c50c4e1ba431b86eb0c7e09dc012813513621f5213bc27f01c2261c0ae425b825a0bba12cc9b110ed04ae0958285072a0442120c3d707fa1412103c519040d08de1ed8ab70a322b22110c221155a143455742218a2a143c55942078a26145c56341678b6631ca003c167000d080e1bb833d12b20d6c4b641c3810204340e141f5810224d2003c329000d063e57e8beb0b2d001e12c8007026e0f8a003c00703ea080c0c7806b06c2238a101c00703ea07fe1b3806a83eb18241da418f810a07d4141819d031e316a0e7c0850205063e110811482670d7c1b188ce800f04cc48180070266073c48780db0fee0ef423d86a516b20fcc12c81ff02a630b40ce85a90ac504ce1018133046e073a099c3bb0e56073c12c82a50266213442585710b5611ec35186a50d4e2ddc5ac869f1062036c1f987090e1a0eec6438841083e150c0c785c30b1e09dc24e84b708ce19bc26f851f040e0daa099c72b007604ca11bc8450066238c0428c0a840709640fa82bc839f096411b8153011e040c086872082670964120860f040611c2003c13316d207d4069813304b2096c161815308c2001c0e7446d80be11b205cc235017208ba1dac2590ae50e0e1da83828b1321a44b88033130516162b885ab0a8e1b6c022457d80e213b22bcc3bd01c2167463342b7877a038415b8c668a23155c2884573850631ea2b1c2350d6606e2110c221036d156e2b08234899f09f405f8046898b052c2148145087615b411743df8a3a0f7c004417782ee156c267426b83ee13120c8c43d032105ce201826a813b0f940b985a2812f027400280968abf16fc61141e186a624820e4c1c903c214b22a5c2610ac2167a282c57b09e21544282418f87e6063a193c16313910ae60b1818c81ff298455a83271555013e20082b88097152c415400f8096013c579400d801a006c07f400d81fe003c0068019009204822adc1d9024915362a3822a84eb0a6413a41238b760a6c0bb812300ea04922a5c81100661f4a1fbcbb107110df61da854707ee0df22a4c0ab0162291225dc9b1105d02be0578a5c85c304b425d82e08a8b04b45a984108a83166c1a4453d92360d6c493453780fa04346354501869e0d7c49740c38362030a165c4451705005616582cd0a01003e00a800e8a570d844b9450b80961aea19ec3650679056e2d8845302b504865da812088d731dc223c10d057d095612a8c0c82d305a4285439385fa0ba209fc14906250006223846b07261ad435b8b170c8a04fc0008ace86ef0d7c1bb450b81de0082031c5bb00c5065e0cb87ca89e700c408a428189e60a02283c733118d065e0cb880489fb1f343e782d10f9512fe4d888808567150c05f82b28967058c0f242db986630dc16d44ab936201aa1fec56107f90646165819087cb16f4259407587ca01d21cacc7d0729106617e8418856b09143e442118b12084211ec2b5062108461d48583095506a65da84be8323109c21c84fc82cb0b2c166819081eb03d40b2823c82d70844368816b041a1b4414881470351141628884f189e20c8a25fc297097e220a135c5730b7e0c4c5ca826a80df0db40378b148a030d1400244ff8496178227cc4f9045d13f600482cd1166001227dc329116d13e65e7822c8207054c0ce810289170a5c577437d8d260df2100c2010915063e57d847a802300640088069031d13c6282800509f513be34c80990041122e263848b0a61046e2e0811a88c30f640dc41a9862606a421f445787d617221a5c45708c2168a0c8c34b000900a60c88029031913a604e81e8846f09641f1411b82360312051c291049e03bc11b80a30b6e2dfa115c9b111c10106020822a89b316d413941e580120792268c2cb059a0d0c00244c9842609ba004c4f7000a0022262c4cb18e107e60fc8287136d12e62808585064508de1068169046d12ce10a854084eb16ec13a449387ee16ac12285710a8e171402243a3874621f214ec0f3053a220a240c29b184d11f623e80ab0166292223eca4d0152299210bc2170a8111de03784d48883110400243ff852e) (q (ReplayFast.packedGroup 6 0x22005c57b09e100260058009004e00b401382a3001600ac3ea402d8e7a1cec3f380e7019213aa013c02d004e00ae2c3800b00560d4c1558b430fb900b6016887d105e002c015803b16d61f52016c0270af6002c2dd8279005a09043e3402d805615ec1a9802d08f22f5c15588a106ba22a2016c2ab0fb9009e00580090fce009c004802b15a20d7c1b18259114a0b5c44f40278012002c3f380d3022200ac004883d004e09643528afd00161f9c01d88bb1102098c1eb802b07620fbc06980eb041a08142bf816f09f1009e004802b004e304a005c9b10015009e01d802c801700ac013800b02622f340ff400b804e002c107802b007e20bc087887d0af60d4c141403f8056009c01f83a503fd00fe00580270056083c07c83a310fa0a6c24083bd08f61a9c34f871b0e3e08542e0802b0812195c25c855f073215bc21f80450f6e0962014c14b029209d2013c0091101002e0058c25004e00fc1db8028807f002c004873d025620f2014c0290261009e005802b0012009c45d883d04ba0b0430481ca804f17cc14381771075002e15280f9001200ac0058251007601c4013802d870a22ea013c36d080a0a1c03180770556302c043839918d1002e5b7800b026200a401583bd08f61a9c31b83f300122f4c15b824303f222ec013805700560ef423d86a515fa0fcc004837b0d5e0b3c2a186cf00b2227a014c02b022202fc0498026801700241db88808013002412c802b070a002c014803b00e20d7c45140298012009e6098258801700ac005800904b20e1441d83bb005204c423d86a70d3e1a945ac849f04fa16ac1f9857101b6009c59d8647106a150c41785c30c3e07ec0a740278016009c01540298016002412c802b1806009e1b188328017002412c800b01fa03cc3ea400b8016002412c8385007d002e0048259071a083c06d802b077a09140798175026211ec353869f1876150c32385ce801300240058b65004e1c7c10d402780120442005c00b00520024013820f00561f1c56886a7105e1a7c0168131071e20ec1278291009d00b60148bd1105d00a6014802b07620fbc013820f08161a8c16984e1001200b42d58131022202fc35785430d5217ec5e885a900560474044806b016a0d7443a818910e500b60148261008600b4004811100560fbc1d885430052102c3528afd017e034c1bd87d5059e0adc02b86cf00b221c2021c02d0a86009c107827f00560ec41f7840b0d462ddc2ea856f00520b4c270811d01120594021404f8472050a021c24f041a08bc148816b0eae0d2a016c02b07620fbc20586a515fa00245b7819a805300ac013820f001600a43ea852110f900a65e88027041e00ac13f80090ba21024309827a80172dac004c00917a200a2004c00b005206b4004400b805604c4004802901d604a41d883ef08161a9457e83750a86066c05f800b041a09345cd883b033e127c13e823a801700ac1d883ef08161a9457e83790b562d642e18449058a066c0168027041e00a4351803b04fe0b4c08e80df16f2138424e80890116023408485770aea0594005813b0e6e01c40514029801204a401583b107de102c3518b77004e083c014804f008604c42d585d7105e21c4270811d06a6022450a88748087013c00480d3004e083c094802b07620fbc20586a3105e21c401d82d300e204741a9887d09c2022443a82630aba11cc1798ae3046a0fc432e402984fe20ba004c9b10faa26c401585cf005626c401384090272002435785430e3e1c6c01480d7019a010c130809d1669010e01583b107de102c3528afd06f60b3c013820f0d4e18dc34f887d074615c43eb859101f500a601583b107de102c050887d0ae2010c13e8028814300ac1d883ef08161a9457e800906f60b3c35785430e3e1c6c13086cf04622cd40328213013b0eb41ff40098056009c38f871b0ba2102405f80a10ade15c443e8261009e21c459a83d3093215742a885610b4a185414b855f00120272050c0bf00560ec41f7840b008609f42e780298abe1c7c38d86a70d3e1a8c5bb8027041e0dd4050887d071e0e2409885430b6a0454571826f04e2132401182150352019401440a18abe098405081311062138404e80c582ae156a04ec49907a602745ca8326814309842da855d08e609c459a8ae3046a02846404043880e00ac013820f07620fbc20586a316ee17542ec8b790b5a04c40278871018a15742398261166a2b8c11a839f01422c4c02140c58e321c7401583b107de102c356867d0d4e1a7c43e83a30fae0e2414f8467058d013e1b1802a804f0dd41528027024d00ae09f802b035e083a015c04f005600fe4d8887c805704fc01f8137005603140d28bf10fc60d543ee86ef0de20f3c13f8401031e0c5460f81c50abe070425883330c7600f403f802106e607740b982890756140c58141dd834a0b641b287d88383157c18a81a50fc61bbc378840106ca1f6417982e50382140c55484510511071614887d4831f06943f183610fb5031609f8bf103de06943f1402b81ea04fc0e2802b06ca21c2015c0f5027e031401f85ab026e07145f8818f04fe00ac1b08872838b2fc4035402b95ea0b9404484e1005607720c7c06b06aa21d209bc13f026e04fc02781c5031d086e14b8394838b0a5c170418f89ca20ea076c0ed012e049201fc03f1102013c01f88bb01eb) (ReplayFast.packedGroup 6 0x180403b81a10a8a01641ad879a80b300e4098835b06a225a2006c13502f217d4300800b00ee02fc0968aeb034202bc1d9800d0a8e165c34a8afd0c4a1b340978059098a090c61d83bf07821c1202cc0bf01ce09f4023835b020d003605782e3001604b4069800d00b2002c0668077007204b457581a10a8a04c41ad879680b3002c069812d15d6068402c835112cd041603e8076815f04b40d08c1306b608aa02cc34d102e016420c4099825a2bac0d0809905c614f204cc00b017e04b45758077015e170404c8375020a011c16f827d0486131407341058342041449582a111810416171800b00ee00e404c812d024607d4168807d03e61de449980fb0242033408241f385c606840058077007202641ba82e7025a17d444481a503e6003452c41f5923e222448a412385c604b40d0834d0246247a04cc00b00ee0b8c0d0813504561db448b834d125a1514036809901ad02be0bc82e30342180405741f3922a01643fe41f1885a10840fd84b283bb10ec2b68232815f247449440a5815e02940ee8a4a815f02a405741ed966e13cc03440d781ae03340104007819a035c00341dd81661522004c20d0011029605580a5148d02be05980ae839f13dc27441cb86c212aa04ec3c9013a2a420e2c2070441070e23a808683830114081413f808a056c31d4009827e0022038c071001106fe2538008800b001400441bd838600220ddc3df001104ae095800883731ffc00441038206002208bc117001106de27f8008836b122c00441b3840200220d8c26b001106be1fd8008835b139c00440f181e200220d4c4ed001103e607c800883470b7400441a185e200220cfcc5b001106764c5800883372bc40044191898200220c7c1b5001106260d9800882f706c40044081810200220bbc1a1001101f603e800882a7054c0044175897a00220b9c1f7001105be266800882d706fc0044169898e00220acc1590011059e0db800882cb068c004415b89a6002209dc13b0011055e0a5814501a6098c116414f97a201aa0a1c097024105062448008827f054c125822c800b00140fa413b800a059a09bc00508d104c600283dc8257001429b4129800a056a093c00502d104860028120821300141084105800a13ba051c005014503fe0028b9481fb001444140f1800a03c207dc005176903e6002830e818f001406340f3800a0aba073c005095d037e002841681bb00142ac40c9800a16ca05ac0051705028600280dc813b00142a7408f800a2eba046c0050625022e0028b06810f001421f4021800a0082042c19d001101ce00283a707420144586802080e3001413280f0807f013c01f834f06a625b2027c35506c20d9c4b1403f92f60d7c4b2402d89960022015cc530011007e2be8008803b05240a5827d04d9006e1348008802b06e400440138ce20022005c12d0221001e002814900e500162208005011a001c209803e800f01c40c8800505920dfc009801b001612141e380690736104c0468057027200541f980070e221d9c37b80590e8229542bc823f0c25001e02b800505920dfc2098007011a005409c8485078e00940434007801611fa002c005003a001c00f840f0882002c22c8788803b001401683650109001600f800707a2004c00d840f00d2109c217802d0016126c0028439088215b41648acb14b62b14181878503de00240f98ab8800f00b400282a50882002c3088391003d0016220800500ae1dda002c057000a002c20e8774800b001401580070116015c3b540078642001c00e8057011d00762138441086a135400f80050592004c166801d03e22ba42f684d1039a07640278181139d023e3b383590ee5001e00f800b000a222426884e1011e001c30687750ede1dec3b3865516aa07b2003c08f064210e40058427088215b41648435158a0c9456684dd000e082a047c369003f00141668057003e0234047876b06ae1d9c329844100ae023c3bb800b0eea1dbc2a3808d0ed610e4213856d086a135430c8b970ee5023e002802b011a002c22080570872109c2b682c9086a135430c808f010a1e5456283251599023e00580570882186421384390ada024c04781ef1571023e049800b00ae110430c8427011a10d426a808f013a12d40f78ab4813b002c2a68798811f0234005844100ae10e4213856d059210d43d3879d005a135430c87bd03de023c049c1f30011023e10e80ff021a2a2a046c02d011710d421384410116113200fc01f089a11040168427003e10d4045c17b09ad007e00a81910f26002c3d78441003e1ecc02b8439084e15b421a87ad09aa18645cb40858882002c23287ba80ef04b408940158016110c3d7400b801602140388005002a0a043dc4015810a01dc005805700e20bb43c180150026006c034877100b2064438b813904fe0cdc527408597e201c2005c07105da015c00583630ecd002e03b800b010a01c41768191010f0d8c389400b801601c417683630f1d021613f81fd020a1bac2eb84e109a101de00a800500e22fc437f800907720d7c37d407180c6109c21a80090882073c26a4063811e002202bc0070011002e2138439087a002a021c72b0011005600483e1002a010c268404f83760022022c0850011010e0e681d9000a13dc0698435084e054c0a081b90aba135201fc7b306be1e72016c005005713dc2684027837a)))) (q (q (ReplayFast.packedGroup 6 0xe60338002803b12e4042801c804b3054001401f82a6064a00ec17302a603c400a4003808626c400188dc8017015c09c81128007002c0018b6b033201cc005801d029e0224001800b022202fc00f80db003a06a41b0894d1692080a00fc08d00150076044811b0071002e00e80f5015e002c00e800302220334089840101121d0c03581ef035203640b0809300c608244eb8b14803b015c00580030ba202bc3088c77136201cc46c8003022202fc00e8089004a011c429400b8112002c02c80f5000602bc0d4807700d60d74467401d8112007c0418089001600744af408381120694403801d12be254c0ae808310b100763c5801d11b5020e00181130f16020a001c003014602be044801f8022007a051c0e70111000e02b80c7000601cc09c4003815e031c051850900ae06bc5f7800304c2024c0a980630206270c0868045091e08d458a8599143d031e0d2801e81470224060801e803b038c12786d1003a028a057c089003e02bc060c011095502be02b8073003e06bc0d284090ba21424057819706aa01140bc80c1027e1842057c08900e607bc4d888d90112057441f408980ae2682041c297018d002e03b800b06ce12aa00fc9b1003d01e624a826102a6048a00fc07700e620fc00f813280e70a5c63e8297036a067c1f58213035e01e4041403980162f3423980888017002c2c68043028200e2005c0af00e6002c2c6804300720a5c0b98085039d01ce2c680430072236c5d38072815f163408c8043007302bc02b80f3011201dc01d810f04fe00e4309827b11b500e601d801f0226044401c864909b208940dc40f380ee216c1af801f020d02365e8883e811301dc4b0808d10ae0d4c0bc80f30d460474080808909c206ac46c40f38f0e2b441af895501e62532046c78700c605a404640d981020362071c24f0846123408a81a701ad036e13f80e2815f26c441f400b801601ce039807793622352039c35302f1002e06d8135001605e4122885300e6010c42d407380220e0c27188548017002c0578ba111a5002e0058077007204b40a8874300e504d60d288030f96002c09680bf008e20240a887ea81b7036c0d281350f95036e02b824507860f142c685c102f2036c0c1861108de216c42a84e317ba14d20c1c1350022216a06dc4010b760dbc06d81150a520444196844682f326c4468414b8a7e14e4119413180fa04be0b281668123062c0e9801480f301f4048816500f1023614b8085011a06d205bc057016e0d7c0f0412b80ae09fc09584fb0a0d04ae13f827d0256043c4d8819b122504ae13f89b1122103065728315078a030202dc0cb00b5049e02b8610824b076400a40fb873e03ea091c173032504860ef8a78822f004c0508110820b0f9404340fd8aa6159404340fb873a0dc40e140b78a02248a041c0fb01f901fe09b84a9004101ce03980b7174901ce2dd829b174a01cc092401d810601fc00e40f982960772073c1ef0955038625684a100290376130844480b7016c01040d980fa0082068c0d30e41031e073800a812f03745a28020811b025c04640c585221b7a056c0450379025e21881f080e30984062404d852231f4046826f0abe0864043404b829614ec0434041810204aa00ec147024d004608d8041002200740bc804b032a212a025c01d008205e4008884b003a0f44020817900221f4c43682450ae20684430804d10ce0fd406c404180220074207817907a20684204804117e2012c4d889cb121e038413f82bb0305010600e8116802300741e8840f00820f3c24a854b098609842a8801100e203e2020c01d081e010404b81a106b601ea026c01d0342103c4cc40418b82007420783d103421024020803313622664090822a808300740bc840f02e60684042804107a202140db8245136226640d782e7009a0aa406881e4809b2aac41f884105a20792020c3d1154e010452b80ad14c611ac5f38abf03ca124c27e40418ae216ac0f68049009a078c13e8291056a2d7a00ec085034a1024020812f00661804006801d0846212a00ec409008204bc019800d036e06ec0978409008200cc00681e5025e00742d38104803b04bc0dd8041081200cc006827d003a079406d82710b7a157c13681a102220454206808100fa06f409182130262031c648823c83cb108c42141bb80820fe40978571081200cc00681b7048a0cd41928584836f108c3e4412f884604ba0a1c17302be07c40f280f102b20052097c607035e010409780970ebe04c41a788f2826318b4329813707d62742097c35b0081048e63e819f010a05cc10a81bb03d104162b883f716ad036600482b3036d01060d2800d034203640d080410456180408289b1024323a41c587ec820b0684303807a8083181c0d0804100f726c447340418082322409a86010c0e0684204807b10c2012c2d383e680f704d40d0807b01b326c4420407b8082036464483c5034201ec37c80db092e11b408a807d004203bc3f64041810a0f140d0804101b60afc0b98166813326c4424409797e201664d888d8801b01dc005800d025a2bac17180590f0e00e406681050285016604b800d026a05e42fa80570132002c03b803905c602bc3bf8058815f002c05f804717422372023c04706fa0a9c16f4097801a05e4300800b00ee00e4171878b00b3033404b8544801b00340bc800b019a) (ReplayFast.packedGroup 6 0x8c0b2807d007e003c025803d008a2c62007c1530046052403e80371916047c58c812301f6040402280c302de003c2008ae5005e142c01a400f8246014403b84050bb60caa002c01300fa054c01f8131002a00e4007804500aa320c07380f9024611dc0bd81e703ae027c00280f0801f005401b8153026201f401f801b008e00840078c83072600c2007c01b02a605ac03e80c302de002c361802f001d00e600a80d5022a01f402a8038802b004c00a404b82a605ac0258166802b01f40a9803f031a021400a816702d2015407c8119177611da025c17b03aa0292009c153002600f401b816703a20292009c013022a054c098814702c2035a009c07d00aa012c0868012809701f40228b1902a6051c01f817102c6012a03ec45b08aa048a030c1710229002e072800a80470054011816680ab00f409940538ad204e2001c10b000501462978237095500c607b805f02c200c2023c0cf022900be07f808f024d00ae25581cb06ce1e4200fc25f0072007a00cc0050955004605d800d015e004457288630066038a001c0f50005005e0d0812680270204022814b0056004c00c8016805700bc0a580450956072c1b38791012a011c0f7818702fa2a14537850f0a2a09245448a871506116c0738c8c802700bc0a58001002605140a4802b00520572023c0450102052c017801700fa11f4023811900ce014405e8117013e008c0e480ec80a3019c018824702da04940914047808a02040a5802f002e01f425581cb06ce0d5404a896303de02f40238067150a091c28a8a86808f05fc537824902222a0c0508658802f005c07b805f08fa014c018811909560d9c1aa81cb026e258a018c00300ce063407c86c4805f052c022802f0062046402f84ab039611f41b3835500a2014c02a8962806300bc0a58045023212ac0e583670f22004a017c153051a052c022819300be03640188a7314ea29bc5388519055a12ac05b80b9017a0ce40ad8015005600ba018c19300be0a340a5808100fa011400080310956072c1b38355049202544b181ef017a2a0c073810111c6025c03b4031851a064c02f80d9006205ec0488122806302e40228015005605d4017cc13019a1c840e380f3020a02d2000c41501522a2c05980ab016229545338a5f006201140178a9d00c20544255818f036614bc53b804700020482017ca8b016629540c08187190629dc0a68a9b027a113c017864b0d06044c16a81190395044e1ad83630129001e0038166815304bc08981eb1542145454e818514aa02a40e68a668227062408940478726011a0b4c0150662059a0aec2610105056e0a4805f002505662dd85b50105054603085310955053e08c84aa829702ec2084123838a14b42554105820a048a057c5f5015d04fe08e80e70005025e2c38405012d01761b1805c81cb035408a40bf81ca02fa03cc079095504e622f811e826b2f342554133808a0e4a097c1730955048e07a811c81bf02f41a240138026037a08fc2fd05d5000e1888002823b0c24001411b8616000a08cc4970005019603280028217121c00141098922000a082c48300050406182800280bb017400140f9878e000a07bc2f7000503d617a800281e70f4c00140ef844a03ba078c057182503be042827281d31264001405b82e6054c097805a81cf00dc07382e917f216d40df40e781ce00dc6018b190ace2b8a073c1c71806047a03fc36106aa259c405810710ba0574051403f82ee00fa037c49502e60a34042806302a601fc0ba81db00dd038e00285f50c0e25fa06dc3d50005015617d805480ff05640b4801480df02d407f810480c32a2c28c8a9c807f018400a8433086e10ac078806f0802100c01f406f82ce0204098842b086e10cc00a80f1094a128c1c38061032203841f6806f073a0dcc06c807f03ae0e1c32d894680c301140b3405b80c2016a063c6a915c600b403640c3808a056c0b540bf81d2036202fc05f000502f6179800281770f3400140af881e000a056c0ef01b100160428153000a05cc00a405780ae04e2051c0571241026e02b88c0812b015c491408d80ae1da2045c0571261022602b884e8107015c309407780ae1852036c0570c2d01ae02b885080d3015c49d405980ae231a025c557010d001602580050a46146c5bd8415010a14940b3810d005a026c3618ae517e20e6c02c80d904260102025c0050a46146c5bd8095013605140c7803581ae0452002c0830a4e00140a98076800b00d4293804b00da042c002840d0222026c06b4005806a00340d2851d00d20d0c1f48527031e042c025817b02d21004208810d00d610b4002841b075e014407b80bb011500160028109075d01ae0c782b901e101a601a8527031e042c02582f901e20cfc1ce839708020fb4208810d0295012e01a898d0a3a149c1a483470a820bec17c83eb02160ea41d58397031e05a40ba860701e202b408680d907b2085c114804b017900d601a803100d6147404481a500d1022601a806b0a3a05a40ba81a10186063c50a85ed182a136c1f5810d08ba022402582728113149c0ed821f04ad01ae0358035806a020e0b9872e806b05a40d085270a3a006c0418035034a01a450a85ed182a012418e80a1022901a60348c0705f60d22041c52700ef02140b3406b83121cba033c30d00050166214814501f1011e54e83011535)) (q (ReplayFast.packedGroup 5 0x3c0c28181007e021c2aa81c100060004003810d00160d9405d813f001e061c0d640078382000c0088365001602ec09f800f0302017c0c2800702290046001800100160d94007805f00ca04b40d28bef001a037c18e8021019a07040018365001602ec09f80010216042409681a517de003406f831b010e003c0c385550359003e00181c106ca002c05d813f0002042409681a517de003400a801101be0c6c04980a5021a0204225800f00c1004600181c106ca002c0a980bb027e0004084810b019204b40d28bef001a10040088025002e024c0704017973a021a008c00303820d94005801500ea0012006c1c100060d541b080a303de01fa005c003038200ac027800106ca003400880db001500460e080bd027e114c0088555021604ea008c4570b9204a4012400d800607041b2804f017a0032000c00303820d94000814b009e02f4021801b001b005c07980e9027d002e0a08056800701cc006800b008e004400185c1003e006412f815301a2018a008c01100720072008c1c10196034c00187b10b122fa403c80d900a5002e021800d00160044014802d06be0704087807a805b00b4006402986be0044005802f04fe00c400e81c10006020c014827b11d100c60e08039173623a2017c1c1020d002e005802d8196055c069811501b202fc069805d04cd002e005801d038221841ab801e8017026406980090016070442088430a66007a005c00306fe0f2c3db800b003d007609a8003018e00f4111819c8023000c0088059000600445cd802e80330dfc33f845f001500461af81c1011a00ec04d400d808e00740018057001a020c000400d8006015c01683170006056402280ef0221000e008834f038200d408380c1013600441a880bb025e0034001815f029e01340c6846300cd0036006812f010a0312006c00d0032012404f8165084500460e0800d00321024018808910ba0d6c008403180620064019808b0182014401b40338382006420480330146030401a8106806f00dc4bf404784c2012a01dc085052203ac129823b008d007e097814f003d00be017806a805307044ba803b10c10076014801c805f070404a803300d10076017801d0b020c8a008c011095500ae284802a80a7016c255405181c612aa025c06f0955007600e84aa801b00342554047828612aa022c1b9095500b601684aa807b06c4255403988e612aa01bc0a7095500d60aa84aa80632fc4255402f89ea12aa011c509024d006e2848076802f142403640158176046a005c05500150016049800480270e1458c400f8d86003c02980170725003e085811901fa049a002c01303460a5c009800502a6) (q (ReplayFast.packedGroup 3 0x7bc00d800b12de238c5ab86ed0cfa002415880d3048a203a005c00303820d841b3836501e603a412a88e2800b2e9c42f4001800200140868102800b000c1b280bb15ca001c01180010016045400181c106ca03a405d800108020d541b0808100e200342158005017a03dc05688de800b07040018365023a2c6404e8004801b0704040800d07560e7405e80f501ee010418f853f010d00360e080130239002e00181c106ca10a40a28149086e00ac59280bb004e2b9408680dd0045001e0e0800300020d941b0800b025a06945f78107001a02f4003808d0df21c5418c8796800f000c0e0800b06ca02ec09f810b0212) (ReplayFast.packedGroup 1 0x43000607041b38361000e0004027801b0016238c00481c1012a04ac0024009800607041b3836100020254295800712e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19373 : (runProg 6 (evenMask 217) (s19373,get4 s19373 0) p19373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h40 h64 h78 h84 h87 h90 h93 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s19373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5021,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1240 84),Z6412,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u109 (R u107 Z2409 107) 109),Z3304⟩,⟨⟨(R u78 Z290 78),(R (R Z5453 u22 22) u27 27),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1599 93),(R Z7335 u16 16),(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2660,Z3633⟩,⟨⟨(R Z590 u16 16),(R Z5698 u27 27),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u40 Z1849 40),(R u87 Z2831 87),Z4114⟩,⟨⟨(R u84 Z1031 84),Z5856,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R Z2202 u110 110),(R u107 Z3037 107),Z4600⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1341 90),(R Z6492 u64 64),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2506 113),Z3325⟩,⟨⟨(R u8 Z354 8),(R Z5481 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1617,(R (R Z7394 u16 16) u64 64),Z1617,Z1617⟩,(R u113 Z2708 113),Z3756⟩,⟨⟨(R Z772 u77 77),Z5761,(R Z772 u77 77),(R Z772 u77 77)⟩,Z1943,Z2873,(R Z4330 u22 22)⟩,⟨⟨(R u87 Z1072 87),Z6056,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2234 107),Z3101,Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5250 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1412,Z6696,Z1412,Z1412⟩,Z2522,Z3467⟩,⟨⟨Z463,(R Z5664 u27 27),Z463,Z463⟩,⟨(R Z1674 u94 94),(R Z7802 u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,Z2769,Z3823⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5784,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2038,Z2942,(R Z4476 u27 27)⟩,⟨⟨(R u87 Z1175 87),Z6152,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u43 Z2251 43),Z3158,Z4722⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5290,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z6981 u64 64),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,(R u113 Z2557 113),Z3548⟩,⟨⟨(R u43 Z519 43),(R Z5681 u27 27),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1774,Z2787,Z3878⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5815,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,(R u40 (R u8 Z2065 8) 40),(R u90 Z2987 90),(R Z4504 u27 27)⟩,⟨⟨(R u87 Z1194 87),(R Z6284 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2311 45),Z3261,(R Z4961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5028,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z6440,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,Z2435,Z3308⟩,⟨⟨Z300,(R Z5467 u22 22),Z300,Z300⟩,⟨(R u87 Z1603 87),(R Z7340 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2666,Z3675⟩,⟨⟨(R u45 Z631 45),(R Z5702 u27 27),(R u45 Z631 45),(R u45 Z631 45)⟩,(R Z1884 u104 104),Z2840,(R Z4205 u27 27)⟩,⟨⟨(R u84 Z1036 84),Z5964,(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u43 Z2213 43),(R u107 Z3045 107),Z4612⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5053,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1349 90),Z6560,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u113 Z2510 113),Z3413⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z5490 u22 22),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1627,Z7663,Z1627,Z1627⟩,(R u113 Z2718 113),Z3762⟩,⟨⟨(R u78 Z804 78),Z5766,(R u78 Z804 78),(R u78 Z804 78)⟩,Z1968,Z2884,(R Z4340 u22 22)⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z6070,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u107 Z2238 107),Z3105,Z4690⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5255 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1440 90),(R Z6732 u16 16),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u49 Z2528 49),Z3493⟩,⟨⟨(R u78 Z486 78),(R Z5668 u27 27),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7847 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2774,Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5791,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2047 u104 104),Z2960,(R Z4484 u27 27)⟩,⟨⟨(R u87 Z1182 87),Z6188,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u107 Z2271 107),(R (R Z3207 u94 94) u110 110),(R Z4925 u27 27)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5305,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1503 93),(R Z7151 u64 64),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 Z2578 49),Z3561⟩,⟨⟨(R u107 Z547 107),(R Z5685 u27 27),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1780,Z2816,Z3883⟩,⟨⟨(R u87 Z979 87),Z5821,(R u87 Z979 87),(R u87 Z979 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u90 Z2991 90),Z4558⟩,⟨⟨(R u87 Z1198 87),Z6304,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u109 Z2322 109),Z3292,(R Z4992 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5034,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1284 90),(R Z6460 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R (R Z2483 u104 104) u110 110),Z3312⟩,⟨⟨(R u87 Z340 87),(R Z5471 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z7354 u16 16),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R u84 Z2670 84),Z3712⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R Z5706 u27 27),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,(R Z1888 u104 104),Z2847,Z4216⟩,⟨⟨(R u84 Z1040 84),Z6000,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u43 Z2225 43),(R Z3074 u64 64),Z4630⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5212 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z6600 u64 64) u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u113 Z2514 113),Z3420⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5498 u22 22),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7681 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2734,Z3769⟩,⟨⟨Z813,Z5771,Z813,Z813⟩,Z1988,(R Z2892 u104 104),(R Z4352 u22 22)⟩,⟨⟨Z1131,Z6096,Z1131,Z1131⟩,(R u43 Z2243 43),(R u109 Z3137 109),Z4702⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5272,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1446,(R Z6772 u16 16),Z1446,Z1446⟩,(R u113 Z2549 113),Z3500⟩,⟨⟨(R u78 Z496 78),(R Z5673 u27 27),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1742,Z2778,Z3861⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5798,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R u40 (R u8 Z2056 8) 40),(R u90 Z2976 90),(R Z4490 u27 27)⟩,⟨⟨(R u87 Z1186 87),(R Z6236 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2275 107),Z3211,Z4932⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5445 u22 22) u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R Z7297 u16 16),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,(R u113 Z2602 113),Z3602⟩,⟨⟨(R u107 Z556 107),(R Z5689 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u43 Z1789 43),(R u87 Z2820 87),(R Z4064 u22 22)⟩,⟨⟨(R u84 Z1019 84),Z5830,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 (R u107 Z2140 107) 109),(R u43 Z3005 43),Z4572⟩,⟨⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z6336,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R u45 Z2331 45),Z3296,(R Z4996 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5040,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),Z6480,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2491 49),Z3316⟩,⟨⟨Z344,(R Z5477 u22 22),Z344,Z344⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z7376 u16 16) u64 64),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u84 Z2674 84),Z3718⟩,⟨⟨Z724,Z5756,Z724,Z724⟩,(R u109 Z1925 109),(R u40 Z2859 40),(R (R Z4321 u22 22) u27 27)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6024,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2229 107),Z3089,Z4640⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5218 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1408,Z6648,Z1408,Z1408⟩,(R u113 Z2518 113),Z3437⟩,⟨⟨(R u65 Z440 65),(R Z5505 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1670,(R Z7687 u64 64),Z1670,Z1670⟩,Z2762,Z3795⟩,⟨⟨(R Z828 u72 72),Z5779,(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z1995 u104 104) u110 110),(R u113 Z2924 113),(R Z4364 u22 22)⟩,⟨⟨(R Z1143 u94 94),Z6124,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2247 43),(R u109 Z3145 109),Z4708⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5283,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z6868 u64 64),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,(R u113 Z2553 113),Z3522⟩,⟨⟨(R u78 Z503 78),(R Z5677 u27 27),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1769,Z2783,Z3868⟩,⟨⟨(R u90 Z927 90),Z5807,(R u90 Z927 90),(R u90 Z927 90)⟩,(R u40 Z2061 40),Z2983,(R Z4496 u27 27)⟩,⟨⟨(R u87 Z1190 87),(R Z6248 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2300 45),(R Z3236 u64 64),(R Z4957 u22 22)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z5449 u22 22) u27 27),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R Z7319 u16 16) u64 64),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,Z2645,Z3616⟩,⟨⟨Z565,(R Z5693 u27 27),Z565,Z565⟩,(R u107 Z1827 107),Z2827,Z4090⟩,⟨⟨(R u84 Z1027 84),Z5841,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2176,(R u107 Z3028 107),Z4586⟩,⟨⟨(R u87 (R u84 Z1232 84) 87),Z6384,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R u45 Z2337 45),Z3300,(R Z5000 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5023,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1242,(R Z6416 u94 94),Z1242,Z1242⟩,(R u109 (R u107 Z2419 107) 109),Z3305⟩,⟨⟨(R u78 Z291 78),(R Z5464 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z7336 u16 16),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,Z2662,Z3639⟩,⟨⟨(R Z591 u16 16),(R Z5699 u27 27),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1853,(R u87 Z2832 87),Z4116⟩,⟨⟨(R u84 Z1033 84),Z5866,(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R Z2203 u110 110),(R u107 Z3041 107),Z4604⟩⟩,⟨⟨⟨Z35,Z5049,Z35,Z35⟩,⟨(R u90 Z1342 90),Z6508,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2507 113),Z3326⟩,⟨⟨(R u8 Z356 8),(R Z5485 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1618 87),(R (R Z7396 u16 16) u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2712 113),Z3758⟩,⟨⟨(R Z773 u77 77),Z5763,(R Z773 u77 77),(R Z773 u77 77)⟩,Z1949,Z2877,(R Z4332 u22 22)⟩,⟨⟨(R u93 Z1076 93),Z6060,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u107 Z2235 107),Z3102,Z4680⟩⟩,⟨⟨⟨Z88,(R Z5252 u27 27),Z88,Z88⟩,⟨Z1413,(R Z6708 u64 64),Z1413,Z1413⟩,(R u49 Z2524 49),Z3488⟩,⟨⟨Z474,(R Z5665 u27 27),Z474,Z474⟩,⟨(R Z1677 u94 94),(R Z7811 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,Z2771,Z3830⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5785,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2043 u104 104),Z2946,(R Z4478 u27 27)⟩,⟨⟨(R u87 Z1176 87),Z6160,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u43 Z2252 43),(R Z3179 u64 64),Z4724⟩⟩,⟨⟨⟨Z182,Z5297,Z182,Z182⟩,⟨(R u90 Z1455 90),(R (R Z7008 u64 64) u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u113 Z2558 113),Z3553⟩,⟨⟨(R u43 Z525 43),(R Z5682 u27 27),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1775,Z2795,Z3880⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5818,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,(R u40 (R u8 Z2067 8) 40),(R u90 Z2988 90),(R Z4510 u27 27)⟩,⟨⟨(R u87 Z1195 87),(R (R Z6292 u16 16) u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u45 Z2312 45),Z3262,(R Z4962 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5029,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1279 u26 26) u29 29),Z6444,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R (R Z2458 u16 16) u64 64),Z3309⟩,⟨⟨(R u8 Z302 8),(R Z5468 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1605,(R (R Z7342 u16 16) u64 64),Z1605,Z1605⟩,(R u84 Z2667 84),Z3707⟩,⟨⟨(R u45 Z633 45),(R Z5703 u27 27),(R u45 Z633 45),(R u45 Z633 45)⟩,(R Z1885 u104 104),Z2841,(R Z4206 u27 27)⟩,⟨⟨(R u84 Z1037 84),Z5980,(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u43 Z2214 43),Z3047,Z4614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1353 90),(R Z6568 u64 64),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2511 113),Z3415⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5491 u22 22),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1630,(R Z7672 u64 64),Z1630,Z1630⟩,(R u113 Z2719 113),Z3763⟩,⟨⟨(R u78 Z806 78),Z5767,(R u78 Z806 78),(R u78 Z806 78)⟩,Z1975,Z2888,(R Z4344 u22 22)⟩,⟨⟨Z1124,Z6072,Z1124,Z1124⟩,(R u107 Z2239 107),(R u45 Z3108 45),Z4692⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5256 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6736,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,(R u49 Z2529 49),Z3495⟩,⟨⟨(R u90 Z488 90),(R Z5670 u27 27),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7848 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2775,Z3858⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5792,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2048,(R Z2968 u26 26),(R Z4485 u27 27)⟩,⟨⟨(R u87 Z1183 87),Z6208,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 Z2272 107),(R (R Z3208 u94 94) u110 110),Z4928⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5306,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1510 93),(R Z7172 u64 64),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u49 Z2579 49),Z3582⟩,⟨⟨(R u107 Z548 107),(R Z5686 u27 27),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1781,(R u87 Z2817 87),Z3885⟩,⟨⟨(R u87 Z980 87),Z5827,(R u87 Z980 87),(R u87 Z980 87)⟩,(R u45 (R u43 Z2114 43) 45),(R u90 Z2992 90),Z4560⟩,⟨⟨(R u87 Z1199 87),Z6312,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 Z2325 109),Z3293,(R Z4993 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5035,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z6464,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R Z2484 u110 110),Z3313⟩,⟨⟨Z341,(R Z5472 u22 22),Z341,Z341⟩,⟨(R u93 Z1610 93),(R (R Z7361 u16 16) u64 64),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2671,Z3713⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R Z5707 u27 27),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,(R Z1889 u104 104),(R u40 Z2850 40),Z4220⟩,⟨⟨(R u84 Z1041 84),Z6012,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u107 Z2226 107),(R Z3075 u64 64),Z4632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5213 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6626 u64 64),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u113 Z2515 113),Z3432⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z5499 u22 22),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1657,Z7682,Z1657,Z1657⟩,Z2742,Z3773⟩,⟨⟨(R u78 Z815 78),Z5773,(R u78 Z815 78),(R u78 Z815 78)⟩,(R (R Z1990 u104 104) u110 110),(R u49 Z2902 49),(R Z4354 u22 22)⟩,⟨⟨Z1137,(R Z6100 u64 64),Z1137,Z1137⟩,(R u43 Z2244 43),(R u109 Z3139 109),Z4704⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5279,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1447 84),(R Z6776 u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2550 113),Z3517⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z5674 u27 27),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,Z1749,Z2780,Z3863⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5802,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,(R u40 (R u8 Z2058 8) 40),Z2978,(R Z4492 u27 27)⟩,⟨⟨(R u87 Z1187 87),(R Z6240 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2276 107),(R Z3232 u64 64),Z4935⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5446 u22 22) u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R Z7298 u16 16) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,(R u113 Z2614 113),Z3613⟩,⟨⟨(R u107 Z557 107),(R Z5690 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u107 Z1815 107),Z2821,(R Z4074 u27 27)⟩,⟨⟨(R u84 Z1021 84),Z5831,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u109 (R u107 Z2141 107) 109),(R u43 Z3007 43),Z4576⟩,⟨⟨(R u87 (R u84 Z1228 84) 87),Z6340,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u45 Z2332 45),Z3297,(R Z4997 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1335 90),Z6484,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u49 Z2492 49),Z3317⟩,⟨⟨(R u87 Z345 87),(R Z5478 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u93 Z1614 93),(R (R Z7382 u16 16) u64 64),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2675,Z3719⟩,⟨⟨(R Z747 u16 16),Z5758,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z1930 109),Z2867,(R (R Z4322 u22 22) u27 27)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z6036,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u107 Z2230 107),Z3096,Z4642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5219 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1409,Z6676,Z1409,Z1409⟩,(R u113 Z2519 113),Z3439⟩,⟨⟨(R u65 Z446 65),(R Z5507 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1671,(R Z7747 u64 64),Z1671,Z1671⟩,Z2763,Z3800⟩,⟨⟨Z830,Z5780,Z830,Z830⟩,(R u40 Z2003 40),(R u113 Z2928 113),(R Z4366 u22 22)⟩,⟨⟨(R Z1145 u94 94),Z6132,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u43 Z2248 43),(R u109 (R u93 Z3147 93) 109),Z4712⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5284,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1451 90),(R Z6883 u64 64),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u113 Z2554 113),Z3545⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5678 u27 27),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1770,Z2784,Z3874⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5810,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u40 (R u8 Z2062 8) 40),Z2984,(R Z4498 u27 27)⟩,⟨⟨(R u87 Z1191 87),(R Z6256 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2301 45),Z3241,(R Z4958 u22 22)⟩⟩,⟨⟨⟨Z247,(R (R Z5450 u22 22) u27 27),Z247,Z247⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z7331 u16 16) u64 64),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,(R Z2650 u20 20),Z3618⟩,⟨⟨(R Z586 u16 16),(R Z5694 u27 27),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u107 Z1828 107),(R u87 Z2828 87),Z4092⟩,⟨⟨(R u84 Z1028 84),Z5843,(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2177,(R u107 Z3031 107),Z4588⟩,⟨⟨(R u87 (R u84 Z1234 84) 87),Z6392,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3301,(R Z5001 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5026,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1245 84),Z6424,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u109 (R u107 Z2420 107) 109),Z3306⟩,⟨⟨(R u78 Z293 78),(R Z5465 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1601 93),(R Z7338 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u84 Z2663 84),Z3641⟩,⟨⟨Z608,(R Z5700 u27 27),Z608,Z608⟩,Z1878,(R u87 Z2833 87),Z4118⟩,⟨⟨(R u84 Z1034 84),Z5956,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R Z2204 u110 110),(R u107 Z3042 107),Z4608⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5050,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1343 90),(R Z6536 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u113 Z2508 113),Z3339⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z5487 u22 22),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1625,(R (R Z7397 u16 16) u64 64),Z1625,Z1625⟩,(R u113 Z2713 113),Z3759⟩,⟨⟨(R Z774 u77 77),Z5764,(R Z774 u77 77),(R Z774 u77 77)⟩,(R u40 Z1955 40),Z2879,(R Z4334 u22 22)⟩,⟨⟨(R u93 Z1077 93),Z6064,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u107 Z2236 107),Z3103,Z4686⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5253 u27 27),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1432,Z6713,Z1432,Z1432⟩,(R u49 Z2525 49),Z3489⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5666 u27 27),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7832 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2772,Z3833⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5788,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2044 u104 104),Z2949,(R Z4480 u27 27)⟩,⟨⟨(R u87 Z1177 87),(R Z6168 u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 Z2269 107),(R Z3181 u64 64),Z4732⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5298,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1457 84),(R Z7056 u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,Z2574,Z3557⟩,⟨⟨(R u107 Z542 107),(R Z5683 u27 27),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1778,(R Z2810 u23 23),Z3881⟩,⟨⟨(R u84 Z970 84),Z5819,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u40 (R u8 Z2068 8) 40),Z2989,(R Z4512 u27 27)⟩,⟨⟨(R u87 Z1196 87),Z6296,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 Z2319 109),Z3263,(R Z4964 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z6448 u64 64),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,Z2480,Z3310⟩,⟨⟨(R u8 Z305 8),(R Z5469 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u87 Z1606 87),(R (R Z7352 u16 16) u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2668,Z3708⟩,⟨⟨(R u78 Z708 78),(R Z5704 u27 27),(R u78 Z708 78),(R u78 Z708 78)⟩,(R Z1886 u104 104),(R u40 Z2843 40),(R Z4207 u27 27)⟩,⟨⟨(R u84 Z1038 84),Z5984,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u43 Z2221 43),Z3052,Z4616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z6572 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u113 Z2512 113),Z3417⟩,⟨⟨(R u8 Z365 8),(R Z5493 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1636,Z7678,Z1636,Z1636⟩,(R u113 Z2720 113),Z3764⟩,⟨⟨(R u78 Z807 78),Z5768,(R u78 Z807 78),(R u78 Z807 78)⟩,Z1976,(R Z2889 u104 104),(R Z4348 u22 22)⟩,⟨⟨Z1127,Z6076,Z1127,Z1127⟩,(R u107 Z2240 107),(R u45 Z3119 45),Z4696⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5257 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1442 90),(R Z6767 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u49 Z2531 49),Z3496⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5671 u27 27),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7851 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2776,Z3859⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5793,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,(R u40 Z2050 40),Z2973,(R Z4487 u27 27)⟩,⟨⟨(R u87 Z1184 87),Z6216,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2273 107),(R (R Z3209 u94 94) u110 110),Z4929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z7237 u64 64),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,(R u49 Z2587 49),Z3598⟩,⟨⟨(R u107 Z551 107),(R Z5687 u27 27),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1782,Z2818,Z3886⟩,⟨⟨(R u84 Z1017 84),Z5828,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u109 (R u107 Z2129 107) 109),Z2993,Z4566⟩,⟨⟨Z1201,(R Z6316 u94 94),Z1201,Z1201⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3294,(R Z4994 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z6466,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R (R Z2485 u104 104) u110 110),Z3314⟩,⟨⟨(R u87 Z342 87),(R Z5473 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u93 Z1611 93),(R (R Z7362 u16 16) u94 94),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u84 Z2672 84),Z3715⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z5754,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,(R u109 Z1918 109),(R u40 Z2852 40),Z4222⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z6016,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u107 Z2227 107),(R Z3077 u64 64),Z4636⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5214 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6628 u64 64),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u113 Z2516 113),Z3433⟩,⟨⟨(R u1 Z414 1),(R Z5501 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1660,(R Z7684 u64 64),Z1660,Z1660⟩,Z2748,Z3793⟩,⟨⟨(R u78 Z816 78),Z5774,(R u78 Z816 78),(R u78 Z816 78)⟩,(R (R Z1991 u104 104) u110 110),Z2916,(R Z4356 u22 22)⟩,⟨⟨Z1140,(R Z6108 u16 16),Z1140,Z1140⟩,(R u43 Z2245 43),(R u109 (R u93 Z3141 93) 109),Z4705⟩⟩,⟨⟨⟨Z139,Z5281,Z139,Z139⟩,⟨(R u84 Z1448 84),(R (R Z6778 u16 16) u64 64),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u113 Z2551 113),Z3519⟩,⟨⟨(R u78 Z498 78),(R Z5675 u27 27),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1754,Z2781,Z3864⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5804,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,(R u40 (R u8 Z2059 8) 40),(R u90 Z2979 90),(R Z4493 u27 27)⟩,⟨⟨(R u87 Z1188 87),(R Z6244 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2277 107),(R Z3234 u64 64),(R (R Z4954 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5447 u22 22) u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z7302 u16 16),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,Z2626,Z3614⟩,⟨⟨(R u107 Z558 107),(R Z5691 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u107 Z1818 107),(R u87 Z2822 87),(R Z4076 u27 27)⟩,⟨⟨(R u84 Z1022 84),Z5835,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2155,(R u43 Z3011 43),Z4580⟩,⟨⟨(R u87 Z1229 87),(R Z6348 u64 64),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u45 Z2334 45),Z3298,(R Z4998 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5043,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1336 90),Z6488,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u49 Z2495 49),Z3319⟩,⟨⟨(R u87 Z346 87),(R Z5479 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1615 87),(R (R Z7391 u16 16) u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2682 49),Z3722⟩,⟨⟨(R Z748 u16 16),Z5759,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z1931 109),Z2868,(R (R Z4323 u22 22) u27 27)⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R Z6040 u16 16),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,(R u107 Z2232 107),Z3099,Z4644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5221 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1410,Z6680,Z1410,Z1410⟩,(R u113 Z2520 113),Z3460⟩,⟨⟨(R Z455 u77 77),(R Z5508 u22 22),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1672 u94 94),(R Z7768 u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,Z2764,Z3818⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5781,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u40 Z2006 40),(R u113 Z2934 113),(R Z4368 u22 22)⟩,⟨⟨(R Z1146 u94 94),(R Z6136 u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u43 Z2249 43),(R u109 (R u93 Z3150 93) 109),Z4716⟩⟩,⟨⟨⟨Z176,Z5285,Z176,Z176⟩,⟨(R u90 Z1452 90),Z6889,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u113 Z2555 113),Z3546⟩,⟨⟨(R u90 Z505 90),(R Z5679 u27 27),(R u90 Z505 90),(R u90 Z505 90)⟩,Z1771,Z2785,Z3875⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z5812,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u40 Z2063 40),(R u90 Z2985 90),(R Z4500 u27 27)⟩,⟨⟨(R u87 Z1192 87),(R (R Z6260 u16 16) u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2308 45),Z3258,(R Z4959 u22 22)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R (R Z5451 u22 22) u27 27),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1572,(R Z7333 u16 16),Z1572,Z1572⟩,(R Z2651 u20 20),Z3619⟩,⟨⟨(R Z587 u16 16),(R Z5696 u27 27),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1837,(R u87 Z2829 87),Z4094⟩,⟨⟨(R u84 Z1029 84),Z5850,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2178,(R u107 Z3033 107),Z4592⟩,⟨⟨(R u87 Z1236 87),(R Z6400 u64 64),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3302,Z5014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5027,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1254,Z6432,Z1254,Z1254⟩,(R u109 (R u107 Z2421 107) 109),Z3307⟩,⟨⟨(R Z296 u72 72),(R Z5466 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1602 93),(R Z7339 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u84 Z2664 84),Z3672⟩,⟨⟨Z615,(R Z5701 u27 27),Z615,Z615⟩,Z1879,Z2834,(R Z4196 u22 22)⟩,⟨⟨(R u84 Z1035 84),Z5960,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R Z2206 u110 110),(R u107 Z3044 107),Z4610⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5052,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1348 90),Z6540,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2509 113),Z3412⟩,⟨⟨(R u8 Z359 8),(R Z5488 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1626,(R (R Z7659 u64 64) u94 94),Z1626,Z1626⟩,(R u113 Z2714 113),Z3760⟩,⟨⟨(R Z776 u77 77),Z5765,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1962,Z2881,(R Z4336 u22 22)⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),(R Z6068 u94 94),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u107 Z2237 107),Z3104,Z4688⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5254 u27 27),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),Z6719,(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,(R u49 Z2526 49),Z3491⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5667 u27 27),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7843,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2773,Z3847⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2046 u104 104),Z2958,(R Z4482 u27 27)⟩,⟨⟨(R u87 Z1179 87),Z6184,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u107 Z2270 107),Z3195,(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5301,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1459 84),(R (R Z7067 u16 16) u64 64),(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u49 Z2576 49),Z3560⟩,⟨⟨(R u107 Z545 107),(R Z5684 u27 27),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1779,Z2815,Z3882⟩,⟨⟨(R u84 Z971 84),Z5820,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u40 (R u8 Z2069 8) 40),(R u90 Z2990 90),Z4556⟩,⟨⟨(R u87 Z1197 87),Z6300,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 Z2320 109),Z3291,(R Z4965 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5031,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1283 90),Z6456,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R (R Z2482 u104 104) u110 110),Z3311⟩,⟨⟨(R u8 Z309 8),(R Z5470 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1607 87),(R (R Z7353 u16 16) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u84 Z2669 84),Z3710⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(R Z5705 u27 27),(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,Z1887,(R u40 Z2846 40),(R Z4208 u27 27)⟩,⟨⟨(R u84 Z1039 84),(R Z5996 u94 94),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u43 Z2224 43),(R Z3073 u64 64),Z4620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5210 u22 22) u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z6592 u94 94),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u113 Z2513 113),Z3418⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z5494 u22 22),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7679,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2726 113),Z3767⟩,⟨⟨Z810,Z5769,Z810,Z810⟩,Z1979,(R Z2891 u104 104),(R Z4350 u22 22)⟩,⟨⟨Z1128,Z6084,Z1128,Z1128⟩,(R u107 Z2241 107),(R u109 Z3134 109),Z4700⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5270,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1443 90),(R Z6771 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u49 Z2532 49),Z3498⟩,⟨⟨(R u78 Z492 78),(R Z5672 u27 27),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1731,Z2777,Z3860⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z5797,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,(R u40 (R u8 Z2053 8) 40),Z2975,(R Z4488 u27 27)⟩,⟨⟨(R u87 Z1185 87),Z6220,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2274 107),(R (R Z3210 u94 94) u110 110),Z4931⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5444 u22 22) u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R Z7295 u16 16),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,(R u49 Z2588 49),Z3601⟩,⟨⟨(R u107 Z554 107),(R Z5688 u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1784,Z2819,(R Z4062 u22 22)⟩,⟨⟨(R u84 Z1018 84),Z5829,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u109 (R u107 Z2139 107) 109),Z2999,Z4568⟩,⟨⟨(R u8 Z1221 8),Z6320,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u45 Z2330 45),Z3295,(R Z4995 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5039,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1290 90),Z6468,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u49 Z2490 49),Z3315⟩,⟨⟨(R u87 Z343 87),(R Z5475 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u84 Z2673 84),Z3716⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z5755,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,(R u109 Z1924 109),(R u40 Z2856 40),Z4236⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z6020,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R u107 Z2228 107),(R Z3078 u64 64),Z4638⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5217 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1407,Z6640,Z1407,Z1407⟩,(R u113 Z2517 113),Z3434⟩,⟨⟨(R u65 Z434 65),(R Z5502 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1661,(R Z7686 u64 64),Z1661,Z1661⟩,Z2751,Z3794⟩,⟨⟨(R u78 Z819 78),Z5775,(R u78 Z819 78),(R u78 Z819 78)⟩,(R (R Z1993 u104 104) u110 110),(R u113 Z2921 113),(R Z4357 u22 22)⟩,⟨⟨(R Z1142 u94 94),Z6112,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u43 Z2246 43),(R u109 Z3143 109),Z4706⟩⟩,⟨⟨⟨Z141,Z5282,Z141,Z141⟩,⟨Z1449,(R (R Z6855 u64 64) u94 94),Z1449,Z1449⟩,(R u113 Z2552 113),Z3521⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5676 u27 27),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1768,Z2782,Z3866⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5805,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R u40 Z2060 40),(R u90 Z2982 90),(R Z4494 u27 27)⟩,⟨⟨(R u87 Z1189 87),(R Z6246 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2278 107),(R Z3235 u64 64),(R Z4956 u22 22)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5448 u22 22) u27 27),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R Z7306 u16 16) u64 64),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,Z2628,Z3615⟩,⟨⟨Z559,(R Z5692 u27 27),Z559,Z559⟩,(R u107 Z1819 107),(R u87 Z2823 87),Z4084⟩,⟨⟨(R u84 Z1025 84),Z5837,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2175,(R u43 Z3016 43),Z4584⟩,⟨⟨(R u87 Z1231 87),Z6356,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2335 45),Z3299,(R Z4999 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5045,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1337 90),(R Z6490 u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u49 Z2505 49),Z3322⟩,⟨⟨(R Z348 u72 72),(R Z5480 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1616 87),(R Z7393 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2694 49),Z3735⟩,⟨⟨(R Z749 u16 16),Z5760,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1939,Z2871,(R (R Z4324 u22 22) u27 27)⟩,⟨⟨(R u87 Z1071 87),Z6044,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2233 107),Z3100,Z4674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5249 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1411,Z6684,Z1411,Z1411⟩,(R u113 Z2521 113),Z3465⟩,⟨⟨Z459,(R Z5663 u27 27),Z459,Z459⟩,⟨(R Z1673 u94 94),(R (R Z7781 u64 64) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2768,Z3820⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5782,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2035,(R u113 Z2937 113),(R Z4474 u27 27)⟩,⟨⟨(R Z1147 u94 94),Z6140,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u43 Z2250 43),(R u109 (R u93 Z3151 93) 109),Z4720⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5287,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z6931 u16 16) u64 64),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R u113 Z2556 113),Z3547⟩,⟨⟨Z512,(R Z5680 u27 27),Z512,Z512⟩,Z1772,Z2786,Z3876⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z5814,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,(R u40 (R u8 Z2064 8) 40),Z2986,(R Z4502 u27 27)⟩,⟨⟨(R u87 Z1193 87),(R Z6264 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2309 45),Z3260,(R Z4960 u22 22)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R (R Z5452 u22 22) u27 27),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1582,(R (R Z7334 u16 16) u94 94),Z1582,Z1582⟩,Z2659,Z3620⟩,⟨⟨(R Z588 u16 16),(R Z5697 u27 27),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1840,Z2830,Z4104⟩,⟨⟨(R u84 Z1030 84),Z5851,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2201,(R u107 Z3035 107),Z4598⟩,⟨⟨(R u84 Z1238 84),Z6404,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 (R u43 Z2395 43) 45),Z3303,Z5016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19373 ok19373)
