import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s28246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895936393117712) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 8264979101420431556638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 1062927584633225230) (lf 1614019) (lf 1614019)) (lf 16040960235)) (node (node (lf 79791760605869320014209028) (lf 927848738507571264) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 9298023803242437673012) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 134151425392676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2072821)) (node (node (lf 113810124955787) (lf 711652306021744664) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 122608164323366) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912724066449) (lf 6494001601647080685604) (lf 114912724066449) (lf 114912724066449)) (lf 3326217)) (node (node (lf 31337759301641) (lf 927833887449874460) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559987) (lf 78074720927756) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826975) (lf 936852088397889584) (lf 1826975) (lf 1826975)) (lf 3375433))) (node (node (node (lf 1089541) (lf 107215269134364) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 6862963506918730334248) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 6567779561946705330196) (lf 5302198343) (lf 5302198343)) (lf 8389500973)) (node (node (lf 6198790635083801870468) (lf 756683904920027152) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884139) (lf 7600959383852160712768) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 127554758180906) (lf 121509793800333) (lf 121509793800333)) (lf 1007731)) (node (node (lf 10035389090457605750792) (lf 7526983234382605828120) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482805) (lf 122609506680912) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 9002812838871671652388) (lf 729159) (lf 729159)) (lf 3375389)) (node (node (lf 1946378251) (lf 1008905279020367900) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 104463000387596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 855787295239290930) (lf 1925351) (lf 1925351)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 878307491057238046) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 9298167911833444024360) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754491495030974873608) (lf 8707655917696434176020) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16040935654)) (node (node (lf 13624500363) (lf 7526983229984559317008) (lf 13624500363) (lf 13624500363)) (node (lf 4228259883) (lf 122604673761288) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967695) (lf 127555295051826) (lf 131405666967695) (lf 131405666967695)) (lf 16980599021)) (node (node (lf 936845489248239752) (lf 7379508360984463310872) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573461) (lf 90169080578056) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 8560081975002093977638) (lf 1007709) (lf 1007709)) (lf 3326245)) (node (node (lf 1288046537603203086) (lf 927853678659469340) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1135011022429913260) (lf 765688906225369100) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7852564549) (lf 1044942878306795588) (lf 7852564549) (lf 7852564549)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 13355835527) (lf 13355835527)) (node (lf 32438613270539) (lf 9298023798844391161900) (lf 32438613270539) (lf 32438613270539)) (node (lf 1044949476249731208) (lf 1098981673104474132) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443662515)) (node (node (lf 774698310208405636) (lf 6862999522521609830416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477585) (lf 15839518828) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 114361960628286) (lf 5436465169) (lf 5436465169)) (lf 2072801)) (node (node (lf 10268876933) (lf 756691601501437980) (lf 10268876933) (lf 10268876933)) (node (lf 11946737814) (lf 846766899026231304) (lf 11946737814) (lf 11946737814)) (node (lf 1126021967398912154) (lf 936852087995236394) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 3506491)) (node (node (lf 1368227) (lf 7084324430306089467934) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 1044938477039058956) (lf 12819325087) (lf 12819325087)) (lf 15638257863) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 864780748853870616) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 7600923336363444011038) (lf 11342766215) (lf 11342766215)) (node (lf 97926681079912863791333380) (lf 90169885884436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846282987)) (node (node (lf 92919001325703) (lf 1008919579315667022) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416805) (lf 9298167918430513791028) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 11140530214) (lf 114912724082885) (lf 114912724082885)) (lf 2007221)) (node (node (lf 927820697673220230) (lf 837753097467166744) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 122608164405296) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 6494019616045590200356) (lf 941365585509941392) (lf 941365585509941392)) (lf 3457297)) (node (node (lf 10330573028832560988180) (lf 837764092583575580) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399648939) (lf 6567707499954620760076) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556802136) (lf 1098981674983522352) (lf 193520556802136) (lf 193520556802136)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 113262784528412) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 8264916056523206393896) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 6567788569145960087572) (lf 15503843527) (lf 15503843527)) (lf 139104127639757)) (node (node (lf 7379454317793767399558) (lf 864770297587531792) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577765) (lf 8265060184905422045248) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 11811618864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980599019)) (node (node (lf 97316511015049) (lf 6346436649659320827928) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 15973736636) (lf 29140480991253) (lf 29140480991253)) (node (lf 974931) (lf 1062939679261130788) (lf 974931) (lf 974931)) (lf 3490077)) (node (node (lf 10671579275) (lf 927843783054671900) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187765) (lf 129751768203276) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925315) (lf 1099009162908434482) (lf 1925315) (lf 1925315)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 1134996726899245086) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 7527082324569524437036) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 846774596413046804) (lf 128106595147973) (lf 128106595147973)) (lf 131407344877774)) (node (node (lf 42333143965709) (lf 6346436645261274316816) (lf 42333143965709) (lf 42333143965709)) (node (lf 2886000655) (lf 14966423564) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297806) (lf 12751192120) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980549853)) (node (node (lf 10403094675) (lf 7084387477402337886232) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 97865662087176) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007643) (lf 103365233541158) (lf 1007643) (lf 1007643)) (lf 3309867)) (node (node (lf 10551816850382935736334) (lf 1135020364117164060) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738356244511) (lf 6567833600744187363340) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443580645) (lf 130855843889232) (lf 16443580645) (lf 16443580645)) (lf 3457393))) (node (node (node (lf 1122313) (lf 837768491234181172) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 7600977387255553949740) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 91270471270436) (lf 13893214411) (lf 13893214411)) (lf 68727329300533)) (node (node (lf 918828891447050372) (lf 7084387473004291375120) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 1004399484933111844) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 114362363281476) (lf 5436448785) (lf 5436448785)) (lf 3162371)) (node (node (lf 1237015) (lf 864777994168942620) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 846767998537875464) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 1098981674580869162) (lf 6510321693) (lf 6510321693)) (lf 3408193)) (node (node (lf 29140078370853) (lf 8264916051025648255006) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 9003074034455920082956) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15503777959) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 107213658325020) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 8265042151815214858270) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 97866467393556) (lf 125907840344261) (lf 125907840344261)) (lf 15772246187)) (node (node (lf 110510650499205) (lf 684626310076760080) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532859376786243596) (lf 8265006138411358617658) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871693) (lf 134151559610406) (lf 130305886871693) (lf 130305886871693)) (lf 16443547829)) (node (node (lf 1187857) (lf 927825091356753944) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 14966816824) (lf 12148170899) (lf 12148170899)) (node (lf 14832672917) (lf 6567833613938326896676) (lf 14832672917) (lf 14832672917)) (lf 3277077)) (node (node (lf 84122707067016) (lf 927836086473162780) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001394393259) (lf 9002677717688710758412) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709958095056) (lf 1071984266475012144) (lf 123709958095056) (lf 123709958095056)) (lf 3490125))) (node (node (node (lf 2483200005) (lf 138551552344092) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 7084387486198430908456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 765693304271880212) (lf 1646665) (lf 1646665)) (lf 139104127590573)) (node (node (lf 9597722763) (lf 1008885487810871312) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 9298167925027583557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 114361021104176) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135045111048913082)) (node (node (lf 114908697043081) (lf 9297915701458217795608) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 1099008066416705644) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 936852087592583204) (lf 1827015) (lf 1827015)) (lf 3440927)) (node (node (lf 837756402512576650) (lf 918839882200645660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021045) (lf 6493992581253686394892) (lf 139100906021045) (lf 139100906021045)) (node (lf 8929278100447367282850) (lf 129754989428792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 864783498371137576) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915957412) (lf 7379535393577343860780) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 103364025581588) (lf 128107132035269) (lf 128107132035269)) (lf 7047094321)) (node (node (lf 81000834017446539126980612) (lf 9297915697060171284496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1360121175547887630) (lf 14966620196) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 53331750412365) (lf 16375513144) (lf 53331750412365) (lf 53331750412365)) (lf 16980353213)) (node (node (lf 801725406134829203) (lf 9297996766251510611992) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1098977826827436180) (lf 114358336749576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 846773498377797674) (lf 2056413) (lf 2056413)) (lf 3522863)) (node (node (lf 999903581552459918) (lf 6862945487022662680606) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 9002803818478277361676) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 8707908152260916215888) (lf 15906676933) (lf 15906676933)) (lf 3228021))) (node (node (node (lf 40133852274697) (lf 864793387331960867) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 9298167914032467279916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 11006312484) (lf 13893197963) (lf 13893197963)) (lf 1675407238955302964)) (node (node (lf 43432789811215) (lf 7379562399781945344016) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 1004407181514620964) (lf 3288670225) (lf 3288670225)) (node (lf 6510223377) (lf 129756331606096) (lf 6510223377) (lf 6510223377)) (lf 3326211)) (node (node (lf 10268893319) (lf 1008893184392282140) (lf 10268893319) (lf 10268893319)) (node (lf 1405158271937314856) (lf 1071953477464621064) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1843421) (lf 8707664940288851722288) (lf 1843421) (lf 1843421)) (lf 3522881)) (node (node (lf 88255274414891845003001860) (lf 7379508364282998194206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926222979120) (lf 93468018163726) (lf 175926222979120) (lf 175926222979120)) (lf 13282128667113555558440) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 102258473984028) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 8265069173412979130398) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 127553281785876) (lf 15369609413) (lf 15369609413)) (lf 7315742797)) (node (node (lf 92919001391241) (lf 7526956208386795044880) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059301) (lf 8265060181606887161914) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 12617859114) (lf 130306960662733) (lf 130306960662733)) (lf 1999080)) (node (node (lf 44531361898505) (lf 6641539518842936737816) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550824083) (lf 129757338239032) (lf 12550824083) (lf 12550824083)) (node (lf 14765555860) (lf 8707655926492527198244) (lf 14765555860) (lf 14765555860)) (lf 3408153)) (node (node (lf 10268868744) (lf 864790088797028380) (lf 10268868744) (lf 10268868744)) (node (lf 102816351084699) (lf 96766418878476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 855781789896474674) (lf 1925349) (lf 1925349)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 878304192522305566) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 7600923341861002149928) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 6567833605142233874452) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598572)) (node (node (lf 10403045515) (lf 6641539514444890226704) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 8265069198701746569292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504246261309063182) (lf 134152230699056) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 1711436586065756252)) (node (node (lf 936828446616682632) (lf 7527046284777389129752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996995733) (lf 78074452492296) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 1098981674178215972) (lf 6510288969) (lf 6510288969)) (lf 3178789)) (node (node (lf 1279072873654468620) (lf 918844280247222300) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139100905971885) (lf 8707601870102859120652) (lf 139100905971885) (lf 139100905971885)) (node (lf 7047258149) (lf 1098992666072973368) (lf 7047258149) (lf 7047258149)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 878307491996762156) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915941000) (lf 7379562415175108132908) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747652) (lf 1098959680723943444) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 202317119488048)) (node (node (lf 95117487743109) (lf 7527046280379342618640) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 1826872) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 15570796648) (lf 5436465225) (lf 5436465225)) (lf 210014909153342)) (node (node (lf 99516071190675) (lf 8265006119719660945432) (lf 99516071190675) (lf 99516071190675)) (node (lf 12013854871) (lf 134149546344456) (lf 12013854871) (lf 12013854871)) (node (lf 1826971) (lf 9002812842170206535722) (lf 1826971) (lf 1826971)) (lf 3211577)) (node (node (lf 319523) (lf 8264898036627138740254) (lf 319523) (lf 319523)) (node (lf 516127) (lf 103363488710668) (lf 516127) (lf 516127)) (lf 15369543845) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 900825489529700416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7379562419573154644020) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 114360215797796) (lf 44535388921869) (lf 44535388921869)) (lf 16980549875)) (node (node (lf 113809185431691) (lf 9298023783451228373008) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766673) (lf 130856850325540) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 15973810280) (lf 123709085573321) (lf 123709085573321)) (lf 3178761)) (node (node (lf 10671546503) (lf 837761893560287260) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 882808890184990728) (lf 34638576115755) (lf 34638576115755)) (node (lf 2072797) (lf 1044931877552980016) (lf 2072797) (lf 2072797)) (lf 3227973)) (node (node (lf 125906229502117) (lf 7084387480700872769566) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 15973072910) (lf 12953559217) (lf 12953559217)) (lf 15638241449) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913528579162128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 9297996769550045495326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 882808890587643918) (lf 1630403) (lf 1630403)) (lf 16846266603)) (node (node (lf 84122371432583) (lf 1008911880586788928) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 8265042163909842763828) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 93469628776486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980549813)) (node (node (lf 113810124955783) (lf 756688302966538264) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944592) (lf 122608164356138) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 747687701855387684) (lf 123709085556881) (lf 123709085556881)) (lf 3244301)) (node (node (lf 31337759285257) (lf 1008898681950502940) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559979) (lf 81373255860236) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 1044938479454978096) (lf 1843297) (lf 1843297)) (lf 3408201))) (node (node (node (lf 872488965) (lf 109964249595932) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 7084324435803647606824) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 738671706507608084) (lf 13893181639) (lf 13893181639)) (lf 7315497005)) (node (node (lf 7379382255801213173892) (lf 774698303697944592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 8265042170506912530496) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 129753781469226) (lf 130305886822541) (lf 130305886822541)) (lf 1007675)) (node (node (lf 10035389090457605734408) (lf 7600770210677578252312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638579237) (lf 127558315638888) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 103365099323428) (lf 974937) (lf 974937)) (lf 3391773)) (node (node (lf 3959660571) (lf 1135006070465789980) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 107761535320076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 9002893911361545863218) (lf 1990887) (lf 1990887)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 918841536971112478) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 6862999537914772619308) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 1071953478269927444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 131407344877774)) (node (node (lf 7453250302387237781643) (lf 7600770206279531741200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288686607) (lf 122608164077576) (lf 3288686607) (lf 3288686607)) (node (lf 113813078204559) (lf 129754318340146) (lf 113813078204559) (lf 113813078204559)) (lf 16980598973)) (node (node (lf 1204243) (lf 7527082313574408159256) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 91268592222216) (lf 103915996881045) (lf 103915996881045)) (node (lf 761883) (lf 1071953479477887014) (lf 761883) (lf 761883)) (lf 3162407)) (node (node (lf 1288063580369010710) (lf 1008918473160097820) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1135012671898681516) (lf 846770197829599244) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852564517) (lf 130855038582852) (lf 7852564517) (lf 7852564517)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 1135001675037114412) (lf 11208417415) (lf 11208417415)) (node (lf 3959775243) (lf 7527172396562072010796) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 9002893894868871446548) (lf 1663051) (lf 1663051)) (lf 16846315699)) (node (node (lf 918813498284261508) (lf 7084360451406527102992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 532529) (lf 1949919) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 129755123646526) (lf 5436448841) (lf 5436448841)) (lf 2072769)) (node (node (lf 12147957909) (lf 774706000279355420) (lf 12147957909) (lf 12147957909)) (node (lf 12752044182) (lf 8560027915313891016712) (lf 12752044182) (lf 12752044182)) (node (lf 1810525) (lf 1044938479052324906) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 1400995) (lf 7379472335485979164702) (lf 1400995) (lf 1400995)) (node (lf 105565935583390) (lf 1062952875548573708) (lf 105565935583390) (lf 105565935583390)) (lf 15638257831) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 878307490654584856) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 8265006123018195828766) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 91269397528596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040943819)) (node (node (lf 110511187370119) (lf 1135020368882270286) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 7379562422871689527354) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 12617826342) (lf 114912724082829) (lf 114912724082829)) (lf 16980549861)) (node (node (lf 927828394321764490) (lf 864774695634042904) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289920815357093109794) (lf 1044957720908464176) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1008921229322190992) (lf 765702100364902436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3490065)) (node (node (lf 10330573028832560988168) (lf 864785690750451740) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399648923) (lf 666609714423037964) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556802128) (lf 8560145030894435418160) (lf 193520556802128) (lf 193520556802128)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 123156241842204) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 9297933724652820332584) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 747678905762365460) (lf 13893165191) (lf 13893165191)) (lf 139104127639725)) (node (node (lf 7379454317793767399556) (lf 900799095143366672) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 9298077853035035983936) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 12617908272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980598971)) (node (node (lf 114908697059465) (lf 6641584554839210524696) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 130856850538558) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 130852890017828) (lf 974919) (lf 974919)) (lf 3522845)) (node (node (lf 12550660251) (lf 1008908577555300380) (lf 12550660251) (lf 12550660251)) (node (lf 106115557187757) (lf 15973056524) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925283) (lf 104466221613112) (lf 1925283) (lf 1925283)) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 1135014319085289502) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 8264952087519248678956) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 7231925398996240449556) (lf 128107132035271) (lf 128107132035271)) (lf 7315726417)) (node (node (lf 42334217707533) (lf 6641584550441164013584) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228210703) (lf 122608164110348) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125265038) (lf 13959299128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980549821)) (node (node (lf 12013707411) (lf 7379535382582227583000) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 9127264264) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12765696388744587329562) (lf 1044926379994841126) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3391789)) (node (node (lf 87421577519247) (lf 1135030259721961500) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 792710503989641228) (lf 4362592315) (lf 4362592315)) (node (lf 15638241477) (lf 1062977068025610344) (lf 15638241477) (lf 15638241477)) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 864790095440904244) (lf 40133852209159) (lf 40133852209159)) (node (lf 129205167038635) (lf 8265060173910305767468) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 93469494558756) (lf 15772262603) (lf 15772262603)) (lf 13724936101522781798452)) (node (node (lf 918828891648401540) (lf 7527109330774125920272) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477613) (lf 1004400584444756004) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 127556503011396) (lf 6510223433) (lf 6510223433)) (lf 3285391)) (node (node (lf 2080579607) (lf 900806791724777500) (lf 2080579607) (lf 2080579607)) (node (lf 31339638497305) (lf 8560036922513145774088) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369933) (lf 9003074050948594499626) (lf 8389369933) (lf 8389369933)) (lf 3440961)) (node (node (lf 88253503491431971867082756) (lf 9297933719155262193694) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 81373390077966) (lf 175926223028280) (lf 175926223028280)) (lf 1071984270166769830) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 94568939094044) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 9298059819944828796958) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 9932570644) (lf 112713432342661) (lf 112713432342661)) (lf 9224444023324234301610)) (node (node (lf 92919001325701) (lf 5829855753602429288464) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292645) (lf 9298023806540972556346) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 96768432144426) (lf 121510062301381) (lf 121510062301381)) (lf 974963)) (node (node (lf 9346855575561) (lf 1008889885857382424) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 122608297689144) (lf 16308936883) (lf 16308936883)) (node (lf 16443482261) (lf 792723698129174564) (lf 16443482261) (lf 16443482261)) (lf 3293461)) (node (node (lf 10268885140) (lf 1008900880973791260) (lf 10268885140) (lf 10268885140)) (node (lf 105015911276715) (lf 90169349013516) (lf 105015911276715) (lf 105015911276715)) (node (lf 942183) (lf 1071986465498300464) (lf 942183) (lf 942183)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 8264979106917989695528) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259986953) (lf 846770198366470164) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845)) (node (node (lf 10403029131) (lf 1134986279256293392) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 7600977402648716738632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 127555160834096) (lf 1695823) (lf 1695823)) (lf 2072701)) (node (node (lf 114910844559501) (lf 6862963498122637312024) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864341) (lf 76974940848136) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826967) (lf 1044938478649671716) (lf 1826967) (lf 1826967)) (lf 3473695)) (node (node (lf 1279038238836817932) (lf 927847081589604380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139100906021037) (lf 6567779557548658819084) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 134153036005432) (lf 1876069) (lf 1876069)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 878307491728326696) (lf 2617368583) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 7527109346167288709164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 882786895388934164) (lf 114912455598217) (lf 114912455598217)) (lf 202317388120144)) (node (node (lf 95117487743115) (lf 6862963493724590800912) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 14966669354) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 12752224318) (lf 5436465229) (lf 5436465229)) (lf 139104127525053)) (node (node (lf 1220629) (lf 7379562404179991855128) (lf 1220629) (lf 1220629)) (node (lf 1098981675319459988) (lf 127552476479496) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810587) (lf 8707655929791062081578) (lf 1810587) (lf 1810587)) (lf 3162419)) (node (node (lf 999903581552427150) (lf 7084306415907579953182) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341791) (lf 801717703244398604) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 1071984268622495824) (lf 15906676901) (lf 15906676901)) (lf 3277173))) (node (node (node (lf 40134926016521) (lf 864793393975787578) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 7084387492795500675124) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 12617809956) (lf 15772246155) (lf 15772246155)) (lf 16980549875)) (node (node (lf 5301739535) (lf 7527136352371890192400) (lf 5301739535) (lf 5301739535)) (node (lf 4362477585) (lf 1004417077119418404) (lf 4362477585) (lf 4362477585)) (node (lf 114912858317001) (lf 15973613648) (lf 114912858317001) (lf 114912858317001)) (lf 3350935)) (node (node (lf 1253527) (lf 1134993975837704220) (lf 1253527) (lf 1253527)) (node (lf 1405154423310975000) (lf 9002812823478508863496) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101305037) (lf 9002812845468741419056) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 99517413531813) (lf 7527082316872943042590) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 96766553096206) (lf 106115691421873) (lf 106115691421873)) (lf 15638257865) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 102265520603164) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 9298086841542593069086) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758931077) (lf 129752305074196) (lf 13758931077) (lf 13758931077)) (lf 8389501029)) (node (node (lf 110511187435657) (lf 8264825971336519286800) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 9298077849736501100602) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 104465013653546) (lf 121510062301325) (lf 121510062301325)) (lf 2056315)) (node (node (lf 26939175837705) (lf 6862900447727854010392) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308986035) (lf 134155384815672) (lf 16308986035) (lf 16308986035)) (node (lf 16376365204) (lf 9002803831672416895012) (lf 16376365204) (lf 16376365204)) (lf 3424537)) (node (node (lf 1269787) (lf 900818886352863260) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 97865930522636) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 882803388063350834) (lf 1990885) (lf 1990885)) (lf 3490127))) (node (node (node (lf 11074084997) (lf 864777994168983582) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 8265006128515753967656) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 792714902036152340) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676)) (node (node (lf 11476787339) (lf 6862900443329807499280) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9298167931624653324364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504246261309030414) (lf 11945836594) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 1711436586065690716)) (node (node (lf 7674638247921714299016) (lf 8264916047727113371672) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859460787) (lf 81372987424776) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288921) (lf 9003074047650059616292) (lf 6510288921) (lf 6510288921)) (lf 3195173)) (node (node (lf 10478164980977407000588) (lf 927851479636181020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787683500) (lf 9002749775282748817420) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 7852630117) (lf 1099008059235991608) (lf 7852630117) (lf 7852630117)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 900814494413422636) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 855787293226024980) (lf 936859236700815496) (lf 936859236700815496)) (lf 1657384043480219696)) (node (node (lf 112709673787525) (lf 7600833256674315042832) (lf 112709673787525) (lf 112709673787525)) (node (lf 401453) (lf 1827004) (lf 401453) (lf 401453)) (node (lf 44535523123217) (lf 15839232108) (lf 44535523123217) (lf 44535523123217)) (lf 25636585534)) (node (node (lf 10268876947) (lf 9298023787849274884120) (lf 10268876947) (lf 10268876947)) (node (lf 12819161239) (lf 6125057697579801018376) (lf 12819161239) (lf 12819161239)) (node (lf 2056395) (lf 103365501976618) (lf 2056395) (lf 2056395)) (lf 3277113)) (node (node (lf 352291) (lf 9297915704756752678942) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 1062926485121597452) (lf 12953575611) (lf 12953575611)) (lf 9003074085041038983332) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 900827140743299136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 7527136372163099492404) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 127554355527716) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576181)) (node (node (lf 87420906365063) (lf 8265060158517142978576) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 1099000915631702052) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858284177) (lf 134155988795496) (lf 114912858284177) (lf 114912858284177)) (lf 3211529)) (node (node (lf 1302679) (lf 864783491727163420) (lf 1302679) (lf 1302679)) (node (lf 11585104751532957909018) (lf 936852085713534984) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353229) (lf 1062946276330897456) (lf 16980353229) (lf 16980353229)) (lf 3260741)) (node (node (lf 6641602578041397330052) (lf 7379535385880762466334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304816) (lf 134149948997646) (lf 106115624304816) (lf 106115624304816)) (lf 15638012073) (lf 107212047613968))))) (node (node (node (node (node (lf 1106053) (lf 89620398440472) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 7379562407478526738462) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1044938477173276686) (lf 1663171) (lf 1663171)) (lf 15906726091)) (node (node (lf 92918464454791) (lf 1008913531800387648) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 8265060178308352278580) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 96768163708966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007269)) (node (node (lf 711647915559436422) (lf 774702701744455704) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995911824) (lf 1099000916034355242) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085524113) (lf 846768000416923684) (lf 123709085524113) (lf 123709085524113)) (lf 3293453)) (node (node (lf 10330428896601853558792) (lf 1134999473395925020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559963) (lf 6272559594774731063308) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323098192) (lf 1062952877964492848) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 112161125400604) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 7527046293573482151976) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 846766899831537684) (lf 15503794375) (lf 15503794375)) (lf 68726792233005)) (node (node (lf 7379454313395251101828) (lf 810727101253779472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915728511141) (lf 9298059838636526469184) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 134151828045866) (lf 130306960629901) (lf 130306960629901)) (lf 8255266875)) (node (node (lf 79724190736521) (lf 8264852997332330070040) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 129754989428819) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 855774093315080228) (lf 729111) (lf 729111)) (lf 3440925)) (node (node (lf 3959676955) (lf 864793387331960860) (lf 3959676955) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 114358605185036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892547) (lf 9002947954557074407474) (lf 1892547) (lf 1892547)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 927848736225869854) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 7084360466799689891884) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 9002803822876323872788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040935630)) (node (node (lf 1155085) (lf 8264852992934283558928) (lf 1155085) (lf 1155085)) (node (lf 3288653839) (lf 1004417075240370184) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092566125297862) (lf 134152364916786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139105067245757)) (node (node (lf 3422724115) (lf 8264952076524132401176) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 93467615510536) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007691) (lf 801731996895559718) (lf 1007691) (lf 1007691)) (lf 3162411)) (node (node (lf 1288063580369010702) (lf 1135019264605519900) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1564735) (lf 8707628891700623392780) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1044949475376562256) (lf 6778560549) (lf 6778560549)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 1135014320024813612) (lf 13356032135) (lf 13356032135)) (node (lf 7181131819) (lf 7600959372857044434988) (lf 7181131819) (lf 7181131819)) (node (lf 5302231115) (lf 9002947938064399990804) (lf 5302231115) (lf 5302231115)) (lf 137455330025650)) (node (node (lf 7527046280383705464964) (lf 8264952072126085890064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401425) (lf 16376389748) (lf 401425) (lf 401425)) (node (lf 6510223437) (lf 15973466174) (lf 6510223437) (lf 6510223437)) (lf 1843393)) (node (node (lf 12147925125) (lf 810734797835190300) (lf 12147925125) (lf 12147925125)) (node (lf 104465551376534) (lf 6494001586253917896712) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510321741) (lf 1062952877561839658) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 1466531) (lf 7527046288075924013086) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 130854501318668) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 927848735823216664) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 9298023791147809767454) (lf 15503515783) (lf 15503515783)) (node (lf 11953940561512599404548) (lf 93468420816916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040943787)) (node (node (lf 84122371432581) (lf 1135030262339436640) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 7527136375461634375738) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 127554489745446) (lf 130305886871749) (lf 130305886871749)) (lf 139104664461493)) (node (node (lf 927828394321764486) (lf 900803493189877784) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11289920812058490978322) (lf 122607492333618) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1008921229322158224) (lf 846770199440212004) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3522833)) (node (node (lf 10330573028832560971784) (lf 900814488306286620) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001394393267) (lf 846758103201513484) (lf 138001394393267) (lf 138001394393267)) (node (lf 193520556769360) (lf 1071961176730484784) (lf 193520556769360) (lf 193520556769360)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 123158389325852) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 7084360464600666636328) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 6494019607249497178132) (lf 15503777927) (lf 15503777927)) (lf 130307900154029)) (node (node (lf 2885787659) (lf 918813493921284112) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577741) (lf 8265069192104676802624) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 104465416306736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846315707)) (node (node (lf 114910844559503) (lf 7084306412609045069848) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 1099000917376532542) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 1098968476816965668) (lf 581655) (lf 581655)) (lf 3359007)) (node (node (lf 12550627475) (lf 1135009369000722460) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 134149814779916) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 107764756545592) (lf 1990851) (lf 1990851)) (lf 3490145))) (node (node (node (lf 1105927) (lf 774711505823563816) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 9297969755648862617644) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 8707664924895688933396) (lf 114912455614601) (lf 114912455614601)) (lf 7315726385)) (node (node (lf 42334217805837) (lf 7084306408210998558736) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228177935) (lf 1004399483456716814) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092016033906830) (lf 15570108472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980484317)) (node (node (lf 12013723795) (lf 7527109335172172431384) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 12617580552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 1044938478783889446) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 999886538786652302) (lf 6346436652957855711262) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 846773496364531724) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 130857454501992) (lf 15638241445) (lf 15638241445)) (lf 3506545))) (node (node (node (lf 40133852209157) (lf 878307492533633076) (lf 40133852209157) (lf 40133852209157)) (node (lf 129204227498123) (lf 9298077842039919706156) (lf 129204227498123) (lf 129204227498123)) (node (lf 13758980235) (lf 96768029491236) (lf 13758980235) (lf 13758980235)) (lf 1675403390463279156)) (node (node (lf 1171471) (lf 8264979093723850162192) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 122606552809508) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 129755526299716) (lf 53331750363153) (lf 53331750363153)) (lf 3293443)) (node (node (lf 10268893331) (lf 918821190502694940) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 846773496096096264) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241755165) (lf 801737494453698608) (lf 6241755165) (lf 6241755165)) (lf 3473729)) (node (node (lf 88255274414894044227608610) (lf 6862999530218191224862) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028272) (lf 90169483231246) (lf 175926223028272) (lf 175926223028272)) (lf 1908841) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 107213926793244) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 8265060166213724373022) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369576645) (lf 12617678868) (lf 15369576645) (lf 15369576645)) (lf 1941613)) (node (node (lf 110511187370117) (lf 6862873421732043227152) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 8265042167208377647162) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 97867943788586) (lf 130306155323589) (lf 130306155323589)) (lf 974951)) (node (node (lf 26939175854093) (lf 1134990677302804504) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 122609505796152) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443285653) (lf 846773497975144484) (lf 16443285653) (lf 16443285653)) (lf 3326229)) (node (node (lf 84122707067016) (lf 1135001672419213340) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911276699) (lf 91268860657676) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 9003074054247129382960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 878296495940796446) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 7379562412976084877352) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 8707628896098669903892) (lf 57729796874309) (lf 57729796874309)) (lf 139104127393965)) (node (node (lf 11476770955) (lf 6198817656675055681552) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 8265060189303468556360) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1504246261309063238) (lf 129754184122416) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 14020088513050675347548)) (node (node (lf 114910844559497) (lf 7084324427007554584600) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987297813) (lf 846753704886501384) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 1062952877159186468) (lf 1630359) (lf 1630359)) (lf 3490079)) (node (node (lf 10478164980977407000588) (lf 1008911876090232860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557138605) (lf 738667308461096972) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315726437) (lf 1098986069003108408) (lf 7315726437) (lf 7315726437)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 8264979109117012951084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 936830091722686484) (lf 128106595131529) (lf 128106595131529)) (lf 202317388120112)) (node (node (lf 112709673787531) (lf 7084324422609508073488) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288703017) (lf 14966718512) (lf 3288703017) (lf 3288703017)) (node (lf 44535523155985) (lf 13154877508) (lf 44535523155985) (lf 44535523155985)) (lf 9335178535360133824700)) (node (node (lf 29139004497941) (lf 7527136356769936703512) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259559) (lf 129751499767816) (lf 12819259559) (lf 12819259559)) (node (lf 1827019) (lf 9002803834970951778346) (lf 1827019) (lf 1827019)) (lf 3309875)) (node (node (lf 8191210140077751713934) (lf 7379454321087469649950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516155) (lf 8707664920497642422284) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1071986467645784144) (lf 16443547845) (lf 16443547845)) (lf 3309941))) (node (node (node (lf 40134926082057) (lf 864793387533336634) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 8264979113515059462196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 104464611000356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007283)) (node (node (lf 5301854223) (lf 7600923328666862616592) (lf 5301854223) (lf 5301854223)) (node (lf 106114751766697) (lf 1044957720103157796) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573325) (lf 134154378182736) (lf 123709085573325) (lf 123709085573325)) (lf 3514795)) (node (node (lf 10671546515) (lf 774711497837576220) (lf 10671546515) (lf 10671546515)) (node (lf 1405158271937216536) (lf 103363220275208) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16980386013) (lf 103365904629808) (lf 16980386013) (lf 16980386013)) (lf 3178821)) (node (node (lf 95119098552453) (lf 8264952079822667284510) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575613) (lf 12617629710) (lf 12953575613) (lf 12953575613)) (lf 15638257833) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 102259078152220) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 9298167906335885885470) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 134150351650836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693645)) (node (node (lf 110512261177481) (lf 9297843639466133225488) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 9298167921729048674362) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 107763548586026) (lf 130306155323533) (lf 130306155323533)) (lf 1024123)) (node (node (lf 10035244958226898321416) (lf 7084261376612771282968) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308920467) (lf 104466221785150) (lf 16308920467) (lf 16308920467)) (node (lf 16376168596) (lf 801730897383931940) (lf 16376168596) (lf 16376168596)) (lf 3490073)) (node (node (lf 2080612379) (lf 918833285130780700) (lf 2080612379) (lf 2080612379)) (node (lf 7010609527555859234970) (lf 9395699724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1062947375842525234) (lf 1876163) (lf 1876163)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 864780749256523806) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 9298023796645367906344) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 846773496901402644) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135037413930401964)) (node (node (lf 13624270987) (lf 7084261372214724771856) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1004392885984198664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504245711217672206) (lf 12617924658) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1711436585663037532)) (node (node (lf 936845489248256140) (lf 9297933715856727310360) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 99517816152213) (lf 666607515399782408) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 1099009161968910372) (lf 5973286937) (lf 5973286937)) (lf 3260709)) (node (node (lf 1279072873654419468) (lf 1008916274136809500) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1135012671898730676) (lf 846767998806310924) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315693637) (lf 1098982775300456510) (lf 7315693637) (lf 7315693637)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 900827139401121836) (lf 10134610055) (lf 10134610055)) (node (lf 3959791659) (lf 7600923344060025405484) (lf 3959791659) (lf 3959791659)) (node (lf 1044945627757707400) (lf 936852086518841364) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852679219)) (node (node (lf 112711552868493) (lf 8264916043329066860560) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477609) (lf 14966833214) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 1949884) (lf 6510223439) (lf 6510223439)) (lf 25636552766)) (node (node (lf 12147925139) (lf 8265060162915189489688) (lf 12147925139) (lf 12147925139)) (node (lf 12752142502) (lf 6493992579054663139336) (lf 12752142502) (lf 12752142502)) (node (lf 1663131) (lf 1062942977796014122) (lf 1663131) (lf 1663131)) (lf 3359035)) (node (node (lf 417827) (lf 6641602572536254922782) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 1098955282677432332) (lf 106115691405471) (lf 106115691405471)) (lf 7047274535) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 918839888039215168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 7600923348458071916596) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 129753378816036) (lf 59928820162573) (lf 59928820162573)) (lf 16443662517)) (node (node (lf 113809185431687) (lf 9298077826646756917264) (lf 113809185431687) (lf 113809185431687)) (node (lf 864788446778294416) (lf 1004399485067329574) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 15973843052) (lf 123709085573265) (lf 123709085573265)) (lf 3227913)) (node (node (lf 1237127) (lf 900812289282998300) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957843482) (lf 1044938476770623496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 1098975073886732336) (lf 1843423) (lf 1843423)) (lf 3293509)) (node (node (lf 8412526040113757855906) (lf 7527109338470707314718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 846767998940528654) (lf 565315) (lf 565315)) (lf 1049465172316979368) (lf 864780748316999696))))) (node (node (node (node (node (lf 1138821) (lf 107212584484888) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 7527136360068471586846) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 130854501335054) (lf 1613893) (lf 1613893)) (lf 15906726059)) (node (node (lf 110510650499207) (lf 1135012670153392192) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055082509) (lf 9298077846437966217268) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 97867675353126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443547829)) (node (node (lf 7600770206283894702214) (lf 810731499300290584) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 864788446778294416) (lf 122607358115888) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229322191048) (lf 8560036937906308562980) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 810742494416699420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528627387) (lf 6493920523659648335884) (lf 138001528627387) (lf 138001528627387)) (node (lf 1585320401323098192) (lf 130854501613616) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490121))) (node (node (node (lf 2483101701) (lf 112163272884252) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 7600833269868454576168) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 9002749779680795328532) (lf 13490512007) (lf 13490512007)) (lf 110016824868412175078228012)) (node (node (lf 7379454317793297612932) (lf 837748699420655632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 7600977398250670227520) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 97868346441776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980599027)) (node (node (lf 97316511015053) (lf 9297870665461944008728) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 129757338894444) (lf 64325255864371) (lf 64325255864371)) (node (lf 680007) (lf 1044925280483213348) (lf 680007) (lf 680007)) (lf 3473693)) (node (node (lf 10671579283) (lf 918836583665713180) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 127552744914956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 9003074055346641010738) (lf 1990891) (lf 1990891)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 7379508371979579588652) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 801722101290909716) (lf 114912455614661) (lf 114912455614661)) (lf 16040902862)) (node (node (lf 24740957921293) (lf 9297870661063897497616) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228210727) (lf 1044957718224109576) (lf 4228210727) (lf 4228210727)) (node (lf 8191291231262545068174) (lf 1540152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980549869)) (node (node (lf 10134659219) (lf 9297969744653746339864) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 96766150443016) (lf 134702859460757) (lf 134702859460757)) (node (lf 614427) (lf 9002812839971183280166) (lf 614427) (lf 614427)) (lf 3244331)) (node (node (lf 1288063580368977934) (lf 1008919572671741980) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592315) (lf 9002776796880513089548) (lf 4362592315) (lf 4362592315)) (node (lf 15906709733) (lf 1062963873886077008) (lf 15906709733) (lf 15906709733)) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 837768490630152227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 9298059827641410191404) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 9003074038853966594068) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007157)) (node (node (lf 918828891648401546) (lf 9297969740255699828752) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288703017) (lf 1004393987374891044) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395921) (lf 134153170223166) (lf 53331750395921) (lf 53331750395921)) (lf 16913268928)) (node (node (lf 810731505810817156) (lf 837756396002066460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542185) (lf 747672308692598792) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 130854501564458) (lf 8389402717) (lf 8389402717)) (lf 3375425)) (node (node (lf 1351717) (lf 7600833264370896437278) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 8707718963693170966540) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040911015) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 92369915805724) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 7527172388865490616350) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758963909) (lf 96766955749396) (lf 13758963909) (lf 13758963909)) (lf 16846250155)) (node (node (lf 92918464454789) (lf 1135030264486920288) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532859376786292748) (lf 7600923351756606799930) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 129753513033766) (lf 112713566560397) (lf 112713566560397)) (lf 16980549813)) (node (node (lf 927828394254614662) (lf 918817891967795224) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550840499) (lf 1099000916571226162) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 8707628904894762926116) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178773)) (node (node (lf 84122774184073) (lf 918828887084204060) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399583387) (lf 8707529812508821061644) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305041) (lf 1071971072335282224) (lf 15101305041) (lf 15101305041)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 138549404860444) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 9297969753449839362088) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 6567806583544469602324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590605)) (node (node (lf 2885804043) (lf 927820693310242832) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 9298086860234290741312) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 107763951239216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846250171)) (node (node (lf 97316510998665) (lf 7379454317788934766616) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638464533) (lf 130856850587716) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 855787294299766820) (lf 974871) (lf 974871)) (lf 3408159)) (node (node (lf 12550627467) (lf 900825483422728220) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 6272631652368769122316) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990819) (lf 127555966140472) (lf 1990819) (lf 1990819)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 878296496611885096) (lf 1006706695) (lf 1006706695)) (node (lf 792726454291169416) (lf 7084387488397454164012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147913) (lf 9002812830075578630164) (lf 128106595147913) (lf 128106595147913)) (lf 7315529777)) (node (node (lf 81000833945388945089052676) (lf 8264898028930557345808) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1360121175547920398) (lf 130856850145294) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 1712209) (lf 15838576696) (lf 1712209) (lf 1712209)) (lf 16980484285)) (node (node (lf 12013756563) (lf 8264979098121896673304) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574676) (lf 104462731952136) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 792726996664057898) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 999903581552459926) (lf 6641584558137745408030) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532543) (lf 8707655913298387664908) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 130857722937452) (lf 16443613413) (lf 16443613413)) (lf 3178869))) (node (node (node (lf 22541666230281) (lf 927848737702264884) (lf 22541666230281) (lf 22541666230281)) (node (lf 837764100167843978) (lf 9298086849239174463532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 97867541135396) (lf 15772278987) (lf 15772278987)) (lf 13724936101522781798452)) (node (node (lf 2080514063) (lf 9297996761853464100880) (lf 2080514063) (lf 2080514063)) (node (lf 4362477609) (lf 122608164306980) (lf 4362477609) (lf 4362477609)) (node (lf 5436416017) (lf 127557308317776) (lf 5436416017) (lf 5436416017)) (lf 3318163)) (node (node (lf 10671562903) (lf 927828389891653660) (lf 10671562903) (lf 10671562903)) (node (lf 11511056563710483300376) (lf 8560081958509419560968) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369885) (lf 846774598292095024) (lf 8389369885) (lf 8389369885)) (lf 3506497)) (node (node (lf 88255274378863047984037892) (lf 7084360459103108497438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 91268994875406) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047028777) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 98966985670684) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 9298077834343338311710) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 114359142055956) (lf 13490495621) (lf 13490495621)) (lf 8389501035)) (node (node (lf 110512261111941) (lf 7084234350616960499728) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577771) (lf 9298059835337991585850) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 11408965674) (lf 114912724033677) (lf 114912724033677)) (lf 2007273)) (node (node (lf 26939175854089) (lf 6346391613663047041048) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 127558314950712) (lf 133603213615283) (lf 133603213615283)) (node (lf 16376365252) (lf 8560081973902582349860) (lf 16376365252) (lf 16376365252)) (lf 3375385)) (node (node (lf 10268885128) (lf 837768490630152220) (lf 10268885128) (lf 10268885128)) (node (lf 138001528610987) (lf 93467883945996) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892581) (lf 103366038847538) (lf 1892581) (lf 1892581)) (lf 3440975))) (node (node (node (lf 9463472261) (lf 837759151492251678) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 7527136365566029725736) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 9002776801278559600660) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598604)) (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8265069196502723313736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322785372643846045710) (lf 15973351472) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1711436586065756268)) (node (node (lf 792713258540826760) (lf 7379472332187444281368) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915996995749) (lf 8707493781512778776584) (lf 103915996995749) (lf 103915996995749)) (node (lf 14899789974) (lf 130854501515300) (lf 14899789974) (lf 14899789974)) (lf 3522847)) (node (node (lf 1279072873654468628) (lf 1135012667535654940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 139101174472885) (lf 846766899294666764) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047258181) (lf 130855843004472) (lf 7047258181) (lf 7047258181)) (lf 3309923))) (node (node (node (lf 10134560903) (lf 864785697394393132) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915957384) (lf 9297996777246626889772) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 1062930883168108564) (lf 128107132035209) (lf 128107132035209)) (lf 202317387923504)) (node (node (lf 112711552835723) (lf 7379472327789397770256) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 14966734898) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 13960183888) (lf 53331750412361) (lf 53331750412361)) (lf 25636585590)) (node (node (lf 10182836929063844724740) (lf 7600923333064909127704) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819259543) (lf 15973023752) (lf 12819259543) (lf 12819259543)) (node (lf 2056415) (lf 801734195918815274) (lf 2056415) (lf 2056415)) (lf 3178809)) (node (node (lf 303139) (lf 7527028273677414498334) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 9002812825677532119052) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 1071986469256396904) (lf 16443547813) (lf 16443547813)) (lf 3342709))) (node (node (node (lf 79790579942186610048679940) (lf 1135009371618508858) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 9297996781644673400884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 107763145932836) (lf 1679437) (lf 1679437)) (lf 16443662517)) (node (node (lf 87420906365067) (lf 8265006115321614434320) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390276241) (lf 1062972118612672548) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858316945) (lf 129757942218856) (lf 114912858316945) (lf 114912858316945)) (lf 3547567)) (node (node (lf 1237139) (lf 810740295393411100) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 1098953083654176776) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 855780690384846896) (lf 1810637) (lf 1810637)) (lf 3195205)) (node (node (lf 99517413499013) (lf 9297969747952281223198) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575601) (lf 104463134605326) (lf 12953575601) (lf 12953575601)) (lf 128108608430249) (lf 3506559)))) (node (node (node (node (lf 7158066364012550996100) (lf 105564055535644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 6641602578033813061672) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (lf 8389501005)) (node (node (lf 110512261243017) (lf 711647907975233552) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059277) (lf 7527172407557188288576) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 114360618450986) (lf 130306960629957) (lf 130306960629957)) (lf 8389615675)) (node (node (lf 10035389090457605750796) (lf 7379409281792660979736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061900174174208146) (lf 122608701374532) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134155184144532) (lf 8707664933691781955620) (lf 134155184144532) (lf 134155184144532)) (lf 3522841)) (node (node (lf 1946378259) (lf 927840484519739420) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 12617613324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1098976173398360114) (lf 1876131) (lf 1876131)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 864777994370547742) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 7527172394363048755240) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 7674638249566820237332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1135037413527748780)) (node (node (lf 11476885643) (lf 7379409277394614468624) (lf 11476885643) (lf 11476885643)) (node (lf 3288686631) (lf 1004399483054063624) (lf 3288686631) (lf 3288686631)) (node (lf 114912858267791) (lf 114361155321906) (lf 114912858267791) (lf 114912858267791)) (lf 16980599029)) (node (node (lf 936845489248256136) (lf 7084360455804573614104) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573477) (lf 9002677715489687502856) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 792724797640802342) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 1302559) (lf 1135017065582231580) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730668) (lf 6494019602851450667020) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315693605) (lf 936856487249707076) (lf 7315693605) (lf 7315693605)) (lf 3178861))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 11208351879) (lf 11208351879)) (node (lf 3020251147) (lf 8265006130714777223212) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249747592) (lf 1062952876085444628) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16846332147)) (node (node (lf 112711552835717) (lf 9297933711458680799248) (lf 112711552835717) (lf 112711552835717)) (node (lf 401449) (lf 14966980688) (lf 401449) (lf 401449)) (node (lf 53331750412305) (lf 16376103028) (lf 53331750412305) (lf 53331750412305)) (lf 210014909153342)) (node (node (lf 99516071190661) (lf 9298167903037351002136) (lf 99516071190661) (lf 99516071190661)) (node (lf 12752142486) (lf 738665109437841416) (lf 12752142486) (lf 12752142486)) (node (lf 2056347) (lf 1098971775351849002) (lf 2056347) (lf 2056347)) (lf 3391803)) (node (node (lf 1351843) (lf 6862963501421172195358) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 936852085981970444) (lf 12953575583) (lf 12953575583)) (lf 16040927463) (lf 3219847))) (node (node (node (lf 79791760605869320014209030) (lf 927847087293972544) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416811) (lf 8265006135112823734324) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 15973253156) (lf 59928551661581) (lf 59928551661581)) (lf 16980549861)) (node (node (lf 113810124972175) (lf 9298167898639304491024) (lf 113810124972175) (lf 113810124972175)) (node (lf 105564995944616) (lf 122606687027238) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085556937) (lf 134156257230956) (lf 123709085556937) (lf 123709085556937)) (lf 3293449)) (node (node (lf 1253401) (lf 918826688060915740) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 130854501285896) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827023) (lf 855787295105073200) (lf 1827023) (lf 1827023)) (lf 3342661)) (node (node (lf 8412490009117514285188) (lf 7600896314765679738910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 103363622928398) (lf 614467) (lf 614467)) (lf 7315742763) (lf 878307490117713936))))))
set_option maxRecDepth 524288 in
private def p28246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16040bd8ef714421a8c1e58a1f1252289c77fc7a51dfb1fbc3f686da943f16040bd8ef7119221340cb81931d1a00e450f83bb03f63bee6638cdf066231ca77cc5730a06164277bc3e11bc93bd63d48ef38fb61c6a3f1c7e50fc61aea761c3cf1d853bc63b3876f0fde1ebc39687ad0386150c2c44e879d0e070a742ce850fd91f463ec87d09d8715a47614eef807e059c00a80e89d7f1cd475f83ec9ddb15dc28d4eeb881e145a774c4f708d212a2773c5670ece1e943f083ed0b16193c35d4ee58ede3a3c0e24ee38b8e18e2770c61f0d793b7e3d787ac9d8714ec76185889dbb068c0db4e81836e3a2438c4df3833a05ac74081c2815737cc0c440a9815200140554edb85e60fb276cc0ef038d3b5e29285889dab1eec2f84ed3861e0e72768c69f0d713b3e18783a09d9b16041ef8ec982f6073a755c5890f4a1fbc74ec72d0fda3a6a464c8c914421a8c33389751d3a24a47648eab14461a0451586e514521ae4765c79b144d3b262b78ec89d573aac764c68114553aae74e8929119228841e586671d061f8c3f2876907d60da43448a1e9d3b2324510897503461a8c3338681145615bc75589cd07ae3a72755c56f02de064c0a98eaa9d8f1fa43d78729036d3b160d480f703993b0e1f58ec18f5a3afe3d7876e9d7b1e9475dc7ef0fd93ad60b98eb49d6f05ec75ac30f06bd3a961f085811d6d2326333868114561a7446485630ae23ad2464c6811456232451485670d3a199c7524eb987b2070a464c6811456199c2be86e5119227341f08eb782f63792755c1b71d561ca275aca291d4b1ae43f18ea38fca1e9c3f885890a461b5a513c53b0b11289636c87ed0fde1d9c1f548c994461a747518a290b22133c75287ed0fea1fbc3e587e10f323a0c29f856b144a13d42818a27119203c425c4ea594460f4436d4ea387a2159c7418ea30fc6148c7524eb385c60fb2758c42308bd3abe3f287e29d5b1b945144eab8f5e1fa435c4ea98c7a3a9e064861f17513a963f287a70b113a8e34e8e830db23a863f18e9f8fca1fc274ece830fc61f9439787f11d3737f40e14e998e4a06da74bc16f03253a5635c85890f371e6c3f14e9382e6064a748c6670d7119fe339867f0b61332666489749d1f1ebc39a4cc9833a15a40b9819302a606dc39187e50e5e1e9c2c4852519920f140e14e8d82de058c0c94e8b9c0206da744c7e50e453a1e1f5872d1d0b1fbc3b34e838d3a1ae2740c1b71cff1cb4673c7ef0e4133260b18a2302c221340fd8cc919ce2b4473f8c7299cf058c0b0884d03f6288c6648ce7198e2b6473fc3bb1cfa0f344e64e7d82de3792673c163143e05840ad884d109e0cc40b9819706be0d8c02c801f19ce2b6c66f85e91c46198434285130b621abc239c1af08e61582673c05907860eec1c585790d021aac28b8ae50d32158429b85e908aa11c42174cc9943e33246698c7506620f0c3408ce68c7f15f431f4e7b8352073a0f7c03503dd39e62bb840f0a3137de2388df69cef18343204e758b4e16ac0a7831e9ce716ac2d08059041d39c601f80e88e3b1ebc38e4e6f816a0382736c5c70c7539ae09380e081d7181c05a82a304e9039e073800701d539a63038270868307941a04e678bc6090c71f4e658bce1902731c05d0a6d0d060a583411c4539862b8851a9cbf17ec34c4e5d817609ca71cc3fd1c71123e2b080b7091e03a23bec7a30ef9396e3a187388923124425285609cb300fc0b346278bfe189a3ebc427003d102e1fe840a8bd317a429b46f38de61f5a72bc6010c7139560d781ad003d394e0a581669ca3169c32046e98dd2000a727c5d30c7139361fe85c108191d4e0ef80450686080a24fc49f091a158238fc7dd0ea51bde37b871e9c97156c25646ef8dde1f52724c0650a6d391e2ef85fc9c8b1dec3e9c7c10fa5390e32e86eb8ef61bac3e9866c9c83077c02082af03f538fe02f820e8e871f743a14e3d83be01242ec82009c7716ec1fe802f1c7311fc2064e378c6e38d630186050ac138ce3008640841b16c400f820d003e38c60be83629c5f0054134831e896308ec0ef8e2d03fe165c2cc84b09c5b0014003820f0b4209ca715c60704e51d5e3a987dd0ead38a620080490bb21072389c1570ddf1bbc38947458fba1d12713c6070c7538962bc83c28963083c0078272895712c42a784aa8e0b1e8c38247038e061de63ec87789c47198418f4e2183be01242ec81fe9c3f1dd42064e1d8c1a09ca3dfc7450fba1efa31fc5710b2118f631e85990c7d386e383810d8fde1cb2085c10b001e043270cc0bb0c0e09da70bc57d0a0a164270ac57d0a6d2d8e10f821316c537e62bf8df89c2702d414a80e09c23112429b4e0f8c1a190a706c60f04e51abe35786ad0b61382e6f481d51c1306a400f4e078c1618242b04e058352030a701c569036a161c700c7230f371f943d346f58dea1e6a6ffc163032937f629786d89bf715fc211846909e6131a6fcc423099537de211857d09f2131a6fac6ab0da9191e30682768c8b191c2d086449be71cb43f787169be31b646f7c7350f5e1fda6f6c1a306f537ae3088560873f0e3c05f8274873b0e7c2af839c9bd305d40d381d49bcf18a431785b08c5718ac31885b09bcb06ac0e74de38aca139c2414de189e2377e29d858c9bbb15942738ddb8a76161205bc0b3016e15826ecc1d703dd) (ReplayFast.packedGroup 6 0xcd46914f818326065c0ad8f169d8b16047624f7f87c205ec1af4f7d88c603142564f7b8e4206da664c3e7199221327bcc57d0ae613fc2c84f778f0a293a7bac19d036d1e162b78edc8e5b196439687849eaf1fa43c8c7af0f213b0e34e856f0d713a062b883e7109a18fc70b84ff1993235418382f1199139f607b80fb003d332646a8a6114b618f4073861f01922f3a523ce81030928a62be8e7c8fb7058c749472382d6070a38dc1df14510fc61e383ec87cf21343918e2d07e233241f3836d0dc224ea1f3ce2d07e221343918ec319921a8c1e586e112760bbc1f38a250ed614bc29187db0e36291a761cf5719933324761893287e30fc4716884d1eea0d9c3708f4914953dd64268e2d07e21c8c7ab83cb0d463dce17783e987d23bf43b34f578dc229521f8ce2d0e4621341f8836719923d5a7b0c76707d9332617786a3079633241f685230ee31dc436c87730ff13d5e7a48a428f5b1aa435385b087e338b4391884d1eae3d842b482ef07e21dbc3d787ad0b16139434085791dd6294a7abce2d0e4621347b0856914a23d5c2c24f718fb61e127b7c53d03153d861e586a31992148c512472b8ee61caa664c5690d4633242c44e2d9c5a3d827b6c36b148938b63918a4f1c5a24d47b5cf031ed31e943f6c7ef0fda3a7e3518e9e9c5b38b47b0c6e114bd38b63918a4f0d4621342b48e2d11aa13c42c587a51e4b1fbc3f68e9f87aa1b6a716ceff13c205bc2b486a307aa38b478c8a588ebf3a7c3af4eff8ad21a8c0d183d71d573aac77bc5250a4637c2716c53909d617bc2c287a50f521fbc3ed87ed0f0a1b64295844300d2065a58ac0c917492bce06d801e958b03240dc47238dc21c8a49cc42108851f1e3c987068e5b1f6c3e347239c5a21347b48723127224ec1b6816b158a1cb43f7876707a23cf2562c19d07a2070a523cf5b031124e63918e2d1ed215a477f85250a4614ec29c8681126e15e4775893907a23c9427287ef10ab1e942c547239c5a3da4426885510be1c8c52583b11ded1c8e7ad8367033a0f447b08e870ed214bc3f28a250e463d7242acf691c5a213477f85391ed61a047b6817310aa291c34c85791e0e3bac0b08517149207ec22884551c2213945798ac5045a2c5277fce2d1dfe3da27b6c3b1061e3bdc0ef834c9dff15a42c487a50fde1fb4396819d07a23bfa7b5c569033a0f4476b8f609ed338b452f8f690fde1cb43f683d91c5a067477f4f698ad21e942c4858b0a72296434085791dd6139452d4f6789ca13ac26e8a5b14b237ec52e4f65865a06da376c0030f461bb27b1c569033a28827a4c68f1e913d861b383ea9c3b078c70e4f5f835e11b42b04f5182a606da716c6e11c591c363b9870c8f271fbc3c94e2b8d560ec4767418d83c638aa0c2c18d0a4a0612716ce2d1d4a27a41d889dd109a3d444f04ec386da3b0a7aec5490a8206da7adc1531e0d3d660c48ef30ed53d561e786dc9e8b032426a811e8f931f2c3e44e2d909a3d1471689e90ad23d5448b836d144e3d5e3d687af0ede0b727aac84d13d220cc77b89dd1ea30d9c1e78f509ea7066c0db4ef7861e1a0c1a7834d1dee1a627a8c56905de0fbc3b787af0f5a162c2c284e513c627947a7c6810af23baa783c6811e0d38b61f086ab03560e8c1d081e51e620c647168f4d82f60d8a716c0bb00be38b471f85a5003d3d2e3b383ee9e9315e45714f4182de16040e68197032603dc7a04f459e8a27827a3cedf0b153d160d586ab07c20e8c79880bb02f6215c13985a11c7e0d8a7a1c5811cf93d060ac8f168ea31dcc3a842dd85ba0fc279fcf1307dd3cf616e83ee9e770b443fa874f8f961d3a772cee507d93ce675787689e6f0f5c6f84f3582a6061a799c16502ba007a798c58102f606ac0ea4f2f8d460f5436c4f2d8346213a795c53506bd3ca62bc86d49e4f11a42b04f258e5a1fb40e18f238a921b62790c7290f5e1fa26f8cdf103853c7e2a8855307413c7674283ec9e370b841f84ec98aa615347644f198136065a78bc08d0106007a78ac7e50ebd3c4e3b987709e231fd43ccc7cb0f313ab60388b4a9d4701c40c54e9d81922ea2571c1630a3528ae1ec86da8b0b14e42758584943f03fc6fd49cd8bc617f24bac0b7003d24a63228ae2909f05540db484d943e3ab44278929109a27340b58975033a15a451387a50fde1cb475c48c980e2061a426c581143e0f7c0bd836303a6232442686990bc638fa514c5cd03f9213e50f86e314561b945148975109e27340ce8e9302a63a8a673c19d0d3a0f5c0db8ce71d393a8e34e8569036e3a8c391484f943e21344278f0f82de064c0cb80391e193c262c08f089e1b16041ef8f0d00aa074a786c58107be3b3473d81a7003d3c2e29c84ed0b0d3c261ee8de49e0f15e428d47358e6a1ebc3fb86dc9e0b05ac0e187350f5e1fdc36d4f038ad2289a780c19d1e013b5e3b3876f0fde1ebc39687ad1dae070a780c3d105c60fb43b387ef0e5a1fb477fc1c30a5e1b7277bc5cd02be07fa511c7ad0f5e1f3432c4a1f944625d44648a1f14561a742b78ef7139a0f440ce8e9d0fde1c843d281b702a63a4c4948a271cc228a277bca23143e16040bd8ef7077e0bfc1718caa99930f2c77f4a1f944625d43708a290ad2287c4e683d1033a33244948a21944e05ac3d881c30e6f1dcc39b4a1f92ea1b8451485691446)) (q (ReplayFast.packedGroup 6 0x4ac00f814903992b7e3708a610c3e15ac52c84210a7a1194770818715be1c5a770c42108ca12d43ca87930efe1f0c24084390ca53ae60ba801e8db31a7436c4a4594be339c4c58569126a14ec6ef87a91ee21e9c744885710b23ae40b4816b13c23a947c98ec5149e03ec3c28f2d14c229147998f069d73297c673898b126a14ec2198ddf0f523dc43d38eaf1d121e0c75c89e11f42296c7e28fc71dc23f2453085790a2e011c20e8fcb8bf21a627e4c6b30dcd3f1e52f8ee11cbd3f167838a610f0a3a945274fa18ad23e84333868114c23f0e7ae86b89f43140452c84f714ba10847b3c5771ecd3ae64c589351bbe1e94086819d1d7138b630f865699cf10cc3c1893510ae21640a9898b02aa29147838cc90d12153c2a985770a3a339c042808f013a04ac0988e2906a60d441df8389062a030c00f4ce7926a33242bb81531e0e339c0c18e0394b6298431e861f16a9339e0a9893513163c1c664857716c7296c7d08a60886710cc3708ef919ce2982219cb63182e24d452f853b0f06215c42c898b0ad2376c3d387a91d123bcc2198b51030e02140b4816b13c23a947628a4f1e663cb45224433926a297c6658b63182e262c6ed87a91ee21e94086853b0f0601a40c08e0313c21b9c2bc86810a2e10cc67a8047148a059c193814b197d10ce3448e5f14b2145c2038433087a33be2f686988867296434484331c5a33bc2fc8f9696c71e0c49a8ccb0306054c5a8809d011e3c1c530898b199205542bb8a4514b61a2428e841d0ba22d8a7e0c5d50839380e0ce8e030382031407681389f7f11a42624fbd884212ea7ddc17502a11e7e1e281d48ddb1bb43cf4fb98b9610727dbc56f1da138c61048e309f6b02d40744fb3809217641014fb18f4a16327d7c46509693eb674487a09bb715a46ed4fab861e0d727d1c5830dcd3e5e28b851b02ca1072770c5690cce1a047708a609f271e0c49a852d1f4a293c7968785148a298434485791cbe29647d28a4f1e5a29143448f678a2e1a6420385ed08793a0624085450d7539a6023841c9c5b107c2108a5d01fe11a42634cc982a60554734851a95bf1e4c25a47df8bf611823e5c69d14551e0e3c188d50f96133c31f84f114bd1f7621184588f97213449a878311aa01bc4c58e2d14c215bc1838cc905e22d1c0548e811ece1f7a3c1c98b1c5a24d44268a610ade1f2c52c807515be14f42f78783080e1f7431e8a5b0c3e33dc5aa8ae11c5e1a5c05380390a392b7e31f8a5f0f9629642758ade9edb015402d84c69e1b054c7764adf9316213449a87cb14b201d456f8b511c5e029c01c803d1e1a305a3eec4cf0aee140c3ee8f679f26297a3c1c4cf088a1e0c7b8877f0f52161c52f850309fa3e5a3eec5170fba1462786c1550a3a39a63448a449c87029c01c803d0a3938e601c803d0a3138be0be8e1f80b614da705c4190a2d1f2e4c58e2d0f96141437347cb93161f2c49a47df9cf23bac3eec1530d123db40c247cb8c7e297c7168a610ade213478187a70f521eac3bf8ef30f921f2c3ef84e51ece296c09287dc8fbf29843ef8ce794b618f45b1c61f19e11f7e03485771cf21f743ef8153025e33bc0c2823519611f2e31f8a5f0f96139426e8a5b14ba103c211845a8f9721345a887cb1f461a5c6658eeb0466296c30f865a909f054c28e47ef808a14723f2c177003d1f7e34b84550a2d1f762bb840f1dd612ac25485cf08d618e23ecc4d30c3e120425a87930f151f2e2308f99080e103c7cb47c187fa387a3dbc6010c751ed60bd8f0c8f6715bc67347af864e390a3d1c5811c151e862b7884e83df17140f7478f83c639a23b9c5bd1c71087610e8b62861b005c71741dd83ba0c32185c1dd0615099e0ed826688130ff4204440d87fa10320f6c1d703d907c60eb81f083d7075c0f547638ee61d8a2a5c7af0a951c2e3d7870a8e531ebc39447878f5e1e1a37ec7d90df91e263ef87888eef1f7c3bb473b8fbe1cea3c6c7cb0f1d1d363e5874c8e131f2c38446f18fca1bc23bfc7e50f191d2e3f2874a8ebb1fbc3ae47658eca1dfa37fc7a30dfd1d6e3e0875a8e231f0438845958fba1652374c7dd0dd116563d985948f3f1edc2ca47898f6a16522a5c7a10a951bc63cf854a88cf1e2423340038de2000a79bc6a3034a3cda103c5dd03b307641034fa9802a0c7a775c5771dd53be62be8ef89cf7160473d4e4d8066393272ec1e31cb938fe0f08e3e9c33078c70c4e2383ca388a707c5e71c1d38360f18e0c8c8f078c323420383be080a100c1df04010e7e0f1839e83fb077c0fe41ff83be07fa0fdc1df03f509be0f1826e8b2315f42c8420f83c2083a23ac40508e91076200841c898f15fc263442f880610ba13bc1e304ed09c60f1827084eb078c13a427383c609ca264c57f099113162bf84c4899715fc26544cd8afe133218fc1e5063d3e9e0b9819683a716040e941cd8b0207326f2c5811bc9073e2c081ce83a316040e84fa587c23cc2075c1e301d5399e0f08e6689630a4c2584de98b0237a27d1c5ed046211847108c7883ab16040ea4fa18c7a187c6674f9f884a14da7cec1c11f37151c25b4f99884613ec22f4f9794b6297430f846509013e5629d818b1f273bd46ed4f9188d212b27c7cec5003d3e3601b80a09f17140422d4f898afe108c29b4f878cce1a627c2c0690d3217b42224f838666) (ReplayFast.packedGroup 6 0x29a5efcd3105022f7a84bd0a3212e2f0c1418bb6a12f0a1484b50a397c634d41408d6483db08640f650a180320034074509f8ba607fa84ec70d0f61426e0648122a133175c0fe5097851a3432615c32d1855425605b8fda9a772eec69d828b1a3540c61418c1a9b3f08946804d21a0623cb2627c24703f5311e05b8e7d01c130866238c4f1a420ccc6104c4f86620cbc6274c479b3e311c19a8d1ca127174c0fe41bd8ada03340dd41b38366150c0de5091808e007a847c4b90a7e161a846c5650b0d422e2b284e50b0d42260818101003d421e022851ea10b011402485188c8716643214a49a10a188430f8a48a10b2a1c3118a4ca107151425a50818fea1e64806507d8a2e41f428d507f8a36145c0a5907d808e059a83dc5510aa60e8a73ec03f00861462704d06f1cfa05e683781d303a205e47045079811e021400f504f8082413a83bc0b1021141d62ad84a6a0e714d422e5071885603f4263506f834e05d40e74fbb834e3eea836c4d120d7119425c4eb982f23ae2806c4e3201941a621084b4a0cf141422f5065833a1c8a831c61f0d3e1aea830c5a70c75417e08784fd0209417631286ba9c330acc70c82bca0af415c82f905d1aa1417e13d8287178541761408bcca0af345482b8d0ca0b709ec1448d64a0b30a0c6c2505784fa2eda82ac04520a7175c10140ab82d602ac39150518a821622225c44b0a6d17862f08536a097412c66f504f8ba60ac4101504d800e09ca825ccbd065631ca824c2a3031937c62a185411be1411e17a82bca08b068c2b781b8a0872e0459c811b17e54106278858a9e3f0f6c1d4830f1e3d40fe3948760a07b001c051503b8dca04aa792c6a31e49000e3b28002a0730104070503780de048281ac0bb003d1bb630b86ec9e4b3c94390503387b60ea48194e4f8c0e393a745ce8b1e0540ce187869906ba0d3c1a680450b9a08fc0ff50319c023c0a817c32506f540b605a82729f1b01647c6502b880a1582802c0f50381400e3d8870d02413b661ec8ed89ffb3a7c4ef461185ca03bc09040c18c2203041394f7b87a60712715c1ab1c553a460d283d70d463aaa664c041040527863e58def13c1298675d87ca94bf03c466484b894bb151c2424a5b81e2070252cc23f06b927860d28ffc9317187c4c748d58eca1d0242cc5d1083904ae52f86e1025511060d48101039904ae095900502c629841e1844114b6215e30f863d19b5110652f86e1088229823c3c7870fd111060959005131615bc52f863f09ea297477c88d51ef229640b0815b02a615c4267885710b21a747bd89e102de065c81487810fc211047489002888301a40b78421088210fc2f78523109a1b5c04487f5003e1e640d484bb01da0732814c69d1d7624d436d80ed078a074a7bdc56f033a03c449a8f7aa04f06740e15025885e14da811cc1518e60cbc6635021813e3e9a25bc4b703811d8e1bd87630fd5407e7ba8e010b11407676f8588a03705c40525019809e000a80bc0b101c1404e21184c494bf297c095898b0ad2405c52c85850f523dc427585390dce15e43408517080e404c80c89e0a027297c809898b0ad2405c52c85850f4e3a240a98f74a03316040b7819700d210fc20f8536a02f1b9c340898b1cbe0f9a80acfdd0f4d404e78386e69f871e9c7448eaf1f8540462a284849e8f3d1c3f4500f8aba12b2806c4211f5d402e07e801ea0133fc436a50078d560ec436a50059d2604aa7fdc099032d3fd618d86649f93165c2cc86408bf317e42d84f7788d21332754c7990f55376e0b78196896f14b425b4cc98a8e0702527c4230a1524d675d87930d3a1b5c29584ba8257376c09588d5126a13bc2748a591ef2296a49acddb0dc2376c5308ea90ae63de452c863f09ea297421089350a7a04ac46a8071131633247fa89e10d3a3ddc0c387170e321e4c75d8e891ff61e145274f778d3a262c29786d70fe23a947448f769bb71b9c2bc8935131604ac46a8a5f09e2376c3d487a70a761a046648517080e3f7452d8eeb14b201c47e44fdd81923f72801c4070a2d3aa6530812b11aa262c52d80e71d513fbe0b5819d1fdd40062ad86d49fff1e643fa86dc9f933dc47798fc89ffb0f5c3914ffb884212ec36d80ed078a07427e8cfd10fe93fe625a8f110dad3fde71c82589feb05ac07881870e633bcc39846f78dee1faa7f9c64519f9062e296818a9fe3156c25744158d0a105428b4fef81de07027f6c78d0e4d3fae2fd85f908393fa60518fe78022059a7f2c7990e653f8e3d685609fc30b9432c4fdf8d3a1b5a7eec56d1d121dfc0da854709053f6e01f80e09fb311ac2d84fd7862619927eac5450dad3f4e20b845a9fa31e6425c4fcf873615827e6c01502cd3e7605d8e1c8e631cc43cb8f9c9f933c1c34081530a2e061c2038fc78a5a10fa7e2c423098d2d8e23684a895bf173c31c478388d61582095cb6314b604ac3c184e309a62b7a3f2c17d0fc937de07c8df696c73be45b14fa18fee3e6674781c69f271fdc3e54ee187b23d8a701c16b033a0702527c1ab149d339e2b48589033a1e9408681c096c7297c095878309d6137456fca5914ba291604e85fb1f311f3625d86f59e221b6a219c6f50f9904ae2198a4509fa29742818a5b0a0a1e0c49a885710b21b84530863d0c3e339c60d8adf02d205ac4f08ec516c606047018085011e))) (q (q (ReplayFast.packedGroup 6 0x456a8dcc09f032946de170811ea36b1f14716465b8f8a196a243cf57090d46ce8cc8486a363187c31188dea35f108c27c845a8faf100c3eb51ad9d5e1ada8d5c707024146a607782e50e0e047a8d3ce7d1f8146961818cb4a3471f947c451a1a2be0af28cfce1b023d46760388b32a33713f48385199880e199c613519789fa18fa042c1f305ee02128cac30f0749464e34586310da937e627d8df8a323134c07a906aa31f149c7d7518d87ae0f44548518b808245526cbcd231b2e0ca462847638ec63b428b5c59722d546262d2820e96bb169420185a9080a2d728c3c0b1230546160b98362a30701540825181808a08028bfc1f306a545f60588104a2f7052c18f51798b3e16ac31d4fc19cc23f04886517788a638e420e50618b364182042c0850412093a8bac1df03c60aca8b9c30906fd411e0f990469f7311447dc5171a1b60802302c5d10c0a18da8b7c5d3040145b63038636a2d7168431b5169a2ca333a8b3c5d7054e2c9a8b2cc1b03062d528b1c323189945861ab8536a2bf166c2d38636a2bb174c101515b816a0392805c0f92015456613483a2a2af185415c51558bae08028a9c42b099945463cd8ed0a29f07dc15e4a4f88ba293c230514d8846443a8a5c03707f60d8c0978241229301640525147a21e1f9212ec25d06f945162b28a26a28715240e251419c72064289fc16b1e6d3ce679c83ec85d30bbc174884ca1fb0bbc87e50118d761e262a090108c3b10a470a46198c3a18643c4513d84ea1664101513b880614da89cc0d301b2007a0a8c16d02a144de0f281e106c102060b9836080ff10cc32c400180fe0004040513582e63fea425c8491096007a899c4f90b2144c627e8590a1cb078487250638ad6418a562c56d158944463039110956b137455a505982ea07320f6c5b903d92c2e1998b0a9f1b09ec82c44678ad23dd21ffc3ff08cd38161208f8c88e311c470250a7816a429a627c03b189d38ae05d826e83df0f8471541d783ae07ba3b9c02f0ee53c260b78f08a0ab0d2482a5083a1061b6a897c69d07a23aaa890c37b0ec23c5474787f1224144b62c284eb0f561f2432d506989ae41a23ecc4650ad61f62895c1ab0b021aac2bd8560a25306ac0e64f1782de065c7628f16a24f1a8c85951259b622f6423f8daca24702642fe4c278ae2145a5b7c4050b52100c2d284fd0c8213125b5cc2118b20c8c6134b5d8c821332114c24703fd08765ae8b6f043a341c1148b6aa0e741cc0cb4bdf97be3582890c1a5223f0f5c74d511d8a5e070a7cac06f1f29446e88c8d5d0512353a88cc27b050635ea856d0ad0569445e5e58bdb04fe2f025b7cb5d16de345c10b8d40a22b09247675113880605cc29b5111852e18ea887c0f908e2131a716c4e91c5944362b88518a217031c06489e48bf317d42fc51098bbe18242d846bd85da442235bc6b70a821af2884c6210cad441e0ce8eaaa1f706748714a218a8215245104b09961243ec581510580d2048a881c005000e043a87ac26f04e2001c87a510195fe2b2a824c0b520913e360978f8ca1ff3bc41f750fd85ae213287dc27b15dd43e600580e8a13f010484f50f58b3207fa56acad515a1439e05a826e95ab2b5413d8ad29d9f1734593c04103fd2b865688ae105122b5258bc457014d2c4636786e6960f2b2c577828716111d063798740958317345604b01a1ce1a62560c24b007607fa55ecabd15822bb257fcaef051a2c9a560cac104622c5a57ec5a10c752b7656d8afd079e2b7257ec3e50b0243741d883e295eb119434e90b295d32c2487a8b0116212b1e2ac85571d9d2af655e8239045a2bd255ecac7045e2af2573c03901492afe3818ae715fa2c1c10a822d157d2b9e381821115d22bb410d823315ce43cc55e4afd8422084c113822915fe43cc5604abf84221c0c57e90f3157d43de02c820e9603086c58050f584222c245888233046a2b0c59190f380b243c62f1820ea1df013c03d50ed8862141a494c57f125143ae2b38e90a1d3170c32e866a86171ce438f830aa1cf15f436386e6a1bf437c56d50e5841e004c2d850e38d3a3aaa870c3e306bd437e1dc83b521bb15f437350db8b3209da86cc24100b2179c10750d786f20c2a0ecc05103b1435602a810ea1a718b42d850d18176191a0dac19d0ad206d2867c4f10b193bf61e28efc947f11ec51f410780aa041a866c57f0c89432e2f38e3e83d700b40f54d398176017c08747038e062c5c583822b15d92c2e1978d388e071c0c585822f15d11c0e113823515e9033e01784090e06033a72ec607052e3972864c02d1bb1431e2298e28a18b01ec3b28700a1870cbc1928d10a183430419783251a3d430669483291b392ace2728ab2956b134c26c8ab4956713742758ab2a17f015c0c790a2a17b15e434085169c0b04047024fe38af63f8a85dc53909ae161a05cc1490172007a85cc5390b1942de0bd83df03a542ce26e90b30dae148c2958587216b3aa425a50b38fea1fdc3cc8edf096a14842c350b1811a05840c850af979a34541468d84a15b09c413b80b5057942ae01e85cb08aa1072854c6070ba60a7431d4cfd99fa32dc3268cf8a14f0a6c02080e89b3f09dc1594b658016005c0704b5d96ba08ac10f823716b52d765ae823104322d925aecd9f16b9360e6b18d3304f6360a852cb53191a085c63d50a38072) (ReplayFast.packedGroup 6 0x55c388840ca5af293c28752d3800e4b4a7ffc4d31ffd4b560a481b0a5a702ec93a52d1856a1b546fa86a904ed4b3e2b6856f157506d62b481b5259b3a243d3858aa46b06741ec9234a56b427408f527da4fa4ad2965c7430e3e07642c981dca59338043c252c7832e064c02a803901714b1601d92c38b9a0802960c161228146061a49180a57f013c011811300f545be70c804522de080415c8599017609da938cf331cc142be02a80a3000e0422296d0af24e1110e292852d0885060629e852d0302110a95ec60f04e91dc634e83d1033a3afc1f6852f0ee14aee3c98ebb0dbd3c161e8869d1e09482639087e10f0a3edc0a99208a5731314264842b02094ade02c823d014d087e6898d27043e340a95acc6d18e208d463d4c2398460cb469650afa56a42bc1438be2a56b0a341448bcca4e334d493890aea4fb49f41158227199949f6659822f195140962f49024a46f183c13847dd89e61f727a2c56509ce162a3e3c46509aa03cc25c87c71e8944c60a481669fab13b491b46df897612e42958fd4897b03fc898854f0aa6131c29a81cc838f1b7478884bc8383137c94987a524fa07020e2c1c7038a14b429785470a9212f478886dea56705bc0e952b18012001c1c4829904ea169c18f52af8b7a11fc3e052ad804616d423f92ab88721022954c29d22b94a9e65492a587f2331a951c11124aa13bc55152a1948a0bfc87e8cb49e833d0494fc1a71e2d4a761e8836907d54a6e0cb83fb00b2090410747b582e6065c04a87b4a53315a42c44e9d81ce3a7294bc5c70d314a560b991369def06943518ef70b194a4e3c9810d14bd423e399908f0f32148425d41c18b16163429f81c0a523159c2c5528f8f4e3abc946c5672489382e3428e0aa517134c835524d835a4932302c48d0c0941660d390588f8300bc3e0512f8ace44ba7f6cfed09513e561b58f948c2711ac30951518ace45448df52898bf61172943c7a522870f648a152858a561b5a941c567248d447e0d28ebb021a1a8c88f505187b24142940c3d11bf949ce2f38e769be313c48208df10b19450e086914324e5473e05d91ce838314940e0527f87b228ac8a1c0ef228549f62a1858a838303c40e084b8a3ab47543d84df18a4a148c6f8527b89da42e293cc5f324ef109422c511d8cce33ba828c7a51bfb043475d86db0dba152488e476f87a21d9c3b78ef11d763b7c8288dfca4eb0ae48b782b2a4e73aec08683d91bfa3b62938c28b176d49be02282029deb3bd40c3526d8c0e18e2935c38106c5476682991d9040549a634e86ba9f7f10a47df50838dba14ac84152679dbe46fa7ccc6db0fee03d47cc52658d3a1b6a92ec7171de604343d4925ca4c710a4263515388d2454a930cdfb14f948ce275923294430f6451086db0fee497e76f8e8f24bb289c2a187229f371e4c08680f1038e07142968f9aa4b705ac0e352598a7646fa760cec10b1946de07791b6a29b13ec8a6515b8082456a92bc46d01851a36909867b0b621a349095241a4821fda882c0c52209495627584f111e1494e25784ab08d21432928c3e306c543860b990e0a49f159c741524d86320542925c4690991492631a86d4a00312ac25685152001491e3cd86ba8e231c443bd52458d3e490e31086baa4833b7c2c64f278afe3c9a91fc41b0a3148f63bb87baa4770b9471652399d52163252fc0ef14be14b425d4f7b834a3dea809c46909e6404a91bc071024148d60e282cf0e9e1cca25bc46501e212da847c733021a1e643d2908e9ef703bc7bd501f8ad2407a8fccaad09b247e2919c4dd154125d60b88974a46310a429b4fff9ffe3eba917c00b0036059a916c0b701d148ae04e82f7239147e616d91f8a45313ac2728a9ea44f0a0c64c5225804e16fc0f852238ed20faa033c20900cd488617583eca43f0a3465a521989d6486290ec4eb0b19486e19c90e0a4331e9485c521782a63b7280ed01d0edd48562bd80dd0c6a475a909cfd72423379c36a4649821e192407a8bf8a41f04dc0a084fb021d48360b0804a9ea33d4428d520b83ca07841b247698ed23a247ae52098cce3982055c19d02aa02aa33cc6791fe9481e775894ca40b07940f1839ca39314048e44f298d1e3ca2901c1530f0948061ec81c4a3ff03140dd51fd8ba2173c28b51fb89b247e621080f5086507063ce8737038147de3c2818308853fb62e886388f1347d48f08fed0f1147d62b7862523c247ce79086baa3e3199c28e51ef8b4218e21cfc607073d47b62d58638a3d738f425751e98c2a445c142828b1a9d479e20d84a8a3cb140420784a89cc70184731467d8cfa3f5a8f1c0c91739396e01381f083db07b472d8206a3c315b406681b8a3bf0c241bd510f89ee443a70dce1b0241467e8cf81c4a3bb06948904713828a1c4a8edc4ed0245476620c851ea3af11a427b84aca3ab3c4c1f6475584d20e92389c7130ea9474e06381b8a3a3188435b51cf80be04128e6ce7d01c5466624091990d69012e20b8e391cfa42140254ebf9d7e070a808c61f0ade032427481b90e4e1cac3c687eb2021472e0a980690321021e20787d7010e116a8e4c0dd02813ce634f8f390d71471e2b984f50b214716282863ea387106461351c1816205028dfc5670b1142d62a2842109ae42d2219c659086612ea740c56b1d0146f679081b8a3771f243f3515b8536)) (q (ReplayFast.packedGroup 6 0x4e06021802704f24e040f8538d845a325a9c0c73f0dfe39ac03b937b8222010c0739017092e2fc408c8c9e9cd7013c5f88cf7816239aa018c1e70df608b419792250e7e1bfc3be815300d206640c1803105060a345cb8289192616fc30a827919ee4e149bd8ced00864e049c5c07d0002013c088901717e14e06141828d172e185413c85bf0512324c018832f030608b4912873d0e7e1df49c2937b19da24ac37f87d302a64e0424b8c9f087632841218c831cc201444a284ed00ed4e062df89430c4a19c29bdd2f71c9a327c23b92ee99ef1bec0c1832f02a601a40cc8615244e18843658946991f33b463b46fb98e20a0c64b41d984f2426482a85d720a633241088021009200ec37d87bf27021c6c11d938b26f633dc8b48c8f0bba014403e86f90e8607629c5c285181a32746508c97190610e4956818300a24e263b2870100f91bee10882791706189c5d48ba316661c6c11d85bd174e2e545ce843900a2060c03e86fb0eee4e1e3118408a6ef4ddc5cf5385994a0a0c67f4ced99da0a0c64e5031a06230329c1cca1050633da913d22719b51dce64a8c970f5e1dca9c0cb55050a2d12114c03b04514dfe1c58e748e831d042e1489999320a0463940cb9132032c066889091332264063890ea6fb0fe41e1537b99ee10e4676537799b60a1464c5373a6de1b4c9b99376a6f34de45cb827b17254de6143827d18d54dde5cf937584fa32629b9d36b0d9e4dc613c863c8da74dbc9b58279192632ac9b886d30c794dc65cc828118da32ac13c937104f2174c3a9851aa6e342149b4536f84f2039a9b6c43101454dae13c87bf01ce189a9b4c34520a51efe3df828b050a324a3dfcca304fa32d2313cb99175209fc5cb426784ce16fc3df8626a6cf199c83f53659c42147293fcf210f091cce0b18e608dbf1cdc3fc87330f3203c436f48d5a68e37bc515472f8fe21cbc93f41d791aa075a7a5c3d11bfa3d2a843c049210d4d8e656936187f2334a9afceb90a6d3d861e8911f1ec14d768a187070c214d6e21084db097546ce35186da8ea31d443ce4fd78d4e3f5a82ec56f20b93d5e1e88f628f1b0f5412e47279eae1aea35bc7270e561e343f586bb0d6e15148d9535985f20fea7e7c3991f9d012e0b2804aa6af1a247764fef821a3fba9aac5fb08bd4d4e2af81cca6a33ccc28d534f8af215829a6c3e50dcd44be0ce912ea02b3d1427390148cef1a0c33b534ba37a3a0a9a4cf210375024e0498194a68f03bc90053458d122b8a8f9c61523e53cbe3518f2f07aa4d0e3f88f1504b94d062f085fca56b4ad42c551db80e2476a8dbd1430e0e46da8f2c0cb175144c60b68192810f4d042ae85530a0239e48f292d9029244c406a80871e654d062ae85530a02104c06d84a8a01315ec31a9008a67f1304322533d87aa0f644e851818bae46041ce907b067e4cee71e8518a46b03bc91a53398bae460299bc537089e065a0f0c1e503c20d72955c97907b23a944b045b78b6e4aaa99ac577081e129a1b9c32706e54cce1ec8a2b1bde409a998c09f032d4cbe0b6815903254cb625883faa657054c73053298646369a993c46d02112b9e0b98363032e064c02c8ae6886703cc21940bd817a0422992cb9902262d1a991c7650e0201e270fc1711c3d4c869908c6c9a130a1468451ef8b2e47ba990cc9305022e6272dc44d00b610ba2e1c5c31cb525d60b68974a2b30efc6554e8787a2067434e8a250a5e3a1a75bc3e11d6d416e24a863d0a0e216402386c71cc13e366e48dcd0c96373a686cd0d20b63e346a84d0d9a2a34d413f8d0ca16f03fc85b5007835207327c1c22d044234126d9cc511f0636ca38dc2490e351d5e0a583db063d022e0458095003e39548ac46778af618d480343178b621abc33b83170cc90dce1b9875703b948f691e85f0a63f0a9462750c98b7e0a34864512982de44a27e8c0f31fa21b5a52ec56f019249a43f487290f2229740dc531d89c21a7471687c326371e4c75d92851f5d4c660b9835ea48715bc921531794c21e9298ac4e50b15499e93387e8a627090c87853119d3e3a84831530f8eba4c22986c79b2119448635181a507ae4482985d25f0fee3a7a745c1551d1509760d1825ca6131a7c12e53078d3e37b26bbc3f507f235da982d01d07d94c0e1e583ea86a33edc0a983090cce0d423c1c7830b614ace15c8343056d3c8e79192b29daf3a7c3fc8f131dad4b1e032820e9e474b1c0e74ed785c60fc23b1c69f0ec51dbe3b3876f1dae3aec2918f22a60305c404581969def3bdc97fd11f0f493b061b4853b1d820faa97ec3d11bfa3d8294bcadf252e18e27e0c5711c723f0297dc0d701be007a97cc5e31c7d391660a8cdf0666331a2e0c5c11c894bde23d843708114bd613c863a9c8b102c7228670a5e71bac20552f197da31d41658c6aa5df04cc073437999a60de464c52ed8bfe099a379c6f30cd94bae5c1866f17354ba607080b303994b9e007800701494b96007800701414b8e0a2815683bb19740ee52e1842a07c2751c53d1d454b7e3eb801f0116116a96ec5a3063d1f8e30f856f0d3a40343f18794896f1e4c086819d096d12f627e84bca5b705c407d81cca5b3026c2bb840f1cf21404906845b02b61f5c06a8b62a037064c80d8198a2ef06648bb863e8ddf0abc76746278506189a337c1450cba055c377866e8e23) (ReplayFast.packedGroup 6 0x3b3c8b38cd9046e305466f832104f20b14205c0330c42170211bc27f1956459c66f827900823b3c66c81fb06420cf465e8237058b10c421c8031169908de32e827f195616f413c8157169a04bc31083070cd60fdc3e78cd30e3e435a0abc5bd00524e1c3bd87d30c4219aa029cc9702ae32742de80530862009c635861504f20b142058ca5193208dc0fd81fd008a00ec2e68c0d168a41cc65083330472060c495440b84f207642eb823703fe01049bb42c5993208440ab8c9d0b7a014c218802718d609e411b82c50e364c7c11d8ca1168a320c2ee818e858b009c6358157193a16f40298431046e185413c87bf1926189c2278cc8846f08dc1a180331819055e0138c6b04f217640ab8b45158208a41624157992e009c63582791c42055c641823b047e0b161628c9282af009c635804904f2176410183211c420844029843100a2055c6068025030601f437c840b192a0cdc64c440b828a4b2a0abc02718d609e42ec86f280a7009c635827900a62d140ab8457042208ec6418c97081632742ec86ef0de71d4c64c46ef809209e42ec82030dde3bb471446ef8642145419f8c0d192a00940c1814508f74b8c965870e8817055c0138c6b08ae0924650823b1906177402985b504222d1421c818f8be21eec3bb818e846f08dc205445782ae009c635861504f2388464e85bd08ae32842e6871b1d9e07fc9bb8b97008a0d1423f8c0d194a08dc7264457804e31ac13c8457008a07ec1a18c9888af014c5a2802718d609e47108c9d087200a42de81570c2a115c9bb8b97255a08dc84c847b194916fe2bb908688f730345a28c970332060c1998940846f0d1411b8ca488af388464e85bd0082459c0fd8ca50816326411bc337192a1ebc64b415780a62d140138c6b0c2a09e43df8c930c4e010464c81570dde38840fd8ca1193a0d0c21c8237181a325c0cc8183125d055e13c802718d6324c64c81570ea6113e2e682c4831f00a421c840a82af09e40138c6b0c2a1efc313804119324da465285bb00a62d146068025031e327471484a123b20c8419b8c95192e051432e818302ae1bcc38a418f804a084413c802718d618543df8627008232649b48ca50b76063c3b28701192e060c3d7938b192a10e419b8ca10b9a3322162c64d1941063e0128279004e31ac30a87bf0c4e010464c9369194a16ec2058e4d0872189465085cd0406325c1908337030619bc64a4053804e31ac30a827900762b0465085b500a61efc64986271932063c11e8c83058a2fc41b7c125202d063e13c803b26d232943df86271582328471081fb193a0c8419b8343192a303464b865d00661ebc9798e4d086a11dc64f813126d5014e0138c6b04f22b0465085b5007618546278229048e175c2ec8ca5193a00c49bb8b97066e1dca018c12f08f5009e144828319260a345cb8027168a04bc01b861504f200c401a8ced01ce038424b8c9f00a6192c9c14053849a1154973403185120a0c649828d172e009c5a2812f006e2b4c13c8053181a03840188ca1049a4b9c972844f031e14da0f8c3f9077d00c630a922700620a0c0298c0d068e4e1419c8c950642079c37d85bf045e07c439e87d30c4243a2029c0310642079c37d8283004e2d141468b970512324c2df861504f2054c1b787390e7e1d0c3be8457270608bc02984310506009c5a285bf0c2a188c3258409193e114c676405380a6323a103c00f01c1014e1208c83025e00dc07080b117e2014c1034c8f825e00dc23dd2e701c1115e2df82830512324c1468b97004e2d140f386fb00620c841b7873f0efa04bc01b8615049a39ac80d8283004e2d142df81e70c2a10c422a8457191e327c23d84089cd700dc13c80a925ca10c422a80e5191e381623b840886df4b846418e931c0900c630a82830512324c1468b97004e2d14018836f025e00dc569922704f2039c0708e6b094202dc361937c9cd70a0c1468b9704f20a246498027168a04bc073803701c211b430a9227094e15ec9be436f825e09e40738497059b126c28c403185120a0c649828d172e009c5a2812f006e2b4c30a922704f2039c0709017002a02cc0b38577031e02dc0e68031092e145c362937c80630a0c1468b97004e2d1401b82790512324c0978615244e038456980e70aee02dc80b8bf108da4cd4973824119060b3464d838707e60f8a013c283051a2e5c1448c930b7e18540f3827900d2009c7358c8f0df608b41b78031181a00fc9bd8c9f25ee10dc3be90310e7e039c07081f108da0cc4253851319494dee01f813301c20054912cfa702cd0dbe0f386fb045a18547358c8f004e0a0c1468b970512324c2df922704f20c8491287390e7a1cfc3ad87d30efa4bdc64f8133270210242db843119424e34606803f068e4e149bd836f07ca0c0a9c8c3f9060d4e361908e4d194a172419d8c95028a4b2c64189cd848627329c0c279218b11dc07350318222049c0998bf1193e013c86292f69cd71854141938d1cd64e048188183192d4e3e0998302a70318549138283051a2e5c9c68e6b0086009c2df938f03e21cf43e9937b0a2a32929bdd38106724dea9c0c17f02ce052c9bdcc950cba19b2735c283051a2e5c02180270512324c2df861504f24e04606937b271e07c439f86ff1cd601da9c7c515270a0cc464b538185060a345cb8289192616fc9c083210061)))) (q (q (q (ReplayFast.packedGroup 6 0x9e40198c6d17261bec63d80791812060c03e8c690486399c5f6802918f204cc9c84029809e00a42de843725ee0464991407d9812060c1428b9304fe31b401485bd080e0144110807d18f210dc9c492f680fb09e409982cd01cd01e60018027006631ec0298285172609fc6368021046e09e403c8339068e3204190827904fe31b41428b93007e33dc5f68c6f0cba01f49c88243059231a203ec0290b7a04cc63c86eb25ed01e601f8cf717da013c56880290b7a101c03e817f01ca1d9438081430af2145c3628c47022204cc03c843718f1050e1e183f325e1039601485bd25ee0b14206407d807e00a41fe81db1dde059c23b8015028610340708765024e2fb40579018806700840148003046e16f4029828504fe09e40198cb3174e3334020936919f601f43a983430b363904108823b191a0394660832701023bbc0b3847702861034965877481cb052c8bd81670702461203ec27900824da467d8ccd0052101c60c8183066601f466083370a3e0fe4712407d8b7a01f2019c021005208dc2de8053050a09fc30a82790b9a1d4c0728627173a2e0c38d818306420d1419b8bad17364bac0a2803281cb09e42e68753005216f40208ecf19924da41248321066e32a46078cb9194e060c03ec1450cde00ce31287108043000c11b8053050a09fc13c802100662d1c599911516a500ce13c8ac1007632cc5d38ccd26d24c7c0978cfb06860cdc60c80e5198100860138b41004e000c63d827900a608dc13f8c6d050a2e4c126812f2721000e11b840700a60a1413f802704f2000c2188439086a00840198c6d17262d0403e803f01c2405c9738bed05921bba019d05500662e645a38cb1026200c2019c34320aa4c7c5998b5100fa00c6073849b0a2d008600184390862014c142827f004e00846048b3b1706303c123803b025e055a010c02700a600840018237086a10e41428b9304f209fc636807d0de500860018435087208dc2de8053050a09fc30a827900420764018803317322d1c6588ca902620ccc9b584771c9a1dec3e986210ce100ce98f8b331c823f2c664403199724c7c5ac4021800610e4218823700a60a1413f8279068a008465c8b5900622eb2010c003087210c4029828504fe09e40108b4b19522e74018c247007600c2010c237066e0c840198003086a10e421885bd00a60a14010818f16662e945cd8247026a1ebc054840d02fe1894975418f808201f40728b49048e055e05280a902e2064a072c0330b7a09e43d790c5081901f6097813316a100860198003086a10e42de8053050a09fc30a8b99168e32c465381310f5e4dac23b840c800708dc029828504fe009c13c8021000631b45cc80411c824da419083431972102c6074003804208dc029807d050a09e407280411c82459c0ff832106860cdc2cb939104be17b42de840707fa076c0978127026611840cc818f05920bf4107804d02ae2d2c6658c13197600a497b81450005055e0ab8c1d16b2060c11c892e82af102c59d8c110cba055a17ecc0b081632420c7cbfb08162faa072c0e517420fcc17f40e5858e0b2c5ca8bab21962e0203ec0210bda08dc2038053050a009c13c8b9300fa039497883f305fa04bc09986fb168231e42308239147d039623b8053004e09e411b8021050a2e4c03e8bed01ca04440978b410052013c2db87650e0201ec11c8c7081cb09e411b8021272101f609393908043014c142802704f201f4010802901ca1bbc0c78b93168204bc80b82c917d9063e07286ef050a09fc12382c90b810396142827f18da2d1c11e836f0592321203ec23700a60a1413f802704f203942c985dd00fa31b45cc8c85008208f49b48ca9168e32e40ab832106660c9c6078ca702960d640cb816680fb03942ee8593046e014c142802704f219ac377807d047632245ca804126d232440ab832106660c9c6058c870296489203ec02700a609fc142823701ca063c2ee86ef009e02bc2c982110b7a076c13c8b930df601f420492f7058b11dc9778c7880fb0ff43ba87650dd21c040a1807d02fe060c604803f02ce0c841a381571901063e2ee818f058a2e4c5f68c6918fe049c02f90770982192c63c42c58bba09e411d8b9508ae2fba0c7c5dd0b2609e46368b9917e60dbc64281df008202c402f85c126d232a465c815706420ccc1938cc9181e329c2ce814b003d039610885bd00a60a1413f8027058a03941b7818f0b810396162844f042216f4029828504f21be411d8b9517de17c402080b1024e1eec07287771c091be601382c5046e014c142827917262fb409386f2858b08442de8053050a009c13c82c9058a1eec3de87770dfe102423b86f90dde013c03d81110e1e08ec0738b928e1f039c5ca46f98422014c13f802718da3214369823d022243bc5a342c584220b12379c3f906051bbe3358b4304762d02335c241048e31a21b7c27918da2e645f9803b06dd113e108823700a60a1413f802704f20b24163844f0b82192c3358247172631d409783f3060519ae5f98cb7267e32c22e0c27916822d1c5998b3908af010467b444f858a1eec3bb86230b6d0b162de85f0846f16f4029827f004e185413c8c7326ee32ac02082370422091c124823b169a33646458029087217741648bf50162049c0728477247a16da11bc615004e31cc9bb804100a609fc655827903f6) (ReplayFast.packedGroup 6 0x3d12174c24d14e2113c46f89950ad20b84533886510c60ba40a9816102b60fc4536840f0aee12843d38e89036606dc7ae80c50a8e147c27990b314dd147e5b192de89430934538844f11be0fce2b4904087e303247a28e0103650ba6227899502560ba41e1816f05c2299c46f8e79032a29b4073809f05e603241838bcc85d30934538844f11be26540b782e114ce058c73c8195237229b403482e909ce3d1484e909a85c3113c46f824d14e249ec25089eb0f623c4c432886305c23c3c09542e1889e237c1f982e107e2295a260c1630a391286227928711bd113e1268a71089e27ac1b98a670a72128218cc31906bd1286749899502a6407a227c16f10ca218c22780ff253e0732227c24d14e226542b4844f02563c2452b816f07aa1a8c53786db0fee3b7c85d8f1914cd113e2278994891f03bc673444f849a29c42b484a10f623c4c3d38e890f4a1d742478a4d089e295c0d18edd07961a8c8179302889f0934538856909421e94752844e8943093453888630b12162c29c8a6725b21282247c24d14e226542b4848f0f4a16242c5853902c6299c73c84a189ca29b2247c86510c63d04227c9eb079a26540868ebb204e14bc7aa43f3932a237c1708ea513d603bc0ce83cd1dc90dbe0b19356859b138428f424d849a237c166903a849b26540e78ef914da09341b7919714dd0dbe210900d1ffe1e743cc852f0e6e1fd481386db13d61a8c17ecea514ad0b364ca8111039e13bc17e82f307ca0dbc46f812b05e629b407382cc87cf1a2473042fd91be16442b98a6d132a039c58a42c59d761e4c2709082849b1b941e7812a839f1b941f982fd0256073c12683730dc20b143b8902121f90b167bc80e711be0b14899859114de133c28f42c59ef2163c162437381363e9a126c1cf02563de44c7824d1c2e14142ba89950c7a187c67892a109a62642126c8a31ef2263c09583d109d2102c4c884f90606152a0e7cf79039e263c260824d0aea0efc42b8994849b04ac24788a31ef2263c89989910dc20bcc98e8994839f123c7bc81cf0336093446c88b70ada06ac370844e849b073c2478f79049a05bc4f283fd0dc227aa126c12b049a4cc487e424d81ce04ac99883e7049a0c1c88581ab22b1073e7bc848f0942133c27c81cf06e604aa0e7c8d9116e236c0b781cd039e03b41e2906b0f321fd437086db0d3a237a250cf79091e039c2c885750c7a0b1425088d9116e46c466d85939d4a0efa250c69d02560ff44f2816f039e0bcc1e28344858b237c1628a6c891f1284247454b85e632c228fc3d1081513067528962894305bc78c448f9c2e15d404d8f79106a20cc4f2848f13ce37dc03c91ae891f27ac4b1847b8ada11e6269861f0d3a115e934931b0fc1113e46988d901ce0efc46f863d2362418c34f8b2517c61fa42a5846508f2236c27c8dc688171b7c07881c487e740ec4c686e114ce0fcc46b82f307ca102c1fec61f09d229721f9c98d0dc2299c1f2856f10b6217417e8ef914c618f430f8cdb07863d0493489e325021f8217ec6e502560bf41fe88d705e60fcc205ca630ae616441b7c4f506dd0ff617e83f31df2298a1f9c2fd0dca04ac3708a670c3e0fcc1fe89e3097a299426982e30cae1f0c3c98ebb1f5e14ac7ef43fd85fa1b8453389370dca04ac782819d13190fce17e86e114ce187c23b863d0dca04ac46b82f323490b3606482cc86e70bcc1b7c645060632da1a2cf1d0db50bf67bc86e5025615c489985911c2e133c07386e10c7a0d1417e836f05e63a9c534877113ca05ec752902914a61d9c1f8436f8ade04ac31e88d92362336c93483bf07861f849408eb7116d0d1631e812b131e228c17989950c3e469217ec0e7025629b44ca88df01920bcc166c30317310b162748b1484bf0b8c1b68f4a849b0c1c87e8b98848714f4464423781e2136c210816b0e623a8a115d08520a507c6724902483b7044474e4053833a03bc02941d9833a119c73f81c283273804562418f9bd60e9a0abc24521e5050e646822f18d104661a2909881cb168c18f835e80fb00e47f4407981363c64980819902da4242029c2e50192467a027cd4b045634fa019cf8316d100c603a8f6e804f01bc523402581e24a4c8d54021a572042a001c043091d00060138053050a00045c9800318ee09fc6368c7304f2008463c8025024e2fb41fc82c918d200a43258c7a8053090c17f4025804e014c14280011726000c63b804304fe31b46398ad104f233dc07380e1094202dc01286c303e100961c392f08003000c029828504fe00a40008caf174600946748279026601049b48030804b09e413f8caf050a2e8c88a864b19d500060148053050a09fc13c85d9009238843a9820326d20844190833700662e646548cb9181e329c2dd865d028a0004658864b1966092c11f8b47190a060c012847a8003012413c85d904060c847108211092e38a486386d308622d1c088866d0306000437f87d48067012413c85d904060cdc710821126d21d4c1428229009e01e40108b33173a2eb45c18033173501e66658cbf19ea2d440198c16809f09e471082490bb208a40248203066e08449b487530c96306467d8cc116a63334019c183028a0dca014c00300a609fc30a827926ee33546558e2104923364010864b19ad0086099849701cd000e0108003046e014c142827f004e)) (q (ReplayFast.packedGroup 6 0x2f3a3dfc273018209c40d785608c4f1efc3134c658dfe0a141468d0a98c302dc7384c4f989e31846b983231a35318619883271a21313e6be8d13065635b2614cf331cf116f66138e691cc1062e29e8f711de6062c21f4409867e4552017c5bd005e1022084c0bb02112bf62cb8afc8ce719cc3324c238af612b2610c0011752328c1408c7c983315dc7934c178b9a09242fe47278ad24b340d944858a8e152439384849817068c8084bfb8d22146a5fcc1a30ade46f47db4b0b961645ec825437986f232f25f9c0051fcd009e0aa836b004d2fc6272930d20c52fbe922930f0fc12e8e99c933a96d32e8c5b44bed84160d8a5f5c0071f992f1696d8f8e86cb17a41b24bc1a48e161a3eec40f0fb92a1e2e585c90a2d1bee2b48d2083bb1bec0ee4713a3c22a1a0eec5691e1505160a2802b0e2607725dcc785207e4c1a5d1cba31a992ebe3428e60975b1a640ca873916152eae7f6863c974708c46824ba187963ce25cdc1f106c52e5e00382768b9f18042e786c70c712e5621885fc97270cfc34c4b918bae1a625c5c43101512e266c28bcd050a35425c0d1e9222e09f46ae4b77a3d235ea5b7cb6f050e0a2c13e8d0e96df2dbc5dc827b17892dbe13f8289175d2dae13c830296c738a499c851696bb0cc49944b59833a1a7446a4b538026006408244c38afe130c2b04b0b9b662c2c612833118c12d2637386970da92d16941858c96874de4990493985da24e23b7c3d10edd2d0605892d287930f2477b40918a0202422e2c32b21d100d62e28034853b0a7472745c3845a170a375c3370dd52cfe0929186967700ec95b4337866e4ac259cc569259d19e6356867896672d743244b2596de19221cfc2a722290a86150839e85630ac484f4b178aee382a346c57b0d192c562bd9212841b07841064af58af2400252fc4e114bd2b4e2bb91d894e314e490e4a6f8ae2469a206c343008a059a01ac035081929b636b8f1126b529a60ce91d294cf00dc80b4a658d5a3fd208cc11926c9298e19d838b029e388a28fd37f1c0d089e69382251a05087e144828b1725084e2bb923e809f013c109821f0436088c68b404f8a3e013c113822f1a81147e6818d01046a341a109c2130432147a52ec5810ac105e60f18007003202ec0bc4a5783fa07ec2cc800704e9074671581d0949b369463283251b71291e5bb8b3f064a2dca51fcb8b17220c9c5c441d183a206a413749eb827a2c5c09b47bb86521eea4f3c3cf24c9265600f81711f0125061ec8f98927b15a43774939818e047a1a4c5170692146249bc52d109924be2bc87748c931f3c324440b89c2102a3dac69d0e2305ac99946df89c21b7a324c7b50e3e211c38885a90032169400986489257000465a44798ad611e23dac71f0f69215695d8854908703b495d47b591a61ed438884dd11b51ed6388884311b21ed246fd0b925021e9246dc0f507b2423c0e248d98aca2bd246bc667249d234e4068714919303d4900488ba0a2162a444c3d91bf922062f789388e2b1004006801d0aee145c38a887b8aee1462437cfad0f4d21960b5819d2009218e0a9866710b5217675086ba90b749fc7db43458d460f2c1a248578d1e059a425d10d20aa309a422c401080601a4038928910f51f4e2b287d2906b30e461782bf18511dc63b88c21064e0cac611472387ae069439187370ff246ca419c3d5261520a60798bf8901b24a488947d58bfa1a623ddc32f19751ebe3dd882d0ade1eba3ddc5670f751f4e23291268f9f15f488987768f7b0f2c8d947bb8ad21e723d7c4010f5d1ed6200800d003a006400990bd10951ebe85e888e8f3b100485e88308eef1004006801d221a309c38ac68902cd1c4638a87110f391dd635587748e231ddc388888110523a1c3da47778e2a1ddc4068711110210041b4886f0d12309a38ac777101a1c4444088890e2a21147ab88288e2b1c4444087af10de2b7438a47af8f5e222c38888810eee2034444853b237e1ec4789929d0f6b1c7c42247af880242f23cec6e111151dde3bb88890afa444a3bdc4cf26b9130634484c08eef20a4388888108021c7c422912f217a222a3bac581035640aa3b9c3b5208d1dc66108b6b064a0ca469647438afa44ea39cc24b25891cc69138c728e231c7c4228401217a222c37288890ace1c4238fc5810e2b05ec89d471190521c3e1ec90fa8123036c04881408dff2ed45e0828317b51bee84e8fd48df315e428b46f3808a0d0c0fd45c38662170a377cf0302aa3f0a375c299066e0e2489e46e9852608a208ac11516651b6676f92908da746fc29186d88d8b0554609467ba182315a338cc150cdf060c5a6466b8dc609322eec2fb07f517062bd8f268b7705bc7fd45b79d4a0f544c4458f8b0a26322bac2e30689014e27480528a9738bc71c80a08a3f08546bc44a18cf63f5a17ec6a323b90b86370824d849a0b8449e82fd13d63b844ca42fd89420bf225bc007040512864ca82e11ed624f2126c24d14e1113e344851c85d30c6c1af42e1889e237c1268a7105d227ac2508a6d09ce3d143d282e114de12dc4ca42e185c2299c0b98f8889430ba44f582e114ce26541268a710ad239e40ad816102a615dc207844f11be219443184a10b1606d43d280c5021a1e4c28f84f314be29ba250c44f11be09342788a7085d30b84533886510c61ed417441938326) (ReplayFast.packedGroup 6 0x37f630f873e9bef1fd43e4923a9bd705c40cb4dd9a38204fa6dec6230499320e0af8c8298ef444c63b4db9a50e3d126d9c6a30ada2172530ca610fc121763e5861f10b91cfe172873e9b573fbc390405387b2014a6d2c7f10fea1bc43cc918e9b4300ec1594d898d461c426c2c55b0aba0e826c0cf69211535fe17c8d529af3068c8f0478d8eba1e326bac69d1a8935be1d58d6985f235961ed83fa9abf0f6c75a4d578d3a4cca6aac34f0572054c8ff4d5387be0fea6a8d24323761af26a7c3f506bd352e6a58cd297df068c2b78bee9a970fdc6554d458ade490c79091d29a831084219c2e5086534fe1728d7e9a77096c8ab4d2f834a23525e0c5670d3e2f02696c52118f1349e88f87a5219e14942918f369a4304ac68fc6a307aa4d0c74f41459a3e3a2478a8eaf07aa051268fc7a70fe20f54369434585d60d125a2c4eb1689346e2d5801e9a3315a42788d179ed2162a689c09b2245344675e92909a1f037c8a746ef87661bba495c6cf12552e462e68b90975b3a247578bac9a1703bc27882e5018e4ad25d6c1b71d06054c3338bac8db31b643f44d098a764c5c8df4d07879e3aca681c7a725311c3e2b4870e9a030f646fe87a5253214942918735204d2bce06a8af299f7125c15e4cf7818e06ca67acf691bc133c62a0901c99db0b8c97e414583464c1c2b78fb70f0a41147b281448aeb1a74261c3cf0ae90d261a484c296cf08645b34937857a33b4159484d909a24dc15e8ceda3fa45b249bc63d126d33ae873852c86b70d6c0f843499c520d22674d0851fed32167528c8499cf10843e6c3d901ea1f325b1c7ed0fc11e2e34e856b0c3e119498d878b0fc24662440c53d00ea2202261d08516c6455428d419182de064205ec5731e4d01860308561098602f20ebc573238e4c9c2b0403583ae00d2426d05705662132615cc2b1a89319661d8d7d065a35b237fcc651aba1bfc1408d2899bf362413d8d68999b39f49164cbf997e34c25f4cccd17d20a245ae4ccd86460c9c69d4be9976634441458d1e97ab2fa41968bd499971aac1d24cc18a9e154c0614cbf9ac209ec6c04cb998e632d664c827b195532ce2018405098a1922658c6ab246d32a605a8ca884eb02d413a4caf802e43e2650c3d519412f0e6ba8c3d064a35ba5c4cb89178632bc13e8be2995f35945e1c28b04fe2f0a654c03701d116be1998c80863b16bc00f831d0cc9327e525898714863bfc4ee48cb993e232a653cc2f016a087a652cd6d1a3a0a246ce4ca38002333a650c3d9140131ee0f090b70c923822465c8cb1a25310601f80410ee130de0f482e71a2530c60fd86f3190530be0008c31185e32d2618c001194530be13d8c7c843f30bc10f8c7d050e2ea2617cc6d243e2e625d8c03714ce4ba25b7cb6f176109be1378e2b017e0732115c5791f6608ac37c4bcf807608f40fd4bc7978e30c46af832d1aad2f1e5e38c37064a35625e3c333064e30ba5c7cd55178e0a2c6b54b87970e09f41428c40970f2e1c13f8b8e9703166c8bd44b784e209bc2cc84b6866f31ec19b820296ef2e045bb4bbf8456145a0d8c14f03612ec65e78bb1051a34225d8cbb105062efa64fd11b1a1609fc694467b851243048b1867a993b0a245ea832317b5325e05c8560983f17a42f0804e8653307c64b8c3b065235b264bc32f064630e260fcd132186307a64ac01500120382644c0b51ce1321e1458d2898f716642cd8fa904e91d062e687528b8b1d042e24ba38bae33224ebc03b03f5232e88c8d4e8eb70fe465a473d8bc60b1e87b8fa682870b1c0a18c88858f0b1c666821518f50b1e10c822318e107ae0a987b2805b00b41da81eb1932232c1fb82f51da64cf40bd81d3058e33748658c8a86e313c48018de083d709e40168321052a0ed45cf829318e607ac39e875b198e0f941b849cf8ae61642465c02d076a0fdc66948b59bde3b623bec1a5191910263ac84091df60d04811440988121d666638cbd06460c9c1928cdf18e64ce460a402d87ee00b22dcc5a31ca100b617a8c87005a16e475289ce8b730bd401682f9119616e44bb473fa2861cee3e186568b732d643718a2e805b321c75282f507f200b466982f90b720a545cf873b07b222d406489608e77334c1ec89d68b730bd41fc8cd3193233741638c8b21960b2c5fa402d990e0fe417a802d1df60a9c15482931c7a16e483d8ff107451bbe35582978af64922016cc8706ee0fe417a82970aa61b8c5d18cd30dde00b495546ef87f20a5c17a86e319a6321c1bb80c50336199c64992ab0ade4d2a2dcc55d0aa60a9c8f54297990e0fe417a82970526460214bc3f9190e16e41d18295052e11dc6638c73173e336c19790c9182a1cfc28a877d006a33522dcc3f919a6199c643837705ea1a6c35f92ab1926331c639832f005a15bc35c80c506eb1fa439481b2805b0fe417a8c9318e6331c333827907ca1b9434b8c910ad21bbc5cf8cd906ea00b42dc87590e763762649c3d913b532461ec89d88813323c7228e2300121022647c04522f6166c1004c8d8d462352643c2f526c2321499e4c5b9b5634bc6438331065e36f41a08c5a990f36ac69783231b411d8e0d18762990b41bc0bd81d31e9a039471f4c83811a066263fc5770a2d31e607987cc98ef05bc7914c6b8ace418c2728f4698d313a430f8484979f2dbc68c8d530502))) (q (q (ReplayFast.packedGroup 6 0x1c5c38c87931d12396c25a4f2f8d3a3fe436b85471f5a1fc25cdc17b02fe1ddc1f0920b17351e2e269878a98bb317403e8b7a97372c5c0bd85710afa06ac5cd4f17835638126f6c31b1efd1d563aa86e30eaa1b8459483eb0256282c0b78581110a220c78390bd0d023f640ad869915223c5c2f68e111d3e23dc95187f50f923f82594c3eb0dc625623aac3eb0eaa04ac594893b1eca27a2594c75507d640ea3aac75516523cbc0b98f511eca28745008ca10ade1a747d38e9f0fe23c547578ded1d060c24333815786c2055c34c4f6587be078463bc58118ed3d461f58a91077a0fac5588a7f034615bc0b98bad1d093cbe1f58959129e257c49283d502f60f7c1af8309260e3ba678a8e858fe23a7a594ce850dce0f6c1d5817306c63e9c1fd929b21b22ca42f44e859d4a24923aac7551d0a3ba437283eb089a27ba774c6e502e615f41f583bd089a27e450683e307aa0d7c184836318b61d8c74e823f1f0d3a161f58e850dca24fa742c7550dca0fac4a4895b034615bc1ea8e9f0fe23a2478a8eaf260e3d9474147558eaa1b9475283eb141a3a141a488bc9d0b15bc75283eb107a21047cb8a0714cb1a742b781730afa1d0c1e286db0fe23a247578e830cce29947a88fa90d311d0e0b98e150afa0d7c1b1831b0bd201943a147558dca0fac752891c8deb1bd4945404b861e12841dc8f2900961d5273ec64901fe2cca0acc15906223eea1a8c3510fe1311e0638ee88d4b039c2bb8c4684cb1a94132837c9a0f1a749214c8f9e5e253a147c0cd0c460a3a644cf551d0a341a0e1ce8f038521363d6884c94df01f47e040e38ae239f40718beb14dd10ce27084328d0f1a1c7e5444d9d4a113208cc6f302310a7e14f8c8894cf0cf4647402f88fe00ba092c12514cd022e902808a83b711dc0ed46b78ad61ada03cc40100f125d6299897494d315bc53441178afa3de48e381f0822b410c992811702293fde73c83471dd5063e0d585710afa0c3c0bd83e103c2063c33ec6ad0cf90d9600f81010f45063e1b2818e90973ecc4254ff586720cec7304ff18d22470a7f6c16504253ad60ad924c80ff01fc80640bd817a10ac72a41ad8a0615c423480bd233606b457991e71ca91d5635587551d693d6626f88549e030afc6454e5b8a8e1e82512c4e5259a4782426c3b90c563ca21a4d1c5232e3be42b8863f0dc215f40b98fa7226a289470a8ecf026204d41a483631cb60f8c60f8381109937e607f8df8944b15c42be8e17232e07c23a1c57d14490fae3a18f591e020faa7e6ca651cc2309c023857d0d3217d47f68fea8ed305f4104836087d70fac3b481531d2528963c18e8d1ca91d8e2b7876287d715d47e68a250d02249c1f589f6831f1abc0c785b09fdf15c4730907d20fe051c1b04fed9caa1e0a7f4c0871c091f7e04e87de9fcf38449a04fe58d46477418490e09fb315e43408699150e4a5485e84011e0e19e41d986ef1bea39a42f9862a9faf199c7864fd58c9215fc89d4e439c5e390a243c625019a47d482e8547090d3a360b082129cff15dc27b846918fe3c9c83884011ca9340e2bb8eed20fa41fc0a3835e9297162c53884e5240e252a0ecc46703b23a242928d028e873d643708f591d4a39fc226c16f0ae24b0431f8e8d0b021d0c94a8e931f4e38540ad8441089a07c472d92dd06c139fe7ac8ea50aea39fc76b876902a60554730868914ed35062f68d409f871ddc7e14fcd8d1228965128e609f8739e49178e0497370f847cc8b9a9c0b13fc2078eeb0cea1a5c93b87829bc71a249a845498356160470241939e8a0fc40c98de30f4e054c2a484071d5e47c435c4de381923d140c987a70a8e1dfc6f14fa98bc21e0a754c5e90f072c5c2bb86af0f0513462688ea920d93e6679392310d5d105e20b851c9f2f032463490109f2319141de8cdc9f1f191466e4f818d123e5c7beca870d313dbe344932a9ea3154c0cd8f509eb34d345128f069eaf397c5cd4e099c121e921f5c15506d20f3c91183ea944b054c3b443eb944a0fac29785231eb138de84086da9a3747f471b447582de3b142c081ab0d563b6496d85611a3611d27a5d29522263e02754cea90b153d1e26386488fdf3ecc3f7484f880e213a71fc61f1c7d218e73c88631dd5367e711907e8c5b18b46cf4f398a0249e279bceeb0bf93c8e71a86389c9339242c84f2189de048a78ec28b18353c461878ed306ba09ac2f490e49e0b0e0c1c4835e9def3a741b14ee9819a23ea772c28d173d3b763d88f131db511060b785810882387c00f4edb879e3b6a16ec36d05b938167028fa49db303fc8944ecf9d3a0d8275acf9f0c553ace0b88083032d3a9e2bd8ee89d431a64122873c882318cc25584ad08223f6239dc4e1058a1cea74ec5370bd24b1a743c4f50c890dd60638375248539fe76b89509cd717f4027475582fa1f9472a87548ed30b8c1e784c30ed20fb2733c20b04a133ce2828cf286a33a2478a83508c6718cc8694e518ae6393e27a8f908917122c24d85609c9b0ad48c582b886a33abc1a84e498aa60732722c3b305fd060612184ef030139062f78658910313644404e3f89ca195a712c61f0ca90d4698383510f09369623284d30ada068c74f86a31b49382e079935a8f8f0b943e344b989c203cc32b84b9023e18547be4e099d76279a702c0610a6d21968c88fe510c9) (ReplayFast.packedGroup 6 0x4ac25485bd017b06740df83eb069223e437680bd191a2a4a05ece8d02e6385494a857d22261d0c1e2840b11aa2abc34d80bc8b7b06fc1f5872f069211bc3aa856f07d613547cb8a8c88df06fc1a4869d0ade0fac237885d11e511be0b98e150ae215bc94a857d222606743c387911f12187421585bd0cce1a1433a8ec30d5e16c43f4846f0e5215840db8e5502a645022dec5711efa16f23c8c56f07d63e5c5534787833a1202397c3eb1df21c741de872f0eab1354474472f8ade05cc0ce8bad0e5d1c762be9113252a2992254c3eb12b612a426a894889530fac4ad8719112e1a742b784a910ba2552254c3eb1012202c2be80dd035a255c38e8fe912a506b658b85030ae215f40d684690abe1abc2548f990852106c8a3471d87d6256c34e84d919cd1c662b7819d07d612047cb8957238e2552376c05315551b7e8a187208cd30e141c5835e89ab447c90444818dbe296c52f852f0f321fd47ef407d92ea065a013c0270dc6009c1f5807d034f1b8453f407d87d604ac01387550dc2282c03e85790b0205fc0bd8f07217a1a0483f85370d320d841af8449150e0d6c90a8e6880fb1d5401386e107d6282c0bd85790b020fac442888302aa05fc03e836b14763c1c85e86811cbe1a647e5853720fa2fcc2fa8e69085e069c3d68f2680fb15e40bf8cc718261b2c5f5807d0a2e103c1f588f7155247348f1407d82fe0fac47b8aa300fa3ab20d0c07100de28d2035cf251589009e03586e5004e27d45258a8903420f7c9ac88e502f60d7c184869d1d4a29d41ea848083430f7c0bd8a890d3a292c1d58a7503460d7c18481a08903068c3b1837b1772199c3b08f0d0e522b1454243dd87be3212013c06b0dca009c1268a1d07be0f749ac88ff1d4a2a7420482f507aa34fa1eec3df02f60d7c18483ab153a068c35181a187aa3ba41bd40278eaa01ac37281a113d2009c46282f90d3a15bc0aa817f07ba280424084d50f0a216c39586670fd61a6435d90630c2a285406e857718fe0af483f8a591c79135634e8155078a3a140d1856f1d123c5475781bb06fa1aec25fc0c51a7512061ee817f07ea28046508e9f0fe23c5475793071d86418c1848667064e2854776835f1b3205dc195840d1a490f760138d6f118906261d58d64804f15bc0aa81891402068c3c2885b004e1c9433389d91ee23bcc34c8e5f0bda284403884ef0886090a0c4c3ab07b606220d0c1a107ba23742c0817b07be3a941af90b720de388c7ab8c8487bb05541ee8a5508af05ec1ef835f06120f545dc43dd90be21842c0856f07ba06ac0bd8ded06c63aa47cb8a6a83430f7c0d0818983120fea162c57720fd06860bd83df06be05fc0cfcecd1d9241bc531907c831300b41b58cc682773f1c12140e386c637b4754406b8eaa1b9c1f5812b02fe15f407189ef141a05542b7869d0ae20b1445e806b140e187c3c586bb14121f843f48ebb0e521c743c887a10336151c68d813b140a108c52289d306d606140349067235e1a5c7088c57028e41f209dc3eb0f16282427e861f0ade27bc0aa853d09c612042038c270d2e374421c818700db14bc7ef406b87d627bc16288bd107a21042be817f00d6281443180871f8627e2035c3eb0d3a0b1445e8b170a0603742b8856f107a21042be806b141211a472784a90c2a106c35d87e90e523cb43d089f903363e6429a914680d714f434e856f02aa0fac41f883b09b21084797852f0d261a5438c8189030e0dac034806d00d6274c17b813b01da24d439087e10f423b0c35d819f034219a437642c587d615bc7cb8a071ef2471c50282c51411038e1f580e3150215bc34e84bf11c612f477c8a7d14f6134c30f8456897f0fac540856f097e3e5c53d44bf87d62a0434e83eb10d621b4540857d097e05ec70a841f07d60444540856f02fe29e429e807109de13540a98b9b077a317226ace61221a199c20386b90f0e10fa25fc8631e2e29ca162c4211cb5038e1f5812b058a038c47c84bd1df23a945578aab1b4a2a4a071c17b1c2a107c0aa83eb097e2aac06481b30e421e4c0718f89155e13547d740e387d62aac064811102fe2a9453780e3233912fe0bd83eb110e05fc3bb857d162e12fc1f5811102fe0554552807118ba3d4675283bc98bb2d3403e8c14858b0fac09582c518ba1a747bf84bd1ea13dfe2b783eb11e6187c35d87e90e523cb475288e89ea33a947c84c5d82f605fc3bb857d07d63be458b87fd082a12fe7cf84ff1dd619d47c3441587d63be43fe8b1702f605fc3bb8571082a23d47d48fad11d110561f5817b02aa15f40bf84b303e23dfc7a888e8858b05ec70a856f02fe1ddc2b881550afa0fac095811118ba3e5c25f84151f3e3e245538fbb151a068c904885b004e0b143338a37078a3d5a7ddc3eb10fa06ac7d286af00c112fe2b78f97022205ec70a841f02fe0fac5378a9f00e213bc72d8aa7097e0ef45a644bf9f4a12fc5a84c5d82f605fc3bb857d162e31747cf84ff1dd639e433a922f1f0f18cc2d8846b2669317658b817b02fe1ddc2b883eb18ba21e47c38aa11f522a2c7d6c7ed24113ea62be81ab1f313e1e0bd81550afa05fc1f584b303e23dfc7a88a8a9eff05ec1f0836298bb04440bd8e15083e05542be817f07d601c42778b9b077a317472d84f5151e07c47a8c85b0cce3fba72dc4ef02aa3cbc29782430e33)) (q (ReplayFast.packedGroup 6 0x3be425e87a10c7a19146e74213835609e442585710afa202458b8f2303d62fac7ed875483d7309462f821305120a341418c3d171a384c61941c387d6070c0f581a78dc6069a16acf7513e907ae013827907823a940e180bd03d62a243da89f483d709e437283c28387070c37180bd004e09e41e081c307f20f6c0f0817f03d60c6416a85ba86332fac1ed8eef007e1c540b387e5063116ee13c825d9686087c303929683d702f40f5802704f20f040e183f902aa303c12e8c091f662e4443d8cc90c7a3c745c1425d864609ec6088389181907ae05e86c5004e09e41e080bd03860f6c0aa817f03d6051c18c421ba3fa3c8a0f5d2a7182610340b38c71007e0a1c5ce41db892218f20e1c0bd004e070c0aa827907760fac75282fd1415070e13c86e1078504761438c86817b009c05e811d03d6347c53a411d823a076c05e802704f207ac0e1825d1eca05cc3718fa7226a275c6508c5b07ee086c5198bef1481086e0f4831b1a46086c237452f93ae07ec022819888df316c1fb8d14870742643f781fa84bb076c0f58383004d070e0f5811d03b602f4013838308de0bec6a98925129e0f5c35181a3191e14bc12e81c30ec111be4a783dd124a0f5c4a786e317de257a1c1c2790dc60f020f5c11d03b6009c13c81eb07060f6c0b983731f4e44d41b189d722961b8c94d8e9d1ce6165c31c91008437086c682438383b607ac784811d017a009c13c83db02e63e9c89a83630106275c1fc820f1d3a0c6c2f38c9116550c6e55f8e9c85ab2e443a941eb83b602f40138ea5124a1b8c38c895e837b09e4237411d83b61b8c16a80bd004e0474623831b037a07ac47f41bd833a311c34e81eb11f6417474987e902a61ca40de431b817a0b540ed831b0706287218dc0bd023a2ce40138c4705aa076c34e8f651d26231450a815320ba1fa43948c690379047616a81db017a009c18d88ff0706047450e4383911a223c787431b804e1c6416a81db017a0c6c40088031e1e231218dc2d503b602f401380c70d3a3d940b992951f4e3a4c01c831b1d26054c7b2856f1402068c9a492428637211c1ed835f06c60c6c02c8e551d5215fc50c857f05b203cc0858acf21b22b320f5cb39033a07aa16ac1db0dc602f416a895d12be0ff444d42d5817a226c0ed802705aa1e441c142d5817a0b5449243838dc6257a16ac1db0aee3a941ef817b06be41bc6cf41db817a009c1f5895914fe0e0c0ed85bb14160fac55482d515620fac554819d1e0e054c37681bc8b770fac53f8aa905aa2ac4066888504f216ec51d81e902de3b14858822b1e0e15e4074815b176e11d41dd42d5819a0fac34e862520ba1fa43f387290e9a0b54505819d23c10b561f585bb147607a416a829083b7009c05e83eb07062aa4066827911ee039c5cf83c30d9e188c0ed4383817a0fac01389590e5e0e0c505883f07d629fc13c822b0d022c5c41d83bb02e644d47d38a3b0d3207a46898aef0bc120ee1f5888325b22a8c3408e8d19de20ea41fc0bd07d625640138383141623dc08ec173018e450c16c80ef0e0e1c8408e91cb036520ee44186810d5639fc8fc473587b21cd446441c787b203d40e34383817a0fac4ac816f0b020e0c7628f4a870702f41f589591d1a009c13c872f045605bc41d83eb11ee031c13c82ed0d6e09e4181838290771604352901726a51cbe37380bd8dca02f236fc32317910d263c98e0a817b009c39786e1017907ae36f81b8817b02f40df8279078620241a48279033a0f0c31e83eb0f42212c69a893f12b6255406681eb037a0cbc6d8480984f20fac40440bd9df202f238ec95b0e331a7492188890fc102f638c83eb017a23e434e92430fc21c7488f88e8817b02f43c8c19d1ae91c661f5895b0e32225a397c0270f221cba404c0e70b7a18f45f187a18c42188c55547918dc20fac2268a0d0d3a18fc26783491aa222f23aac3030a591d0e31e8c5e8e5f0fac370895b0c7e133c39788971df213f44aa878b12ad1cbe34e8d508b7b0fac2de46b786062f322dec0c7019a23ca254cd3717ca0a046b3446f8a5a415c8fe8e26870709e41dd86cf1e860e0c5b741eb8c4a1ada013c4a908de009c0f586e507b2419439b87f90dc61f2c544446f804e11bc0f54177a0fe05dc83e44a9804e07ac25483eb08de29fa254c3eb08de1ed43708a8088df055417ec16b07b24ccc2a08df282ef05dc1af41eb804e11bc2de81eb149624ec2548a5507ae1b8c17e824c895305cc1ed83631d263e9c0a986e3049a12a476186671d4112a62b7819d1d8d07ae2de846f004e12a439781bf19421b8c0b9819d0e8607ac54e86a314561fc43fb8f151d1e0dec7bd830911fe0d8417c91351d3a2ba452041eb8e861d540f58e928eab1a742b78173033a3a4c0a98b590f9623b43f882f9226a3a247578a3303761aec57480c50c2a3b3c53382bc8e8705cc3a18e930682353a3a1c1730d320fd43a18363048a3e9a3a1c1730d320fd439e83628e5f009c23784a9128a2ca44a7872f12bd12a601384a90b791cbe1eb82fc89530f6c1d584a88b7b11bc01383eb025616f44ac46ed91121c822dec6e707d606fc7ec8a91231a3f9217ec7b3223e0bf43f0832d1d8511be370846e89530f64669446f804e1b9423744338bda10ca237c3eb095224fc54083eb09aa29cc23783eb10d621b453244a987d6) (ReplayFast.packedGroup 6 0x22f47568a04822f2e7414786b3022e10ce75b83be822f15cc2c88ae904f2133c8e38f7908ee05ec08b88f111ea14f421090290f021f844408ec3119a199c0f986990c8a17b469580350879045e0bd91c71ef215f45a580710342045c29b8aa103e6095420f8432973b0a3c77c8b9c93c327844d24b9d95d22e741b7890a976f29849344b9d95d222a47bc8ead135d0a3e1478ae90dca2e745db8fa712a92ede5ce8bad033a1a745b087e11d762ebc8fa812a975f0ebc5d78fa712912ebe34e83d70db52eb63a689b0973b05ac3a68d5713612e6e26a8a8c8e9b29845b044879bb612f44aa847912ad0b2e2b78ddb12aa3e5c44b428f8d662ba437284870bce112c50387870d3a2d843f087e71d761d345cb89f9075e04ac31e80cd17b60b6c36d8d7b051e049c1658c00972f281c5b087e90e52480c1f346b7875e18f435b444b82f6112a2f3c969136212f430f87910d3a26cc2f387e0890f1b945748b8d17360ebc5cb89f9090e22f25cdc6b3025618f407386210b7a2f6a5cbceb716c72d8c7d68a8c96c71a742b7861f1f2e1aec5b188e8971b1b944b489b116c21f8475d8eb716fb3a7c4d24b7b86720d7a5bcc9e711592da631e80e723c9112e2be85711f021a2431f844b0d312ba62ba8ae893cf2cd43f889e696cb1dfc7578e808d7b138435e4b618c3e1e4259ac61f1d5e1e42594c4e11f352ba637083eb15a733b44b98ea507d62b3e76b89ac8ed71b8448a418b83161daa566ca0d227e2a4a55dd1430ece3b6a156c49d055910d621a8aba956f18047324a838c562a0a415cab710552aee6e28b7b087236fa559c7ad0cca18aa41dcab310752ae601d8200956f0fac4414405880610147a347bf8c0e1efc3c74ab5801e40f2542c4550bfa42fc2f0427187b609c23dfc6ab0f7d2a0e5b28de701cd29f66998be10502358a53dc899173d29d611f8a74911b22346c34a5994b22d3253ad0f10c1301943044207800a081a535c27904e529960208c9502ce2b4a52fc0b5053640e252dc0711699143e218850e94b32e7c0898bf4949709e4070405b80b6232203dc05100f528665de8bd904422cd2508c1fd03f61664826498b8aa2392a305c553201d18260318536886f04bc01b9148842f182432042158bbe19143208fc90c163f147234033842a00cc6a44215842a085c7c18d22842b2d8410a8b74886b10d46e0843b16f110d621a843716f925764ae8dca91fb23f46e3497592ea34cc5b082391a4525d64ba822d045e2df24bacdaf04622dd249ac93516d1257669982831ac524d649a8219044a2d8249acd3316fa085c6a648fd9ac20a0c69848e5a2aa2e5c72648dd801e001c05348d58aee2a1a464c58126bd23163f28360911f010402484ae80f7008c03d40a5814a387c054488d9ace0b0c603450988621422443c43108392186306885f852a40b2156c133055a039a42ec4511c51212e2e982a90451211e17288bc860f09e4183483f81e626ca3cac3cf0f2920ee55a8ab709c62ae2404c80901de03d447a4809917a03cc50446f78dee3a8a401c0ef01ea22ba391c9ab12e21c8c489480186d627d23f7c3d10f2b0f544d247918ad649a23c3ca070c3e28323b0c3d707a22a4a3aac7a102551d4e3a982e10c4627123a9c62113151cbe3978dbd15751d0e4e5861f13851cbe310861f14d51c2e1458c0e8ddb031c06688fc8d8b183c358456d87d615b42b78aaa8d6f12f47f946258002306a20ac4bd1df22abc555846509a610522f3c4d3263504ee038853d1ee23bcc09d45bb822e0d82243c3eb1816281a20ac6f10f2a1fc494284b486330fac4fc88e915261e1c54741a7a21a15c48bb4027804e07ac1f581a6817b09e46fa86d5257a3432013c027017a070c18c81ea87bb000466d431982fe15e413c90bd0d023ecc18c42d5850e31ca109ccdb1dca31ca0f5c027017a070c0f58213151215bc34e841502a6121c92187e90e520f7416a448782a60dd44724415804e02f40e181eb04262a2434e92430fd21c2c20a83dd0e2227d21eec3eb14fe0f741f58d5314fd10562b788e5018e0bb47cb8a851cf22a0c0388f208427179c1098487004e02f40e181eb02fe09e420a863d1dde336c5cf86210b75105613c8b1724de31cc0f484150c4a32ac13d8289193249b466d462585a60bec1fb8c9126c5105613c926f18e60f74655841504f60a2464c904919b50f7617d83dc8bcf02f40aa81c3182916ee0668aba890f02f40aa8027038607ac0bf8279182a2fac7ed8b9f018e311c47f8b170c4249bc66d926d1131105613c926f0a5a49b482b4213817a009c0e186e703d71b9410983eb03d62a040bf82790c42105477c8a7b0c7a179c77780cd17c510561f58a810d3a15bc0a9910d080e3be42438a7a842707ac1f588e315021a742be82790ae2202458b86211a8a066c7918cda83d71b9413c815502fe0fac0f582130f4218f42f38eef17c6033417e8a0684273be41094319a0fe412a109c279109605540bf88090c7e16ec5f58fdb04f231cc5cf828d1132336c3038adf1df507ae13c83eb063205fc0aa81eb17d609e41f5880904263f6c20a88f905da031c35b441587d61a74312841510c623a2312c15506e907ae13c884b0ae215f41f58e61184a2ebc2f38ef903d631441098adf1e460c8c73a8c488bcf09e43d087428b77443424a81ea8633))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c401285c3078616f40ab8bad0d3a0374410881f121605ac0d641578dca01ac03488a90ef618fa012c0f10dca01ac1d781570d7a2eb4034812b0c423be409588a905da00945b489b0804b15cc8e385911366133c012415781e201fc37285c50dca1c62078c07f0dca03c448589e10d7903c637280f10dca01fc0ab83bd037206044ad89551b6625220c0c56d037e0aac5cd818116c106e637283bf077a06fc03f806b00d203740dc895b152605ac566911f0a461c5c79a83e68373140c2b98b250dca01ac2be856f0d3a060435d8615095a11b426a83e710e638bc7994157890e135447c40f181e21d8435e40f1822206fc18c852680ff1b840ab86e5077a06e403580f10132026c77c83eb06ce27144c289bf05de138c2f7807f232e27221b3cef907d63a941b3896112d625b430f82ef09c617bc59a865a86cf3be41e891970d3a0fac1c3847916c2267c4c087eb06ce0bbc79f438787d626744bf83671ee503c60ab86e5077a06e407883870d6e0fac75289728d6f3a941f589e712d90e1e1f58abb16f222ca0ebc57512e503c6372857302ae0ef40dc83eb00d601a48e38591099e075c2ba8973116603c44e441d780d615f40d58a2922520e1c02a81d681e30bcc07881210e0e0f3459441b98dc2055c37283bd0b06170c0dc81c313622d843f08ebb0f961bda0dcc6e502ae170c1de8ea50371170e2c18027136d06e60ab86e50b7a25a434e8573238e3de42c889b3037226ba2dec583004d0d1e2b8934482af055c0358e9302e60c3c1a38ea106c1055e03585bd1d2e05bc19c834702ad16f63728b9d1d2516ee43e83eb1049164e1f58966890f23a41f588a6886722f41f5889e868728141f5896a861723c41f588aa8373133c67341a78ae2058c5fd81a6822f3a4c0b98b7a80d72ba408b86e500d61b844db8ef913621d342f341ad835a25044d94181833a1fa43948f6f036d045e0c086e500d6045c57485830dc2009c77c81b906ee0ebc095863d0f4245941a18339068e3be409587a10c7a160c0138321198631f45aa8cff0cba0c2c2e141b980d61b940c086e1077e06e477c85830896009a0dcc6e11df215b42c1802715d20cec0dc82ab8eaa3dbc6f941b9833a1b8477c856d15d21a745cd861f0d761f843f4810d0e52380c0dc81b701da03140a98137055645a219dc583004e28345cb89f883031b940358ae90dc206046ed8ef9090e256a147c7e116c106062c180270dc21b945748181075e04ac7d3871d123906060358ef90b06009c37086e515d20efc7d3891d12b625545b087e11d762eba035cae90dca0a3c0df806b03021b844db8b8d1ea106060358ae90dca045c1478ddb1216207c410857d0dc206044cc83bd06d606ac4bd817b07c237b45f68782830301ac3728ae90dc2060445483af136e0b2e34e85730b223de48e384cf135e26cc210879518f10606372828f0dc2164a035c28f0dca045c57485830dc2009c6ed806b11f2225c0c088f30c3e2d843f087e91d761ca416583af1d3e23a2165c12b01ce18f42de8b37030606ca0c0cae90dca01ac2c18027051e1b8421983af11d2045c0bd85730b06009c6ed889711f216447bc91c70676133c47888f50d3240a429e84210bda1e0439091f680d7160c013806b1d6e0a3a035c6e5051e1b841658ae900d62a4c2b78f97151a3de48e38881151501ae0d186e5051e1b841658ae9030216ec0358aaa8b771b845748f79238e220455241818dca0a3c1658ae916c6045c574857302f6160c01385911ef2471c267833b0d3217b47b7818086770cec2dd41818f0a1c8439290291ee23bcc0c08aa08597376c3708ae912b60b2c2b98583177a009a147c6e515d20a3c35b86bd8dc226da35bcae90dca0a3c4b488a91f4e242c240c16b116a1f2a147c6b70dca2ba414788a912d21b844db8761075e04ac3f787c30fc21af424047efa28622a23b0c9a50fde447c20587e1090326cc5b091c713610a3e53486e509022ba4370828f1419149e0ce87611526102c88f8aaf0e42471c2934a698dca12045748a690f6a22f2534c56f0dca12045748a691f2e281c7bc91c7140a2206038864516ad1cb62f7872d110129a624086e515d22f341d7812b1b5629a25e6c6e515d20c6635983fd1736471c26a8318979306744fc4b9d82e6486a240c6e10dca2ba42408fa712b512063728ae90ade3e9c48e88971f2e06744aa8481238e255a5a5cb9119911d563b08a0c846f15f47f4411795d21b943aa8fa7022e1b841de89b70c7e08dc77c84fd13621e2c4d942378dc226dc11b86f79d4a25a211bc8a90ae2242c0b582371366471c89989b1135e1bdc5b04237903e20842be82370f1612044d789b1033638123aac1170d6f160c0e14529a29a468a293cac515550bf60608560822f2ba408b86e50dc226dc17e8fa70b8a10565068ef9097a2aac557846509a61adc54986a3082a149c2948ff88d6f3be41d787550d6d105677c856d03461a8c20a45c5851e256a17ec11715d21b94370832111f23e9c4ad83e70d120d0c19c8cd1169631c465d806f0b890a3e1f3815305f9045e372828f1df2045a38cc3af0e3204aa08bcb9d051e15cc5748117177b3de42c891c7099e3e9c44b895312ae1a746a8812b075e25240d18bbd090224725dec17b20521f8476186671a821a6208bcb9d051e2ba408b8f790f6a) (ReplayFast.packedGroup 6 0x8aa2a4c0291e51150e0148ed28a4f00a4563434f80520d3a1a9c02906a50d36014834c869700a41a543c180520f021e1c02907850eee01483ba877b00a41de44d58d4e19ca268c02915b50ebe1d78f1089730b9425c4485932a059a23cc17b0a9111d63ba847488e30b4c5f4446780521a32225c029162910260149194877305cc7a543b7805230c21d8c54309090df62b284d086b70094655431d8b5a0c72030c53100c10d161ef8c7a86730c84204426f89e20b9413742cf8d3a00a40d182cf260d0c0e01481530d120d4a167ce8324d20df418486670c2a096c6aa426f8cb2195c2f6861504b2441415e415799de3f82083c58107be05ec77b4029820e055c0128029076e26d41dc899307620d144d5405b87aa016a0abc025020e0edc01483b107d62a441dc8d208053041c1db83b902ae0b8c56e83b1079e3c1c19c837504de0f8c656802906b909be0838f07067242f42bc83b9076205ec7ea8375059e2dec3618e110d4a0d84767876904de0d6c2388466859f041c2bc90bd059e0dd47088f80859f041c2bd91371e0e3fdc19c815d16f61b3c1b084d506b5057e07982ce82af041c7a48157020e0edc0af89b107621594485853b09ca161c3d28ebb16f9057e08383b1076e055c4d28ff7135e3da4538415782ae15a408383b7077204ac1d8815f13f206741818a2515190c0e0838f4902ae041c1db83b113f215a4225894882bf041c7a4810702ae0edc0af8eff1239057e7818e0102bd055e0838f4902ad0aae23c84eb1515057e0d185691eb606da0abc107076e055c1dc83b102560c0c0af848705da0aac873892a82af15a40ab85390b121eac3e48107076e0ee409582db09d619642f6837482af041c1db83b902560ec429381070d060edc1dc812b0762057c4a48f0305b61eac3e4815708f313742728a8f143e2a320afc4790d46057a293cd1f151512ee16787510975135623484f723ae41c457944799a3e242a086c3d102190f4e7708950876b20b41f5888487531c3c48d434987f22d0a18cc16f17623f6c0cc415f9e061e343d24107804a057c0838319153a0ea41a44319820e00940af83191dae2ac218cc02502be041c4e583b51a3e093208bca0b07d625c2083c415022e0ed41d483d30d3a057c012831913562954500856f1a0e06743f491f50e522a6408381b686330ed41e9815f004a11e44b889930f961d7c18c44798d3a347c49d871113d10f4e02f815f07a600942ba89b487a700940af805f07d60f4c75b8a9087a7057c02f8e8507d600947448eaf0f0a2d840a9935715510b663e8866c821b1d9c3b7810d1d76150c2a08e9a82bf105408b815e85973a444b9415f82be017c1da824d07520b2c4d68a0312a215a4513819d0f4e3a248f0844b15350b2e1da824d059624544b992ff05b10b2e2b481a31dfe249c3448f030f4e3a246bc81b71e1a285a0afc11702be0094373856707520ed41658909131214ec1e942cb8d3a159c02f82cb1e061e9c7578b611a0e294c22589de8597159c49992430fd21a2476f894a80bf05ec02f415f82be045e012811707ea1b9a0e9cf690b09057e34e85671d22074c20a83b502be2404165896282bf068c3448479251a057c8fa87e912421ca49018eec88f3245c29d8bf1088a3c344f241d382f6105402fc3df06c63b240e98e7b00be119e89b8fd51bc5112e51387a71d12041c2334445a59246fa20ac0250dcd0f9e781879b1a0d0f4e310926724d10efe2b38e94819b188406684e50f110e1e7b88f668633069418c43758d121a621b3c62105b619521a8c445109e061a1a4cab107d6272a19dc4ed09ce2a7a18cc3d326110b6601289cb228a29c44e28ff7137d0b2e94685671d95065616d875a82bf4a3c781409582e6057c04a81948557031c16c8b98846f1a7435189ac83af06944d241b993920fac55741ad941a0fac4b9418b83163c6a083c6891e1903c621f83490f0101fe74f894880d718f410f405b8d460df2012c6e100b603c4012807f00d615d41f5876b12e612f477c89c9138a041c75289ac820f134c1f583cb0d461ef498d87f50ece1e6480689bf013a26141b68f3c80b706e437086e5077a03c41f5802500fe01ac0348107035a20bc41889731166268c7d282f306d203b478d876d0e120484274805b138906e637080f1004a06e475b83eb03ad06e607883eb159e06b62ba80f082af33bc32c410780fe03c41f58575122903c637280f10d7a160c0e186e10dca03c408380250829041e078802500fe1b94083806b0afa15c47fa868902f60d8434c82450a95041e3708a0c81e31acc012807f0dca01ac078881f104225a40ab8107077a016c4d88a6f0f1626cc0c0c17b1f11016e2b88e39035615f47028ab500b6028a0abcef90bcd041e07886e5004a25a475b80f1004a1b945c682cb115103c62c181c3004a01fc372806b01e20ebc0838b2502563adc68387e90e52055c50380cd1ede06ca0abceb7107a15f434482371c5e3f3472141078dca03c41d7812b004a3adc45e869d1ede0dd2078c0f10d6600943728ef908960cea078c6e516c601fc03580f11ef202a2078c6e500fe01ac07884871ef2471c54790af0c8a20a2078c6e50d660efc0f9869d00fe01ac078817b1ef2471c85781d3078a0d4436d40f19ef2471c55a810707c620241ea8bf6804b33b4370807f0dca)) (q (ReplayFast.packedGroup 6 0x123a071c05f028a1a24775935702a631fc20381bb07520ee47f68715162e00a41ba80e307f627341ae8363067a0c4c0be87e507a61b1435885a10c0617f439882f506750f4e2368eeb0222028c26883b9005215dc05b85610172296219dc933067629421d4c91b13f60cee6f0820189e204ec3d441bb80be177433987850a721c8488f891e828b15a40a28eff03761c3c477887725b2120c54b40e582e644d498c8e9302960d0407287d48377051477f83d30e1e051619d805f0ad2051445d8a03106e06ec96c89fb0a72161427587a70f523abc7b8924f0cce1af463f41bb81ba017c2bb891b0a763c0c3d48f71040227b43448eeb13f613ac0dd420180be246c78187a71d5e1a742b483a924d2151c30a90b323ae27fa0ddc6891fda437c41c88371ece107c210853713fe443c3f2414586762c5c2bb805f028a4d1474681bb118e212417c92d902e644d410089da8377218c2bb81a300be15a42c186b9117e14e42c284eb1d261e9c3d48bc102a63a247578f710c2a06ec76880c50cce494c35ec4070d791ae60e986b88d7b3e147d346b985f23a342bb9345162e05cc89a89d50403080418dcabf0636307c735414580be05147b58926828b0514339c53b0bbb11147eb91508823103c7758f390a0219d4208433b86fe0cea28cc53b077d0ea64378f0286ff3bfc770837f0a320ea473c8eeb02a60d040ec83c5263114662b48483a0a216121d4c70f152d0cee02f8569067622ec501883713be341c3f48edf1e06161448d92d913f50cee19d805f0ad2160c68f88b7193e1bec48b837313c6161475e8ffc86770dbc34493571dd6054c19d8eff1dc20dfe02f83a912a10cee02f833b0e560dfc50189df123627ec34e86210a762d1219dc05f0ff21ec4781833a88f3288c2c444758982286a231c3f702e64c641b18e9306821cf434c43f18ad241442c4433b9d3e246a162c57b242109be2c28a1282af1a0c1dc40e3878a3d8c387895080ff0cc4604405f82ae017c13785790d56044423c405f80be038c0ab807f04de15e4906833b08ee15e435582c51e0d0cee1f58579241a3c1c7a7815b08ea23ca071c157035601fc2c0856907d6177407186b90676162c3d3877f04de1aac2bc934f08c619cc0648483080e14640a983f08ce709bc02f8157125e038c35c83eb00fe21f433946b988d244ac13745a58b4a16a43208cb28bbb055c03f805f07d6038c76c85dd0ffa19ca071c15700be01fc2b483eb2466038c43f8879217644a442187a481c709bc2bc81570d56017c85e8f0701c6011c162c15b08ea11e2071c05f0c92038c0abc2c500fe0fac13786b9217a1a04783840702a6055c5458eeb202a2a320abc26f0d021ae42b481571e151ae602f82c500fe0aac24346b782de2f120c9c56903251a362c091130ce705bc2c08fa507c23ad4081810106c6007c74e809382c2024a071c581035605bc1f080e2898303cc7ac448582c61a24260836f1c520d4a1f3c0291a1d048617280f302410b16162826f00be05bc2c083e708971a0485e8e110d310f9e03f856907d649542c587a71d12485c783826e877307940ef834c86ff068c2b481b686e3161427585ef14450b1602f82ab82de3b142c083b884df01fc7d141f5800a0044242419fa67238f428b407f9eca017e2c182ab033e3a9402f807f07d63c0c37d87ab11d21f242788fe10bda1a6434086e680ff0aac0cf83eb112e0fcc3d28ebb1d4a01fa02fc19f07d6017c49f8f030f4a3a9475d8672833f1b8c0cf41dd80de0bc41b8419f9d4a0b14278819f08963c0c3d587c900be0f7c0ee82e51fc217b4781817b0f4e3a240aa8cf7049a16041af83631d3a1a6417a8e230682310c61f933f1bd107760cf844b127a199c78182c502af13c43d587c902ad067e16283df00be112c346805f089605ec2c083631d3a084429b806506be0c240f08fd509e23c0c3d587c90f621c343d38eaf1d121e9475d875d0ad20f9c35b82f5033e0dfc434886705ca3f847ef865704de16d434986950c2e07d42ca87a30f7203b40ee85f0833f05ec0cf835e8d6f3a7c521468d99ea29da162c44b1e061e9c75787a51d760aac02f868d0df623bc49e8b6107be05ec33388eb058a0d7a346ce9f11c1112e752844a8cab1b645b0444b889605ec1ef82ab112a017c371835f12a21a742b483f307fa1e9c4a68eaf0aee4d9c35c444b8dc63464155814511390aae752805f0896195478187a51d760fac33983eb0df60aac0aa817b1e061e9c74487a51d761e4c2b4868d151e03fc0db8f5d03361e7c36d468d82f615a442a80ed21060f147a981d48ce73a7c539465587d6112c2b486730d1a25247d280ed01fe19544ab468d82f60fac2b48e9f0fee3b7c2c289531e9e3e244aa8da512ad19ce7d1844b8dc6017c22582f90b020f7c0bd90b71d9a354c336c35f1e9a32145318e5f03e1112e02f844a8cab137442a444b87be3a941e083fb05f6321202fc05f0b0205ec85e83750896179e2e58fe68bbb39f43ff444b8d06397c89b8579217a3f541ba8f81083217d43d6844a80bf017c7d144e79bba4274273909a859f3a2478a8eaf059d12fe0a98309069d0dfe0d190450d3e1aec25f837e82bf0b940af451f8052147a2e2c02519b5170e0128cc6838700a40e1406782fa019a2d6c02922fd15b601485dc886f090421b454b9e92) (ReplayFast.packedGroup 6 0x8140c480e303e62a7447f8029036e05ec1ef836307aa0b946c68ab724e60ad20dbc06d05a200b417a818901c62a740db88fe85a31b9403682d1135a22cc10289cb048b1f6c12242058dca01b416882050906272a102c20505a201b407188b3135a091667a8914840b0b44036820501c626b44598f650bb9081601389ca80db1b94036408b8806100422c4089811237aa036c06d05a200b419d808b02f60f7c241837505ea07cc01480e306c615bc2fd8697048a0d4c0a9837f11da2a544a782e50409022e03682d101c6022c016433b80da0b44071802d1eca022e650848303e6022c19d81530b5a0d2c33383090ec5022e04588ec86ff1a7c1bf91f30f090dfe34f81a303e600a417a8773056a031412d8bf9208a199c390834d0eba45ca19dcbb910b60c24333834c840b01c45b640a586a6052c1a6406d805a0bd4168833b07be05ec0f08bed06fe01b441689ab05ca0f5474f8d8d0fea16e43e4835f1c5a38c41b189c3040a149c07690590f46029418f406d86fe00b4168833b09e23d94016821105ca01b43d287a90f621eac75d8f710e1a1f2474f8fdf1fc238b432b881d10322424291852b0d2a1a4c30b861b0b2a1ee42f8807123b61f0421f437f805a0b4419d88b1114e3a7c3fb8edf1eca4964448433b86760dfc4b889ab0d3a34ba1bfc4f125221e9475d914309010cee44f88b1080a159c3e588910fee408476f858511550b4601682f50311077627892872521041e47290ac814b18cc1f3408b96b22802036c4f1252100b6036802d0312041c2a3810700520094036802d0312022c481898512f2260c34f853b077e199c05283f502173b240bb410780da00b40c483fb07be041c37280e31482233c5ac89d8820f1b94052406d8dca041c036810b01c6070c65082df1a9506de50e81a31919042e045806d03120b4c08581b705a201bc19d8a1d0ad20774273847501da285c1b88dfb14250cee1ed837e85a3257c493833b0f4a0fca0dbc08b00da042c0c482d1036e01bc1ed837f05a6118c40092a4836f0f6c0db44638ade3c0c29d84f10f4e11e475785ed11ae1a621bfc3d901de2d3c1bf8bf685a315bc0c482d307562d6449284f10982248c1b8891f07fa335c27989208217042c16888ff1dc2231a168c10b0d3a0b441b58711032622e2168d2a5031101b6372806d05a2041c231452787aa3cec74f446388c619cc29386548ce725c43be89aa8a4f01bc29d91bf0f4a3aec29384819d3e259a231c8a7113e22cc87588b080db0b44752840500de01b44e5852712e501b6752806d090225c2036cea507b606dc29d91bf0f621c343d28ebb0ace13c4231896500da3e52231c4f100de1842202c89f1166342445842d181162454489856705a2244c48a856712123a44083890085a3244c44883db1d4a240426084051b720f6448884f1121e13cc670410b9136227438788928117022c01686e51eca3a4c0c48153014a038c52089d90f6628ca052c983130a25e4875896081171b940858f6504de022c07180a5004d042e7d380691eca05cc08583ab05be0b44231866f916619564b98d271359118e16f856708c6149c4b383d509e21a7c74f83710fee25ac76f8f890b0e34b44b7452789e24d72231c029114e227c1ea88a50d3e069474f8d770fe23c54757837b064e493a085cf6502e60b7c137808b02160b464d58ca11162272c4b8869f034a3a7c07787f10fea3c543a782d1040a477c1b0410b9eca09bc04581730216029686f84631d263e9c01c81731d3a3b3c0529337067a013a085c527021622cc2eecd2712e5042e293810b1d3e13c43f887f51d5e1f24927911d1fc1042e34f856705be227c1ea88a5034a1f2c1b887f111563c547578f8906f6493c0858803064e2ffa045c3db0115151e07181c28a4f0ce44cb448f8ca23362241c0e3004d111626384c9085239da202c90d05be0dc21e9c3d919590ebe24a8cfa8753368493a437fa5ca460a1a8d25f1f2502ae1ec80aa8677450c44e408b9ade3ad40b983ab1f4e3bdc2ab808b15cd09be5a98b3283ef0d4c0fb834e841b2cfc0988405227107e629d816b1dea289a0fbc33d26c906de187835d036e004c8c441b78a8609ac134830f0cfa06dc1a5834d02ca0574348820c836f150c1348527005248140fb81f90fca0eba0c9c3db061e0d74293868906ea29d41a640e380be06dc0c98a0301c62a6c2b484e51115080627286548327038c0db870f032506ee29d84eb0375064e02f856913fa064c45d8201226a0dcc4e889fb0bde187c16f912c8403017c48d8f03166a1e9a0dbceff036d06ee03a8350836f06dc02f80e3142e15a42728d16836f3bfc68c80e30376080437d81b70ad2074c0b9805f04de0dcc7c488c111b2230a137d311141d080602f89f311722fc429c853b13e20dcc48c41bb8d1200a43ed8375036e14ec22281530a3a42ac3378cc6836f017c635892081c70dfc071414598de0c9463840e380be06ec50180e313da051410083f30f523dc43d38eaf1d1213c402f85690d3a493c3338eeb1dda27ec0a98539036e151c85989ff0afe05cc29b841f1ecd080602f891b02aa24f43338eeb18fe101c1d441bb9a320512071c36f01c6051402f820112a206ec501420181c6051402f85690d124d5c7758c7f02a6101c77f89271426080413740e386de038a0ddc53b02d6))) (q (q (ReplayFast.packedGroup 6 0x1ac03280c7003a093400e8d5f0a5e05cc1ed8fa71dee0d8c09a812f0a9a15545648e7317560fe457f40c787b60fec00e8d5f0a5e05cc032824d26320e341ed83fb1e0a19a400e824f15aa076c5a1406b83261b8c0358065018e041c03288b3003a09341768f0912e60f646a540c780d601940638107922a01947528106818f01ac03288b3003a093417680c700ca3c244b99021137e4a1c53840c780ca268c4c280c7122a0dac95340c780ca0fe400e824d134626140f4852f18d901ae032801d0cd61b8c03581dd00ca007466382f5018e083416785770dda2e7a063cadb1df6408c6398beb0a260c8c7ed8cbd058629ea035c3f9003a01941d6824d00be160c0ee80c700d63ecc5c8820d059e49bc10185770a3a00ec376869725ae2e645d38651174901ae1d6801d021614cc137806b0a660f6c71881e1003a05dc34b8ce90fca395410d8ca6818f0f6c00e8065075a093408c810b0a66031c93e869702ee01ae2a885770d4a01aa063c8d1145e24c406384f102aa1c9a085c3db06be19a4782824f071a2b5408541dd8dc6019400e824d07b605cc1b181dd04810bd62b4805f11ce342c4fb424187b600741fd8fa704820c020eec3db02e60d8c98c8f05071a00747d38bcf02e607741fc8ad485a347bc2e38d12859f299407342cb8a5a39bc68642c387360e6417e425999d63432127cf05185d08367d98bbe840b0d2453d41dd803a0f041fc8f050cd230bc085d37309222d0a06cc58103563aa2032c0d900ca07741ef8f650215077606c817b0b020f7c1b185e906be078438f80650d0a19d42d88ea51cea3b3206cc0d90e1e083403280d90d66038c1ed801d040a159c31081dd0cce47443f487e71dbe1f247818585123e0b6c32b83671c7e13742f689210fba248a106c0d90e1e03642b3801d049e08343d287a70f523aec7578f711fbe2d8492785230a5627943338c7f1dd61a6420389e30bda13ac21e424f849e199c34c85ed04b2341a127d1d10fc21fa475d8edf1fbe148c8df420d803a0fcc2c288b706e6278a102c9dd122e24f410086671a0627920eec6b301c60f6c0bb85771a0e1fa476f8f030402248206cc567003a03640ee89630c420b6c93487e90fce3b7c3e485850cae25ac2788373113d077606c82050ace00743e581dd0fee228c76f83730b1d036600e824f0cce083406c424f8ace007434c85ed049e258c310926904b346ec1b3424f803a08360cf82058c42159c5db419f94422412072cb171e6d0366480869d0a3101963448375077203642c083df02f61c7c1af83630a6e0c440328ef714ea3d5c1a9816506c90366359819301c61f6c06c40b980be02e44a3401d8dc60072016c6c7069900760cf801d038603940cf802d003a0eac0128722833f067c016c01d005200b42c083df02f63b3485b866c834b03742bb8410833f00741d580e501c60362072c01d075600a401683731d260fd498c8b8101c9007600e8d7f0059058e16f8e4082bb25cc5108914827b222490c410f881e14043ef4107944225ca06cc0d90ace067a06cc0d90a7616243d28ebb0676120206cc9091d22240205ccee113ed00d62078f38803b007486f81a5005a0be41fd803503e602140ae868906ea1a1c1dc834d0bea0c4c1aa9161049e100c1068f330b6209b41594035805a0be41fd834b003a00d40d283c50dca036434483b90172038c59c82cf07ce287205cc3750bda02e44e589711386260c3e582df0fea1f2471240b986ea05940ae90df021e041c007801901a645344f580b901764acc68d8563027a0b2c4d6413d86a23a441d488d912d9043e7c0856302c60d444d641078fae17cc29b87e50b52190416840d9805a0be41a5801d21be00d40d280dd22ea059434487150aee2c5c1ba8c7f1dd617f472185a10b4617840a081370d6205f42448c96803b00d40d2922f17e62fac01682f907f60f14372834b0906041c004816701b2011401c82f48013002400e814b1189041e09e8107021e1d0c4e58971138629843c8410f821e067e4d684791229043e2b3835102c6081452285fb013a191412c829b021e22320b1c3bf121a14e42024107841e43c42d0916b020e1a6209ec0dd06fe48ac09e8b3b028204dc27b810e827b18b415e4035834a056c0b1834b005a3acc17c86e507f609e494a81731f4e0dcc89a820d22de04f416184770aee2c5c27b819f0c8a0c6c1d78c7f06823b3c597803515f10b0e01682f90a0e15fc767875714ce46820e4c569220d069601682f907f60d2c0d280e30392009a0d2c02d05f20fec0d281c9a1be4d5c344851d069e0d4c714837506ae38420d2ce93069600b417c83fb078a1b9423189ab1226272c4b889a10d3e06940b58e9f0fe21fdc78a8e8f06f6016c0e4830905862f0a231c3c508c611d44d68479906625ca23ac567077e0d42231c3c51212240448a81a50ace438a202cd81121d0f9e54e8d8912bd0b3e34e83e7059e3a121f3c94f0e2228021dfcf69144d0d46484835112cd0ea6748896e86ff03741bf83a9026e050470c8b4109ee440c8b89274875323741d482770c0e166455c82bc86ff03748e48501075204f405d90d1202643521a5cd6900590cee8288a2685eb386409b42d18c9213ec6594205813a483a016c6e3005906de70d925a831337dc74f406d8d3a3444515402d8dca01b4168802d05ea) (ReplayFast.packedGroup 6 0xe2412680291dde30241928c6e84bb07f41fc824f803a30bc036424d87f200640fe801d00da232c638824187120902035c06b19210916198833518ad090e0fe80128483090414f8243048a0a3436f8bca848b35c41918d7a84870a1c64e42418cf60ca200cc01d003104766278471194a04745ee832b176907f600e86e30c79064e1f5881a801707f40c98fa3252a006c00581671e0d064e0fe8193103e090437081ea8327090401281fd03be006c00581e507d6064c94a8167100a0da46cb424183fa20aa10dc2b51a1a01b20fec1fd07f2007403681e303be30bc2d5859f003a1b8c31c41fd803a01b42d581e303be167c37186390e6107e6377806c83eb165c32141878aa241d20c2c00d03c640d20aac34122f6198c36a40e38dc61b84070ca7f07d62682051c00d001e07d200cc6e30781004e1fc808a801b004c00e80190b521674469863b214200340fe408b803a087c0364013880242f4009400d8b4a00340968b3280271f3c373400d81c22034006880b07d6201a006c0e1002600340a980a301c2004c40684010eee1c5428e879d0116209c33387a70c3e46b2051c15308020fac0aa844f10d9004e3fd83eb0ffd0036070880d001a004c410881106da01bc0c28ef30f521ddc045c3b50f5e14ec27885868027003407083eb10a601bc0fc400d81c22034324857f001a100c00980e300d2028c2fd808b099e13e41da87af0a76161c3d48ef3030e05a429b40e381c2038c1f5884503f31f3c1da87af00be07e442040e3901a1ddc07086490802100c1da87af20821ea4779821b1046038c22d421b848605a47ea40e389e6038a070c6e30b3a00742d486390436167400e85a9003209cc00680e1040600a49bb806c843716a400e801904e616743718639003a003400c80e1184201b20fec273003a01b4006859d03f62dbc014820283f72e2415c806c839f0a8c7da41c18576425c036419f87b20f3c4fc412b8d561a0485e86d51cbe2162071c5fb149d01b603683eb025607f40e080270dc6093407189e90d1240cc52a87b3097e4482071c1c103fa01b4013819f1d6e038a0cfc1c100da009c0cf83eb02560f7c0bd83630d12073c1818e21047e1a620e7c06d07d6115c095419fa17a07040cf86890a3a145c0a9824d03fa01b41f5812b039e27a43d98f1f01c5073e2a9806d07d63b3409541c180da0fac047812a833f07ac03640e38d660fac09580e314a901b6036819f0b6e258a0cfc3d900db01b410d86e500db01b44c981c11df20b84359863d0ea61712036c06d1f46139427581ce80db070440a881303f601b44b1819f1e8224120cfc53b0b1a1e9475d86db0d3a1a8c12681ef131101b60cf81fb1e9201b412641fb8256261c0e08815102607ec4b188db1322090429c898d0a7614a427d8423120a02347e94241a0a216320fdc1c105563b0448241c18382263445181fd1326023c0958edd24f5070645181fb0f4a07048a18962838306040e0421b811e264a0fdc1fd1326228c27881fa83fb40ec2ba82e083f74a4493d8f45049a073e4c68f4f131d07064c888a303fa24140e78993038207ea0e7c8a30436136c0e741c5945637bc0e2421b85c21a740e788a303fa241421087cd03f707ec4b141fd89c203cc120899304364aec38387c303fa29b436b8fd1131a1fd42328799131e15cc27f84b883fb07f44b1821b0a5616dc63c424189be14ec95d8fb08437150434e82e10982264a0fec1c102d6264c4a0869d05c107ee0fd8f65025507ee45181fb1326137c1e784c10a8214fc63c852b1fa107ee17081cf03ef136c21083cf0d3a31e2085c10b021d07a631181e195520fac4e141dd87d627020edc5790d162a1c20c85da837715e48c941b39106017c40f419390d60fac40b417790a20fac407416581aa11b4611415d93a60fac4b041199b22363c3258d92821f374c3278dd6821719446ea410780be009a067c1611e0d031e1ec896880ff01fc60940b9865631c2047c6e300d6019400e80e3078226b404780b9122a031c0678cf51165033e17d8d52818f02e404780c700ca01ac0718973122a14ec4d68e91223e15943d289c50b1a043c27589be818f019403580e30cdd02e603580e300ca26b404780651eca25cc89a8d271165023e03580e300ca26b404787db122a261400e868906ea07dc2f68165017222cc1a289731d2205ac1eb911f0ac6159492e87810a2e27140dd840f137d02e60328244811f26144d6801d078209344d181e9011e24541b58d231c42295c4eb81fb03fa424c6d68d5b16ea01042d9826100de01d45ec9125019d023e00e824d135a268c4c281e9106220bc1e08f0f070625cc1eb82e708dd01ae371806b07b6041c2b68119020e01940358ea5018e057400e82fb049a3a941ed820d17222d2c2bb926f040618f404780b9021605548b4870b170504660638ea500ca0574035810705f6019475280c7003a09341ed80b902163c0c0aa87a71d1206cc062825c8217249c16d83d2820f041c00e81930705041e0328ea5018e041c0ae801d049a0f6c1fc81930216324c669410b817207a46394107832600741c180c700ca0074126810b1346041c4c2410b87b60194752801d049a042c4fb8a2f128e067493e8f030d2e1e9c0bb8e890aee1c4a085c569020e276c498819d1d15041e0f482e718d9031e03581731ff6)) (q (ReplayFast.packedGroup 6 0xfb4483907d20fe14ec0ba9305078a0d7a2a8c02907d63b5c4cb43ed80520fac1f2854d07da265c1de83eb07921394275899d1e9e266a1f6c02907d6153408683d107da0bac1c189a30d3a4a04773454d805215344f783eb12c915360148025011e27d22a5c99707d629ca2a3ca9107d626aa299c5d30a2506962b3858524b2243491081a48a5f191465b452b850a271c26c89bc850b13ac26e89ba82332e3c6ca828517a1043e216853682170464085864d021d14a62d0846b04e5149e2f58090894f0fac02f8ab084f31044253427584f209d228ec2791961146613c938e843f09e410f451384f2395a03cc27900f101b633b806c837706ec03641a5834a01b2165c27905950c6e18d806c875f0ebc036401d803a01b218cc2790631141e13c91ee89cf09e45084313862601b2103c279040d137e13c87be84e309e413844db84f22c9a260c2790a9512fe13c8fda897309e466644b784f21a92025c04b00d90bf617e806c89073f64036448184f23c8a0c6c279031911e613c8cae88eb09e457e447184f23182237c2792129119e13c874088cb09e45d1412584f20492231d21500d908ae13c822a83a309e40e8445784f23b8a227c27921cd110613c85ce887b09e4736400384f2000a208c2791f651016804806c880709e482d440184f21c6a1fac27919910f9e13c92bc87bf4b4403640c184f203021edc27920a50f5e13c8ade810b021403643d384f245721e1c2790f1d0f0613c9060877f09e48bc42b9857201b21ddc27915810ede13c90f4876b09e47ce43b384f238721d8c2791c550eb613c9054875709e473843a984f23882186c30d00d90e6e13c87b6871b09e47064143828601b2154c2a900d9080e13c8202854b0a9403642af855e01b21c1c3b300d90a6e14d806c854f0a9c03640df81be01b214cc29900d90a4e149806c852b0a54036426b84d601b2136c26d00d9035e06b806c83e707cc03641ff84f207fa17fc27905fd0c0613c830081d309e407442bd857a01b215bc2b700d90dfe318806c85670acc036437b84f218e21b3c27907810d9613c83c286af09e41dd42f785ee01b2069c0d300d909a6134806c852f0a5c03643558c6a01b21a8c17b1f3d06f60de893700d9037606e806c869b401c00f434b861e0d321a4c01d00da244c68f894e868b0f6c2a1932d1f550d061938c808677336c639828919550cde5f990a2865f183404840d9856a0d8a006c00d01b1069600681a48653003435b431b801a4bea162c00d05890c5e0069088862700345594311801a2a0a184c00d11890c0e00688c88097003402542fd801a21320c7c00d031d0be6006844085eb00343c142e9801a30a2173c00d20f10b86006900a810f003404342d1801a3ae2167c00d062d0b1e00692708587003423342bb801a468a15cc00d22710ad600687e4854700348844287801a17e2139c00d1fc509be0068e5484c300343d6424d801a19fa114c00d1e6505b600686ae828700343154091801a16c200fc00d003d01f64ce805f13e5004e89a801280cb01944be40138dc6004a032d2d912fd004e00986e500ca01f44c2406580ca1f6c0f5406580261b94032808f148101f603289828027004c7d340798b3e47b2009c01300f202444258211003a1b8c03e409180f2007437182d080f300740368079002604bc1098013003a2e44114407da3de43dc0a1407987f2004a027c00d025e036c03e401384220074009852f19062e440ff4013802600740368091043614b405a82730b32168405a81e304223acc107804f0bfa344c78c80790332093473840918422007437191ef01220b1c0274091801a18f48f78ee305a2171c2fe85ab032e1404980809102da376400f401387ea084400e83b704c21c0c02786e30026003400e83c10052002c0b982e90cd23aa2130c211003a0edc00991850bc61a5c0724259803a0964036416782ce011c37c425d804a2c42102c6cf0409093629a8f8a8487281c1f5896c848348cc55184d9155901fe03f8241065e16ba120ccd1066a31c20a2c2410f760512120cc1118260c8c604407f80fe3072106d255254623da102c0250dce00fe00e8241007e006403680290aee08341024241803a00643038b170c71028e0518bdd06562f4a051c32306622f5a01fd049003a00fc31c8b17003100fe00686030032129400e83f90052413c1e0800b0482090c01f90950922028c72a4243894621ea120c01d15aa01b20e5cf3114ba072c6f240e7865a334200cc013003a00a407384b7003a01b4000801881cf006400e83ad004a023c39740cd819a039c6ce832d1b75087e014833681cf033419983251b4d00660fe8ccf003a01b437183c107f2006400981fd0052039c5d190550c4e306c1c483251985039e00e806d0dc60f041fc801903fa33fc19983271836330c07383890c4d039e009801d0de600a407391351ddd03366338c4d064e315a00cc01d00da07f416d801d00521b8c524875a802707f400981fd00320904121801d00da087c062801d005201b43718a491dde03348b28ca9185d03360148025128a241c4a1894709ca0ec406642438032007401486e3149207f4169875a848300640fe801d00521b8c5248cce803300641fc81fd003a01b4121821f985e0a7c654819880330fe40fe801d00da087c00e806d03fa00641fc825d0482) (ReplayFast.packedGroup 6 0x10cc67688970a7e22a2006c2cd0386003418c808f11f20e0c26081731f4e1a0485e8f0502ea1a643678455185e10dc610431983861acc047841485f7148c7ef400d859a070c014800b07ca0fac676843302de0bec4578fa501da37b40ba800d06fa22b217dc2cd19da0f94219802900161a32166c2cd090e0b340e1802505f622a41508eff11790bee1668ced086616040bd83bd0a6e107c85e86810af20fac0e1844b0d323a7c45585cb0fe614e427583870a2d0b3604781c3804a070c458428984920bfa13cc02116d5093e1f589c4840f007418241d989ca13c445641d1851234720e5c52b01460d041444179829e05241a7412587a609e2035c06b0176042401082b30d8e00749b8849d197e110434b8d830ca2361a072c0e51c6a120497a86c109210426371801d00d6008405d82b301964dc2072c6cd094a4dc2065c4a318fd02ee371803f00d7093c010c01d07f2032c03587310dc60074010937107f2032c0358a7b0266049c05d8f8e80d70fdc00e83b70dc6007403593710c0e2c5c1bd406b81960fe400e821300421b9417d80cb07ee0fe400e812f016a218442f85990b4201ac2fe869701ca03a41d5841680d70074227806b126a2af410780631ded01ae0358ce4817711a40e540b1898e13242148640804305e42bf810907ee00749b7820708d202c405a8861089e0e34010917d0ac63ddc24d85350ac20e641af4021889e02ec798849b004102c6047801d07f204240e880b1097e0764103917d0632049437282d3059a0d220ecc109003a081c0e88ea522f907461fc801d019604240bc936f0e6211a415681cb898e492c2f28e3282f30fe47c74109803a032c1fc8a7b0212181c00e86e306f60f5c7e583008213007406583f9042502ee06081d102f20e340e540218182078c1d880bb00420f1c6f280050a6a131408440cb83b200741fc80cb07b907661fc801d0dc614cc66e41bf8292127a065c01d068a00741808247037e456c85484b107ee0d747d381d907a245a40658ba887a3011419e8e5283b300741fb83b7011e06fc12d82d30dca076431188fb246a270a1dbcea503a106fe00e81bf068b0bec1db834509cd06fe00e8a5f0aee0f44086c0c1021a06fa1e8c01d060209241ba43c79bca05e4168437389a2137a166c671254d097e9b78a4b094a02cc05b86c10901069607a8998821b063400392a880630db401840f587d60f1c4b280f5021a266c27588de821b0f1c07a83eb12ca0434452905107a237c2086c3eb01ea0f1c12f87a50b1e26744b2810d07a2002c7a792d9034a268a12fc3c707d64a044b240f587d60f1c4b28abb07d60b342c389a30d3a0f1c4b283d1114a0dcc12f80f5133d097e1f583c712ca291412f897686e722941b98906859b16541e383eb1342259445282cd133e16744cd84ef0b3e185472880c5236d167e1f583c70e7e25922cec3eb078e25942ca88a50b0e268c4cd84ef1bfa26722cac3eb0b0e268c34e89a1078e25941e886db0fe23abc77c8b611339161e1f586e1134114968df86d30a4a3e821e3c3e51d4a152c1e3858700fa334a2c7c5652629161e1f283e11dae152a294c4d724821b6a00ac5990a51002600a80088b0b0c8458540c7879e031a090c4e1024115ce2fa8e66868b00a41a241db8c5e076a296c4d91f79021e0f1808684e309c400e421f843e0a621efcb6f056d0ee6535801c8567415c159437f8772002a0f2c1e50cc2024205ec0bd07bd0c4e26c872c838b0dfc18940f581ea071215ec52d0579086655083eb137507ae19081ea83db08640f6456d83d626ba2b1c0c107664ae216accab05aa2e7a1d2c05f12f50cbe13783a484571b2c0148411075a21ec00c8364810f177c1974035806a08ac04382f48aa31a0c1a9447182e63bda191c57908e10a8647b805f115103ae144832701d63202144c0eb18dd09ee2e58a8481d70c8c1988cc481470c8c198904b014631042a88c4f051209ec6d38d59039e0a840758391092115461988323014615445ae82831ab221846d440a386460cc4051828d0aa2369a25ac4b506620c8c58744b595f60c9c57540a3814612d22a8c2052095153658d832b15d914fe0ce85691d1601f2295cad115b20c8c56b45178a2e39a428d40a78862029a25acbb3064e2eea1f6c01d07790f2e1ea819e86c3138c55140b999a202e465d435189ca13a447b420189ca13740ee820086530ca455684e111ed0ca627884dd11e90a1612083eb0a5508ae33a8eea8403139426e8aa683b3188c50a4195866618920bad26b06c103860ad801e80fb00a4012807d01c201f40148025003a1b8c5448621007e065203ec02900fa023c0ba805f0a9a06742b4820121c607647ad8a80840305d402f83d90a9905d60478174837f1044257417580fa00a44cc407d87d60f9401483ed00fa0ef44d18175133606fc100899c837f06ac2c0802900163bac33a835105e905d601483eb00fa268c2b38e090b0901f61f6802907d605d429f81bf0aca01f4115899707960f941ab8f4f13360a144cf8463114a0bcc8ea927a850b1ef43fa879920d108ae7a7899b0a7242f47838047001606ac355912b183211b4181899f050a107c91c84b482eb0fb42c0802907ca002c2a881ab07061aac2bc8f070d0242f4115934f0d9e011c00182eb02ea056c1948b6b01822dba0bac02907d6)))) (q (q (q (ReplayFast.packedGroup 6 0x13f420140878c8a12a2012c0250afa12dc040cb6b056501f62cc84da80d721ec63f86891cb1010602085d304bd01460008caa807f00fc02880b500020ee43068cdc80a300fc010801d00020f740fe849d195632d46398c990562000466b8f01000208fc247403f80420074000803f009f2e7c9ba8caa807f000400e802115b600a416a829d003a00d636684de8053336c655828b173d000e0018029067a4d5c0fe402983fa000c00e80290b7e0f4a014c3ad067e104443d401980020b52001c00300420004035860704e20fea009c3351879000e00080210436000c1c9800100420fea001c02104b200060008087009e02ec040803f0032008400e800301260e3c1c88051016a12fc0098ae109162b841c78391005230640058cfd1c1e0ed4128813f006a0cda028c03f0115013e043801d045600a42088c7f0031011604480088003021c040803f010e007403e8001069e0512000c07d045601440278001008a328a056c03b07a5014602880ad183a0c9466240ad864e0ccc60840a3a14a08bc111409381020d12043c0250dce020636580030d3101de272836080c30f3c1ea8a9080a332ec0738c12809f0e2410f4045832a33fa015c90b00be2562011c02303462f22011c1d712d100260b080e080071a5c004802b0006008c0a6802906fa05cc0b3402383961052001c1cb004a1b9c01580230bf61a5c00481cb021200a436786d10d86000c1c1804506fa052c0b3804f25aa02cc05f82b7139a4942027c5fb0bea02040448537085e306428b4045870617ec2fa80290b0214dc1be814b22f6059c155804500c20732022c045011210ba022c1a90856024c18e400381020d5c1c5838900063082015c69700120e02011c6970052008c1a286d1005601140a3817320f90116004869700460d14084807d009e0474022404f809e002434b802300560d140e58109005201dc028408180fa2b94568833115b101de03e83e307962bc45898331165901468bd85a3089617f2027c02302120d142c0804588964d02015c0090d2e0df2011c6970012072c084802504ba1b9c36886c3008a433401185df0a3e1902011c5df070600a4005807d0ee2199408e80870122381c1c28023119600ac1834045808a3e940bd83e125f20d8a022c1cb004a1b9c1c186c30da2097434b800900fa0114027805103a2028c69e40518706013c1c4838b00060bfc1ef4003800642f2027c07d096a0e240278af706622cc2027caf906620a0c58240458396002434b825d004a1b9c1c18245070601141c48ca2808b0e0c03e80250ee2054c7228c4f186e0b5c145864f065625ec0da815c8057002c1d386ff02920c8c027907c804703ac03e40098012072c01286970dce1b4401487391f4e00a483f40098052008c02292c3047e00a4005808100121032011c0231e0e0d12011c11906ee1a5c15282af040a0a64014873900fa09fc0668bc7015a4bb43a387490e8a1de437e87050056014459e8c591876008c08d8e3b01a2314c23b847d10ba3152028c07d040a033414c8bc7055e09fc05682a500521ce41608051064e38ec6258e3d047e20d2028ca470046046c068847708fa11fc526885d18c500ae03e82af04fe081406682a500521ce4957802b04fa0b04199832516e6368c119811b030638f403b823f00a2351a13ec07d055e09fc0158205019a0a645e380ad054a00a439c827d148e35f46da811b01a211dc23e885d149909f6152802900fa0cb46b68d9b1c7a08fc15f8c2a8233072c084807d005210041b2835708ce080c1fa822b0d9e001c08c86eb019a09fc14582c118c90466115811900f9072e084807d005200743718021068a0a7c0e58389069e119c1fa822b02332ddc13e8118869f1b8c1a283890175072e34b829f00420074084807d0052072c23383f5019a09fc14582c1254d09fe13f8a3e8397072c03e429f8dc600fa08ec4b506cd042603e85cd0b8e17241af834f003a1b8c1a2810907121dc408e88d5053d0d3e2e5834e870302e403e434f804a0d3a05cc0eb01710df603f807c839700740e580b900f90d9e2a68b0c86bf009401085cb069f42f437341d186620c9c0e842c185820ccc1928d72858331141938c38823304641998b87185909fe13f8bd7064a2f7213fc333065a2f4a13ec22b00fa09f41a78b8704fe2f541c082c117cd0d3e115827d00fa2e3c5c2833316ed09f603e827d051635ac1a78c3508ce1a621a7c3331ab90d26115846503f50cae51d83eb13050916355807d163234a436586d11b7609141958d9d07120e2c37f800318fe0c8a175c2ed05d60032178c2ef05e20032190cdf502a90a8627084ef1541023e58b91fd239a0702006c349011e0d3c47b88a90ad20a8445e8e9111d20034190870f11f10c8619090bd0d02120c2088efa869f160c37088a903d60d2647187db011f0d2447c869d011e22a4150871111790d2604786e111ee0d3c150c34911d20d7c1504349869222a402f81eb1d6e238a1afc6e11d3e3aec454920911f10d3e51088bc86931b84150434586ce0fb21a0c6ab07cd0c6635f86b084730e9451d4223844608e45ad42cd822209e20e1c60d0c02086a0bac7a50b1d023e04781750dca226a0bac1c3113a1a740ba889307b2072444841c391220fac371889682eb017c448408f912e0fac448400d83860b34006808f1d4a) (ReplayFast.packedGroup 6 0xfc5494219843a094c01c41b3807e06ca04dc09b014907c616284610149072601f89a907d62a3a04fc09f0149068629c84d70a5242d42c641779ef20292087c1ab07c20c3c087413f807e0bc481b408f807e023c4d9411b85be00e2054c3ef19e20fa2052c0a9014a04fc065c3cf1912130c17185230a824c12052c6e101520fac065408583e602142b980a50572050c12840cb8aea26fa054c03f0196068401f86b3135e032c05489530b0607ac2428a78815300fc0e48a9f019605dc18581f1140a12f405489af023611ec55241f1807e05ac4d7811b1aae2a920e4c03f02ee0c2c77c80ca82ef00fc065858302ee1b842b64177807e032c0e482a1015203cc95d87c31fc217b43f089af02ee28143708aa5007e1a6475b86671f6e2a2a0e4c1c903e2273c06541f1807e05dc5028a9f02362a940c48eb71515072601f8177140a032c27a8a9f034200fc0c48ea51515071e32281d083431b845524177807e26bc0ce93470e6e1fe408d87cb1549046e37080cb807e032c1a1813f135e1b9c77f8a8b0d5600fc09f80cb068626bc77f8a8b0ad221e4770888912a61e942c584cf0482083408d846918323a34838826e827f00fc09f8aa282bb22248d4412ba30a05cc0f840a9807e0862032c6ab1e0e42f402386810af219e434c812b0bea0a2a01cc0a9007e0cac0d083eb079e00e40ae80651142450c6dc80ef0f4a25fc292927b038e2612032c03f0072057405481a107d60cac0bb8a211112240c3d2858f14e2019201cc03f03423a9476b8038838f3d3c4be41a1807e0684496897b015208e44e9832b007e0f640e485450ad205cc44487a50b1214842918539038e28d47c48a38834300fc054832b047228844e940a981523de401f86e105ae0fac51e82eb119a0ff451b40a9807e0bac17e817f01520b5c1f588cd03420c141728b4685fb00fc16b83eb125a00fc1f585830dc207ac1a38a2c85d71b8477c803f05ae0fac51b803f05ae0fac51e863f007e0b5c1f5850509fa28d43f18a3885af1b8401f897b0aea261216ac03700760942165c03f094e26da065c03f01950a1e01f89b100be078208dc03f24521394275811a850b00fc142410b8c8a042a059c2870d31000600080b2858b000421a404f8002013a014c00100510b0e00084a88583000419041c38002070a15fc00114f90af600088fc856f000419742b380022862157c00108090a5e0008296855700044ba415580020552095c00102550a960008c5a853f000452d41bb800206ea14cc001059500ce000803285170004162428980020eba141c00114b109fe0008d84837b00040de427d80023bea13ac0010eb109ce000833883f700040fd427180022d22133c00106f1097e000889884bb00047c640bd800202f212cc0011be9094600082bc848b000457a423380022c1a118c00117bd08be00082b284570004577422780022b2a111c0011645087e0008b1e84370004601421380023352105c0010da9081e0008dc2840b00046e441fd80022dfa0f2c0011b99076e0008be483af000460341d1800233720e5c0011a6d070600081c0836b0004639419f8002086a0cac0011605060e0008b2082cf000458e415780022b0a0a6c0010745043e00083a0820b00045cf40f580022ff2071c001191503360008b4c810f000466340818002301203ec001073901160008d66805b00045ba40158c420462008c07d04e9000e008801300d6000c016401180261a0c05280010022011400a80811d4e021a040c0010022011404040158002004402282b316d6004c3418353008e01ac360849506fe18a406682e1002a0b0a066c0010022021c022c04500d5032e551805f135d023e1f5805f155901ae000808e802b11a493140138dc200040088a7b000201ac00986ab0d4e1afc2c24013800201140088013043604cc47e86e30af62d2400a895c808b1b1c065401380d61b8c008857b019a1b1c360804501c60bac0008d150026337a075c00119ad038e00080eb05650336000821b008b1b8c02240af85420032035c6e3002201ac5b5800100d61b8437180110566086c24e8cbf01ea29fc27888e280d700440668001002202bc093873100021b8c24e806b19ad02be0008a7b0021023e398801080d7038c07a84eb09ba498453c4063800229ea022cb6b002100e651883eb12f100760009022803710b429b80630bd500460088f06802b192c08c4011800200441aa81c1002a0c6c00d82970166155c00e803900d6106417e842d02fa14da01cc1711c5e065a00ec5571cb2076c0b8810f04c1006e00083550382004400a801d01ba037c10d8857060a035c022401582ae002a008c00102921acc23b83550382037406b80110296332c0578001029613540a4801b0b02005400883550382035c06e821b003a15ec82c907708d20c1414380390416023c13940af8002007408283e306f2067c64d8c7519c62fdc2ff80af04cd05169ab90aa821b174c0458373021904fe1f589bc823b17240f2411b87d626e208cc00119b5042600085310afe2c849aa883a81d70004584846e81cf0c0410340e180023362068c00107b903360008cb8817f000410940bb80020cea010c02105fd028e05190a501762d9c5af40bb8462089a059c5a30b36098414b409385120aa201cc30900720952045c60706f50096012863f0a0a)) (q (ReplayFast.packedGroup 6 0x82c035818681270f6c05d40818032024c06a818d0126006431780d5004a00dc09880810af2000c158904f024a0b9c363817901c9024e00c8025006e03a40e7809307761b1c34c4093804215e41ae4081810211e200cc0210052006401085790126137c027409389a202b40124019803200862bc8025004209e409a8247013a1644060408b83ba0ce2040c1df03c6000a03dc00d066a13a41f581d903c101ae098802480a70c3c15c403580d60fac029832b059606b401a806b07d6014c19582cb035a0fc403583eb00a60cac16581ad1dc20c8c0b9819d0a461cd403d405380d60fac0408327011606e402987c70019014e04581b90c8a01ac1f58081064e134c67980528117014c27c863e81033de4029c0810372465c029806b07d63aec74f821d0b0622240d68eb7004d014e00682e5014a13bc04081b900d60fac38387c30cae1854029808b024601a40388ddb0645022e1f580c501923944193405380d60fac0d6805302ba0c9c0628e50810302942be806b07d612cc26c8081001a03cc95d8707024201c4191844d025606b41e2840a8103136403583eb1df20c9c8068da50f2608743e18163007244d4752832310ca06b203dcf89037101ae56982ea808b13e40524035827a0292015c02b005f0fac4804025804a0b6c0178045073e00d2022c2db005e0744430804501a2171c0354045804a00bc16d803586e607c2017c311005e0114012808103e20d3c1c3807b006a4dc2040c02f008a06341e1860708ae10f4366851d12523d7a03dc02509321404052815709be0b12017c105005e097a035c39b0006144a022c0bf005f022c01282db008a00bc0f882b3049200e2017c4cf05b60b4c0f3802f0c2a0114148874b0f8a195a022c2db019a00bc0228093004a0b6c0f8806b062204b409b406b8ba6029413c812d0a020e6c0eb4045819a00bc2e9808b004a044c006806b00f607c404080a50a020e6c07182c900890206012821280f700bc04982da80d700bc2e982db053a4444366810c805f0334045802500d60b6c08c81f1042600bc13c80a509f61914103402f814a09e4088812d09f602c401787650e0202d404080f5044a01ea05ac02f0eca1c0495f8211004102c632281da80d701ac16d408b85b608ec010406b84920082012c0250621018e05a824e804b0b6c03181330c7e0b6c0318133004a01ac1cf825d10c20342035c2c505b6018c09781270266009408c806b03961b24045816500060ecc34b825c8117010c0748109016d01ae2ad86a90a3a02c403582bd040207a2031c02505b6022c0c181bf00c6072e2bc820a837f0ea40cac2490d31060e1628025023218843118ef9043d022e01280bf08220eb401281190c42188c0459357043d022e045868f0821022e35f80250dc2070408c86c904e20aac01c825524e6076c14681ca80c714740e04025855a022c0318025030610441d48e290d1e397a0c1c0250116174416d841b000607fc101824900f31a3c34c40258622022c15685d105b64dc4283860500f2144c1bd8495081e106c30180a50306079460b8195046206fc10280250509081617084c883cb07f4102843b03c9060e2e8851303fa4dc420780a5083612542e8850701160ab416d8183182e0b0a0c1c18326ae080a0c1c23108760afa045c5d105b64444207848d092a022c3668e5d09be15f426f8445050a060a0cac227032a0a0411542c38006144c161431184f20b6a156c5d109460b6c9b8847507820efc366826106220ab425c812f0afa04221afc45d01490d0610081e109a60cb619683eb138d04962aa84d1024900ae01582388447098411142db85b60142127c3410589088e2bd820a843f093c1af41578446087c21c8156845f1b3411743878a061b849b8422d8af60d04105421b8d560b12109c0cd01c210e41094137810210e410d4115826e0454006412f825e033401c8387023204cc075864b01c20e7c1164387856208b60da822d010d0d7656a86c1016d0d3619e835c846741641a640c1825e04a409a82f700c603ac0608445050908be117823309bd0e16128916d045d0d460b5853b06da43fa065c4230149003600683eb01961b842ba88b2819700341f580cb11610cd61a8833709e20cd2197c23f26260942192c32f07d625ba057c90f07d60c9201fc03f015d0e0e01f83ca80ef00fc03b4061807e0182049c03f0125008e01f8022804b00fc012402b807e00aa006c03f00190e0601f883e834b00fc0d2437d807e151a121c03f0485045e01f811686a300fc1a84201807e08021bcc03f0a950ca601f8328841b00fc1064373807e14620f0c03f03c1031e01f80c683d300fc0f441b9807e06e20d6c03f03590d9e01f85ba86cb00fc4234363807e1e1a1b0c03f0f290d7e01f87a084e300fc1384357807e43821a7c03f16010d1601f90dc868700fc41e433b807e220a19cc03f154d0cde01f8aa8866b00fc4794333807e26ca198c03f12ad0cbe01f8a08865b00fc556432b807e2ac2193c03f15550c9601f8954864700fc4ad4321807e256218ec03f13490c2e01f8874861300fc4384307807e2a32182c03f12910c0601f887285ff00fc4da42fd807e26c2178c03f12150bae01f89b685af00fc53f42c5807e1b9a15cc03f07c50a8601f8968851700fc5054253807e27e2120c03f13dd08e601f891c843b) (ReplayFast.packedGroup 6 0xfc02d83cf0db608dc0ae83ef0d3601b41b480e50d060de20aec2e3079e1b6c16e86a11eaa196432b86950b6a186476a415995d2050a0a9c0b10c7d0196032815906fa054c0a183eb02ba01b40af84cf00c613d40e484210dc20d8411b8c7882bf05641be815d139e01b20aec06502b20df437080350c3e11dc74986e1089a0d1c0ad8357063e457c08c415980ca3e9c03481530fb60de40ac806104e6027c276927b0f621c34308815282b31f6c1bc804f1d2631dc139815b02c20f1404f82f90342072205dc0bb2179055e065809d0995054e7d387db06f2026413940f58032037407a4143804e0c720a0c0f7046504fe07b801e80f701ec29b413d8132065a09dc0b50196029209cc0b50d310446088936c826f044428441358222143a06ac11101a9028608880a082670444285413182222e2a073c11101cd00360a0800c825f04e400640ab8156003204ec09d0019023e047800c8137026c00640dd81ba0032096c503001904ae27b800c825313f40064127825a0032092c1330019048e09a800c824304c4006411f85ee003207dc0fb001903f607e800c81ff03fc00640f781ee0032069c0d30019020e041800c811b023400640f981f20032089c129001904361e2834c81670dfc0594109865e43c2083c0db0445041632f83188207036c122401180220a6a000c0190001040600c82ae81eb036c61140f3803207e2074c01926e1039600c829681b700641aa40d588621432052c45f0149034622c80a48193116c05240c589e60292060c451014902fe22980a48177103c05240b788260292055c5010149027627d80a4812f11240524095888e0292047c09d0149021604b80a4810317dc052407b884e029203bc425014900be017823880db0c1c1f589a680cb0c141f5890880c3164c129405f86620fac488405b86120fac40c404f83260c0201fc30b07d62072015c57d09ea3efc17a402780be0fac013803f0056090405b83250afe013c145805b04a61bec11c838305721a042388699054a08fc8c2405b87d6009c01f802b068602dc192804b00321aac0dd90bd1e0e1a045f5804703f20aec20e404b8032120a015c3eb004e00fc0258253009e0a2c3ed8f6b0055012e02f8019007e02dc01383250afe0fac1a186ab00b615e40258f8080b7017c00c83550a91009e68080270fb6013c1f5805b064205ac0308d570069018602783eb00b60f64190816b204e1cdc3fc80190dba3a7c291837d00c20b5c03686830696008485e4061809e0fac19d80ab06d6019401c405b9dc2016c3878035003222243d283f30b1e003423180ae80bf013c162405b816e013c680832c809f1b84027803f07aa0ddc15c803502ce160c0f5869f0ade068c05b8e9f0fe23c5475786f1260e016c13290630d763edc13183ff0c36197416c404f8dc2013c8cb85bd009e02dc1f5805f06623be40d3405f806a00fc05b87b50649013e2de805f007e0fac0278253007e00348e3824309d20fac1b18365006a1a7432b87c31dfa0c3c2a18f2b1f5609fc8e792730999017e01a800d007e02dc5ac8324807f02dc083806100ee02dc1f58061007e0ce402f83d523661fc47579063012501e60528e17001901de75b81c8807f02dc030805f020e3fc40c781c903461b8401a856f0d123be400683eb0e66309c7308eeb0662101c0a980a5007e04ec74c406180be0184083807702f6187427a84691832085c26486890202040c89b82c680ef15c40c08f8080c3017c0308553020e471c7c040618aa644ca02fc10700ee00341f582c500be07bc1be8e9f0fea1f2403c806107d6017c16281ef06fa3a7c3f88e8900ee003405b832d1bf6023c19b406187d6017c16281ef06fa3a7c3fa87c900ee06cc05b832d01da0404081808501020184174807a8103056404a831680c30fac02f837d1d3e1fd43e4874f0e121fc40308077001a0c8409f80810071021600683eb00f308347f085ed00f101de1f582c5003206cc05b805f065a03fc2318fa5066e0df408384a1017e37e40528e9f00ee1fd43e4816300721a0c05d8084817f017c05b832d01fe3e94030837d07d646cc3fa87c9058a0064231833702f6041c7c480a500ee058c01c80bb03e6070c2b986408177347c17b40b78966071a05ac5fb014902c60528505001902b6304820e8133026400640938dc200d2047c1a3158902062fd83eb001a0b940408287066a1f1c716909b011e00d40348eb125ae101c7ad8fdc8103003417283eb00be1f74196832901e61cec0af8939023e185412d80c5038207cc083406b911205d2031c4ff0149013e01a8b590019010600c82610286082a010c681004201240208feb1c7901062bc851b004238a40ef8019067a010410585f30389010671480210bb2077c035403783f6061408a4029a156008634086988033008401b8029004a008401b82d500320a643708579006e0104105806301a101060128021006e0b5434183da806f00dc1e180250af21aac02080ad0ba613440278f5f08e64bd2027c18d006f008401b804e808300841178037a092009401b80190af20204001849d024a0102040c01926dd01ae2f98260803302040688081003201ac01090a7017501ae0498081003201ac06a86830459024e04080d080d7006401080db010203540358093045901ae00c8081004215e40cf83490822))) (q (q (ReplayFast.packedGroup 6 0xd4267802d080e00140968129006e221c021803d008e15c40de82d3023e00e42f7804d0c3e2d9432d404d8bde022c8fd8243062606440574037805a17442e58037023e00e40fa816a806f09440cf8cfd0242383c10c4005805a133c01a8049080e0014855803d110e15c42e885d50232187c02780af022200dc0268059036a03840f680e2809f2b8c13e809c800b00d402482f3053e001408c861f1f4e02ba002c29f006a15f42e886050c6e221c3018005000e010c02385710ac20a0c730905f0cce06440d580af006215ac5d0404989ea071a01bc36900e2062a016c4070bb201240168e3d00ae00dc01a806500ba133c0278887025a13d403182f306b6091c033807103ee017a033ce8703f9018e00d803f0a7a01c421080f0809f0174032802d00ae027401b8063008a02c401a806705e601bc08c861f009e02ba037c2a906b5019e052878b007d017631f8064806f019402e89cf00ba01240168e3d092a125c01b85151d2500de776815b011200dc1258698806f065401b405d805a38f42ec8049110e0172032c02d00ae0b1202ec09f016a1a6428a819880af000c010402d805a003402b402d868e00b202bc021058900b60068021058a00342ec8049110e054c00681f3004200d401c85c3005a1e2c017c0a506da02ba016c03900561764024888709a200b400d803f00de01145a88e2f014100b62ec8049110e0db402f80450c7d00ae267863e801b00ac06e836f001a07cc268802d05520a4c02b802f0bce2e4c15c8064805f01240ef816902fa0ad4236802f0186049c2bb84ac805f0b4c01c819b0c1602ac091935706ea03340848075021a006c75f802e80af00b4149802b01ba01240ef805705a206a407b925680af07cc02b933926ad015e26885e70d3101560078140805707cc015807c80a71a6404b8536801b0034016c1f300f90036006802b83e6039a006c00d01ba00ac0f984d10092077c01c802d092a02ac2498489025a01542b0854904de00d4029811505a6033403a803b0ace0dc2029c1711bfd00b606e802d025d00360f98039001a049c03d400d805a0374029860b05520032029c02d0056134402481df093e015c02e814d056e0c5409f805280bb0374149800c80af13442ec81df00ba03f4204829304d6042c2f082ce80ab048c03e402d83e600e4016812300f500b6268804903be00b4717826e805b07cc26880c903be0124015857700aa127c016810a80ab04ac79384691eda09ba016c293081100ae0158177043500ae02a81f30abe176401c81df0d5a1aac1ba82a306de0b140158057005a01cc03a812d00be13646db405783be1ab42ec805506ea0a8c0f986ab02da0b142f1803900ae01cc066405783e600e406e812d13160aa408d8b710442350a02ac6ab00aa0cfc19e8e61058901560f9855f0bb2012401c81df02da17bc26880670dd209a41cb811b00ee015c02a81d50bc201b46c5406783e6019c1b7813080cf03740338123092a07ea033c0dd13160aa40f984d10192019c01c4077814e007c1148150804f009c1c0405b804e0d8201fc027066500ee01389128037009c1784013804e0a82008c01902c5000e78380030032004406e81450175004608180038d02000a005c147003d000e001800b002603cc0088e3d0201004e013801301720692005c0e50d52002c000c0010165000e00180db0d021be424b8e3d032a07ea009c1650d7e036400c803f007600640b286610036004c18680d9015615ec06d8251095e11ac03b805b06b2039c04282550102047203bc0db0af600ec257846b0aaa059406c800b0a6e01dc126405b80160ad201dc01b02ca1afc06c80b70912025401380190cc2004c186857b00160c0c01d805b072643340638b2a80b7009c2bd80db02aa059a01dc5611f9e06c200dc0d902ca15ec06d800b01be006c44784af020a455404a80bf0ab2053c711805b04dd006e0b285d701b20314055866100161554244846b012201dc34b86450a6e0d7c2f5801b02e600ec11e80a0820b05942eb86bf01b20314330857b01b60064005888f095e15848aa8095018202fc2c0810504760a4c86686130a4d041606d81fb04ae34e408a40df82ca1afc06c8019007f00fc494848a807f037c06b800b0ab2053c01f831a81b305942bd80db001604142ae814f1c4606bc1cc83950026223c8aa826f04120362082c16502ea1aac354810482eb059434b86e101b617040ba864519f905d606a8019023e191401c816b8bde33e20b3c01d034905962bd80db0582146a0b1c295054e000a07fc5910a9e03fc26385351c91058601c815f81ce01ea0aec1710106065a0acc54f0ab6082a0a2c4ef01d5050e24a8886820f009c17f40d1939e0b12064c27b0289029601382fc813b009c0d2407d807201ee16f805080db009c063406780a2021c11a80e080cb099c03e803080c3032c04e80c880b7398c033404f86d2170a014c0d10052029201fc2b500f500c60ac82c5006200fc0278f07217a1a0434c8fcb008e221c2fa8106806301940ac837d028600fc01c807514e213ac2f787a91ee23bcc2218030807f05641be805b0392137401f405b8196016c030817b0b0214da02dc14305c60564032837d0a7605ac1e68ef107de0d441b4803906f202d41ba403f82b20df40328ddf0f561f243d88f130f4a3aec0a182e307d6) (ReplayFast.packedGroup 5 0x401380431bb6001c0468083013200ec00f4027806e00b4000801502e6065c09e808d010600e401d801f05de01ec0698f610246044c0138cc10b21012e0168583000200cc0b98197027a026c01c802500f6048c0754007800e05bc02a402589c613ac01e400195d2006401284f101d6000485e82c480774cbc898814b04ea027200cc019002a00d2012c03d09d20bcc025811701d603bc1e68161009a02d40128069013e06dc01d4025809a009402b404b807a13a42c0817b01d6012c02680cb0a6d015e025800101960d7a027c0930079007600e80350032003e00090bc8007000c007402f800600ba026c0030269012e00181328053000c014402180060082024c0030681010e0018242807b000c0f0403780060d9a019c003015d00b600180a4803b00740754015800603a400a401d800613a427881e115d20292008c04d013900361e2804300d9000e001803301a1000e01980030af6036c0068011005a12b2006c0030d06006401980db003a035c2bd8003017a082c0068186806700dc01c815f006500de02482c5007a000c0f980370022127424d80d70d0602f2018c04b00610136087803080470ddc011404586ee016a021ca29006101063558030806f012401e8001006e0b1201ec033059a0064162803309ea0bb429740338066010400c803c808300cc09682c4807b000406e803782021a0c0014033939e0b1407a800301b600b63418158803b0074255402784d200c200ec02d04a1003e052931d007d0006000800f008a071a00bcea50061003e00080c10d32145400b400580fe0d4c04e400180020014016801d001e027200bcf070589003e2a882c48003144401b802d008e009c01e8497038209b414480170a2a001400780e700020b12007c511006e00b40238027007a125c144800f023e048c01c8041021200ca020c5150d3100f62888037008e009c002802d110e3ee42cb813521da15fc0698251023e048c01c85ef015a429201bc515008e009c01b8259000a0b1201bc02d008e009c0028037026a125c0e081e304ee191c30780d51e4e052496a801f062e454a01bc047004e00b401b8497024a221c86d819e806f011c0138515005a09440e0811f0246078c13b80390b3216842d38b9500820d1405680a2804f17440a140058dc200d40168005004e0a24052861f0232174444380430709009e01b8005006a133c20382d3004e13d4052861f16ca46d2013c2d3006e00140168407026e125424b81c104b600fc2108035099e009c29687970f3212ec7b887f5007a01c400d83c500b63d0c036403d85f610fa01bc005006a101c0968129014a00fc21087d8800b)) (q (ReplayFast.packedGroup 4 0xa000c0010005002627180ea8007001c00486a3001a041c2b2800300260f540118eaa8007000c00d816f001200340838011007e0054065857f0a6d00560038009001a041c2b281d2801b003400487ed000e0a3c01a40118fa6001a004c0070012041c00b806b00250026004800d8d66024a004c0070006006c01a861f0ad61a74162800d24ca1fc43fa8eaf0f921ad4333923b02a6001c2718cef0ca5000e004802b000e000c0098011006a187c2b5869d0f961fc43fa8eaf0f921ad488e865280231b84004c003002628840834003800e000c08384e50a7642343d28ebb1d3e005a001c0170006002400381890125000e00380170d4600fc0bd80450006004407681cd0aa638dc03c40118dea001a004c12901fd000e17280030125001e0168015003a007c008803302de00dc00a8035000e033c0ae8232800f00dc00380fb00123a4a008c011005e00f429d8015006a009c1b4836d013a00e43418138802300bc01e853b002a00d400f802521721e9475d8e9f004e01041b48010803f007c00a804e805f0054049401f803e2884021402785c60f3c054401f808600cc0008015006a160c01883c91ec2133c012804905de00e404d813a802b00b400a801f02fe0004013811f007200bc0434027805a0b8c028401f8066012c01e8037005a) (ReplayFast.packedGroup 2 0x1a000c00c8001001e03aa000c4cf00020122001c003006900060038009000600040088019023e00d42bf80cb0052004c08980f901fa0184010869706fe001402980470015004e0018035019600a410a8156802301f40088001011e04ea008c009000d003604980038aea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28246 : (runProg 6 (evenMask 217) (s28246,get4 s28246 0) p28246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h56 h63 h64 h78 h80 h87 h91 h92 h106 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u106 Z2271 106) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s28246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z5263,Z933,Z933⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7133 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2708 113)⟩,⟨⟨Z167,Z4564,Z167,Z167⟩,⟨Z1101,Z5615,Z1101,Z1101⟩,⟨Z1964,(R (R Z7305 u16 16) u80 80),Z1964,Z1964⟩,(R u124 (R u106 Z2984 106) 124)⟩,⟨⟨Z341,(R Z4904 u78 78),Z341,Z341⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z6368 u30 30),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2088,Z7399,Z2088,Z2088⟩,Z3359⟩,⟨⟨Z573,(R Z5081 u78 78),Z573,Z573⟩,⟨Z1493,(R (R Z6885 u16 16) u80 80),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7654 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3652⟩⟩,⟨⟨⟨Z35,(R Z4152 u78 78),Z35,Z35⟩,⟨Z997,Z5316,Z997,Z997⟩,⟨(R u43 Z1789 43),Z7191,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2749 56)⟩,⟨⟨Z188,(R Z4752 u78 78),Z188,Z188⟩,⟨Z1130,Z5754,Z1130,Z1130⟩,⟨Z1987,(R (R Z7327 u16 16) u80 80),Z1987,Z1987⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R Z378 u16 16),Z4929,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1307,(R Z6580 u30 30),Z1307,Z1307⟩,⟨(R u43 Z2212 43),Z7442,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3451⟩,⟨⟨(R u45 Z627 45),(R Z5122 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1515,(R (R Z6924 u16 16) u80 80),Z1515,Z1515⟩,⟨(R u113 Z2511 113),(R Z7697 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z5410,Z1021,Z1021⟩,⟨Z1860,Z7234,Z1860,Z1860⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨(R u65 Z239 65),Z4776,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1150 23),(R Z5992 u92 92),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2032,(R (R Z7348 u16 16) u80 80),Z2032,Z2032⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z405 u80 80),Z4982,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,(R (R Z6764 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u45 Z2300 45),Z7507,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3496⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5165 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1570 u78 78),(R Z6961 u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2530 49),(R Z7777 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1050,Z5471,Z1050,Z1050⟩,⟨(R Z1889 u108 108),(R Z7263 u30 30),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z294 u78 78),Z4827,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1209 23),(R (R Z6280 u16 16) u80 80),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2059 56),(R (R Z7371 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u106 Z500 106),(R Z5057 u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z6784 u30 30),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z7599 u30 30),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u91 Z1610 91),(R Z7004 u30 30),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u113 Z2604 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z5270,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1754,(R (R Z7173 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2718 113)⟩,⟨⟨Z175,Z4656,Z175,Z175⟩,⟨Z1108,Z5645,Z1108,Z1108⟩,⟨Z1970,(R (R (R Z7310 u16 16) u80 80) u92 92),Z1970,Z1970⟩,(R u124 (R u106 Z2988 106) 124)⟩,⟨⟨(R Z349 u87 87),(R Z4910 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1254,(R Z6460 u30 30),Z1254,Z1254⟩,⟨(R Z2098 u120 120),Z7411,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3395⟩,⟨⟨(R Z588 u16 16),(R Z5091 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1497,Z6906,Z1497,Z1497⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7658 u30 30),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4164 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,Z5322,Z1001,Z1001⟩,⟨(R u107 Z1827 107),Z7204,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2768⟩,⟨⟨Z192,(R Z4758 u78 78),Z192,Z192⟩,⟨Z1134,Z5763,Z1134,Z1134⟩,⟨Z1991,(R (R (R Z7333 u16 16) u80 80) u92 92),Z1991,Z1991⟩,(R u109 Z3139 109)⟩,⟨⟨Z385,Z4937,Z385,Z385⟩,⟨Z1315,(R (R Z6592 u30 30) u55 55),Z1315,Z1315⟩,⟨(R u43 Z2217 43),(R Z7449 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3456⟩,⟨⟨(R u109 Z659 109),(R Z5141 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1546,(R (R Z6928 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u113 Z2516 113),(R Z7730 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,Z5435,Z1028,Z1028⟩,⟨Z1866,(R Z7239 u30 30),Z1866,Z1866⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z262,Z4784,Z262,Z262⟩,⟨(R u23 Z1160 23),(R (R Z6040 u16 16) u80 80),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2046,(R (R (R Z7354 u16 16) u80 80) u92 92),Z2046,Z2046⟩,(R u128 Z3196 128)⟩,⟨⟨(R u65 Z437 65),Z5002,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,(R (R Z6768 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u45 Z2311 45),(R (R Z7522 u30 30) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3524⟩,⟨⟨(R Z750 u47 47),(R Z5176 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1575,Z6971,Z1575,Z1575⟩,⟨(R u113 Z2550 113),(R (R Z7784 u30 30) u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4427,Z141,Z141⟩,⟨Z1076,Z5481,Z1076,Z1076⟩,⟨(R u109 Z1918 109),(R (R Z7293 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2964⟩,⟨⟨(R Z298 u78 78),Z4849,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1215,Z6304,Z1215,Z1215⟩,⟨(R u56 Z2065 56),(R (R Z7377 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3317⟩,⟨⟨Z512,(R Z5063 u78 78),Z512,Z512⟩,⟨Z1425,(R Z6797 u30 30),Z1425,Z1425⟩,⟨(R u45 Z2333 45),(R Z7603 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3615⟩,⟨⟨Z894,Z5217,Z894,Z894⟩,⟨(R (R Z1647 u30 30) u64 64),Z7032,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2617 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4128 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5280,Z989,Z989⟩,⟨Z1769,(R (R Z7177 u16 16) u80 80),Z1769,Z1769⟩,(R u113 Z2726 113)⟩,⟨⟨Z180,(R Z4733 u78 78),Z180,Z180⟩,⟨(R Z1121 u30 30),Z5712,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1979,(R (R Z7318 u16 16) u80 80),Z1979,Z1979⟩,(R u106 Z2992 106)⟩,⟨⟨Z353,(R Z4914 u78 78),Z353,Z353⟩,⟨(R u91 Z1283 91),(R (R Z6536 u30 30) u92 92),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u106 Z2199 106),Z7423,(R u106 Z2199 106),(R u106 Z2199 106)⟩,Z3417⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5095 u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1501,Z6915,Z1501,Z1501⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7679 u55 55),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z5363,Z1005,Z1005⟩,⟨Z1837,(R Z7217 u92 92),Z1837,Z1837⟩,Z2778⟩,⟨⟨(R u65 Z221 65),(R Z4763 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5781,Z1140,Z1140⟩,⟨Z1995,(R (R Z7337 u16 16) u80 80),Z1995,Z1995⟩,(R Z3153 u127 127)⟩,⟨⟨Z392,Z4950,Z392,Z392⟩,⟨Z1322,Z6696,Z1322,Z1322⟩,⟨(R u107 Z2235 107),(R Z7455 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3463⟩,⟨⟨(R Z665 u78 78),(R Z5149 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1552,Z6934,Z1552,Z1552⟩,⟨(R u113 Z2521 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4274,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u92 92),Z5455,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,(R (R Z7248 u30 30) u92 92),Z1875,Z1875⟩,(R u56 Z2859 56)⟩,⟨⟨Z270,Z4797,Z270,Z270⟩,⟨(R (R u23 Z1173 23) u55 55),(R (R Z6236 u16 16) u80 80),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z2051,(R (R (R Z7360 u16 16) u80 80) u92 92),Z2051,Z2051⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z455 u105 105),Z5010,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R Z1357 u92 92),(R (R Z6773 u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7569 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3543⟩,⟨⟨(R Z774 u80 80),Z5197,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 Z1582 63),Z6980,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2554 113),Z7833,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3845⟩⟩,⟨⟨⟨Z159,Z4513,Z159,Z159⟩,⟨(R Z1090 u87 87),Z5501,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2972 u42 42) u60 60)⟩,⟨⟨Z309,Z4859,Z309,Z309⟩,⟨(R u56 Z1220 56),Z6320,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2069 56),(R (R Z7384 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3327⟩,⟨⟨(R u107 Z547 107),(R Z5068 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z6826 u55 55),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7639,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3619⟩,⟨⟨Z907,Z5238,Z907,Z907⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7055 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R Z2652 u60 60),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4145 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5293,Z993,Z993⟩,⟨(R u106 Z1774 106),(R (R Z7183 u16 16) u80 80),(R u106 Z1774 106),(R u106 Z1774 106)⟩,(R u56 Z2737 56)⟩,⟨⟨Z184,Z4743,Z184,Z184⟩,⟨Z1126,Z5727,Z1126,Z1126⟩,⟨Z1983,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1983,Z1983⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z360,Z4924,Z360,Z360⟩,⟨(R u91 Z1292 91),(R Z6556 u92 92),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),Z7430,(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,Z3433⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z5117 u78 78),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1509,(R (R Z6920 u16 16) u80 80),Z1509,Z1509⟩,⟨(R u113 Z2507 113),(R Z7689 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5375,Z1009,Z1009⟩,⟨Z1853,Z7227,Z1853,Z1853⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z231 65),Z4771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1145,Z5818,Z1145,Z1145⟩,⟨(R (R Z2020 u47 47) u55 55),(R (R Z7341 u16 16) u80 80),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4958,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1339,(R (R Z6732 u16 16) u80 80),Z1339,Z1339⟩,⟨(R u43 Z2247 43),(R Z7459 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3488⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5157 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1563,Z6942,Z1563,Z1563⟩,⟨(R u49 Z2526 49),(R Z7757 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4332,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u92 92),Z5464,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1884 u108 108),(R Z7255 u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩,⟨⟨Z285,Z4805,Z285,Z285⟩,⟨(R u23 Z1204 23),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u56 Z2055 56),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z488,Z5016,Z488,Z488⟩,⟨(R u91 Z1400 91),(R (R Z6777 u16 16) u80 80),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2321 109),Z7586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3582⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5203,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u23 Z1592 23) 63),(R (R Z6992 u30 30) u92 92),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u113 Z2558 113),Z3854⟩⟩,⟨⟨⟨Z163,Z4554,Z163,Z163⟩,⟨Z1095,Z5608,Z1095,Z1095⟩,⟨Z1947,(R (R Z7301 u16 16) u80 80),Z1947,Z1947⟩,(R u106 Z2978 106)⟩,⟨⟨Z330,Z4866,Z330,Z330⟩,⟨Z1241,(R Z6340 u55 55),Z1241,Z1241⟩,⟨Z2080,(R (R (R Z7389 u16 16) u55 55) u80 80),Z2080,Z2080⟩,Z3351⟩,⟨⟨(R u107 Z556 107),(R Z5077 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z6849 u30 30),Z1477,Z1477⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7647 u92 92),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3635⟩,⟨⟨Z927,Z5258,Z927,Z927⟩,⟨(R u128 Z1666 128),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u124 Z2669 124),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z5266,Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7138 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2712 113)⟩,⟨⟨Z172,Z4570,Z172,Z172⟩,⟨Z1102,Z5620,Z1102,Z1102⟩,⟨Z1965,(R (R Z7307 u16 16) u80 80),Z1965,Z1965⟩,(R u124 Z2985 124)⟩,⟨⟨Z344,(R Z4905 u78 78),Z344,Z344⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z6416 u30 30),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2090,(R Z7401 u92 92),Z2090,Z2090⟩,Z3375⟩,⟨⟨Z579,(R Z5083 u78 78),Z579,Z579⟩,⟨Z1494,(R (R Z6901 u16 16) u80 80),Z1494,Z1494⟩,⟨Z2435,(R Z7655 u30 30),Z2435,Z2435⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4156 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,Z5317,Z998,Z998⟩,⟨(R u107 Z1815 107),(R Z7192 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2750 56)⟩,⟨⟨Z189,(R Z4753 u78 78),Z189,Z189⟩,⟨Z1131,Z5756,Z1131,Z1131⟩,⟨Z1988,(R (R Z7328 u16 16) u80 80),Z1988,Z1988⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z379 u16 16),Z4930,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1309,(R Z6584 u30 30),Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R (R Z7444 u30 30) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3452⟩,⟨⟨(R u45 Z628 45),(R Z5125 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1516,(R (R Z6925 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u113 Z2512 113),Z7716,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,Z5432,Z1022,Z1022⟩,⟨Z1862,(R Z7235 u55 55),Z1862,Z1862⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z244,Z4777,Z244,Z244⟩,⟨(R u23 Z1151 23),(R Z5996 u30 30),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2035,(R (R Z7349 u16 16) u80 80),Z2035,Z2035⟩,(R u128 Z3188 128)⟩,⟨⟨Z406,Z4983,Z406,Z406⟩,⟨Z1350,(R (R Z6765 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u45 Z2301 45),(R Z7509 u55 55),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5167 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1571 u78 78),(R Z6962 u30 30),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2531 49),(R (R Z7779 u30 30) u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4362,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1056 23),Z5473,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1890,Z7276,Z1890,Z1890⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z295 u78 78),Z4828,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R (R Z6284 u16 16) u55 55) u80 80),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2061 56),(R (R Z7373 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u106 Z501 106),(R Z5058 u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z6788,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨Z2329,(R Z7600 u30 30),Z2329,Z2329⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5213,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z7005 u30 30),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2605 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z5272,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1755 u42 42),(R (R Z7174 u16 16) u80 80),(R Z1755 u42 42),(R Z1755 u42 42)⟩,(R u113 Z2719 113)⟩,⟨⟨Z176,Z4668,Z176,Z176⟩,⟨Z1111,Z5708,Z1111,Z1111⟩,⟨Z1973,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1973,Z1973⟩,(R u106 Z2989 106)⟩,⟨⟨(R Z350 u87 87),(R Z4911 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1276 u27 27),Z6476,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R Z2099 u120 120),(R Z7413 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3397⟩,⟨⟨(R Z590 u16 16),(R Z5092 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1498,(R Z6907 u92 92),Z1498,Z1498⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7662,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,Z5325,Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z7205 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2769⟩,⟨⟨Z193,(R Z4759 u78 78),Z193,Z193⟩,⟨Z1136,Z5766,Z1136,Z1136⟩,⟨Z1992,(R (R (R Z7334 u16 16) u30 30) u80 80),Z1992,Z1992⟩,(R u109 Z3141 109)⟩,⟨⟨Z386,Z4939,Z386,Z386⟩,⟨Z1316,(R Z6620 u55 55),Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R (R Z7450 u55 55) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3458⟩,⟨⟨(R u109 Z660 109),(R Z5143 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1547,(R (R (R Z6929 u16 16) u55 55) u80 80),Z1547,Z1547⟩,⟨(R u113 Z2517 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩⟩,⟨⟨⟨Z87,Z4248,Z87,Z87⟩,⟨Z1031,Z5438,Z1031,Z1031⟩,⟨Z1869,Z7241,Z1869,Z1869⟩,(R u56 Z2852 56)⟩,⟨⟨Z263,Z4786,Z263,Z263⟩,⟨(R u23 Z1162 23),(R Z6068 u30 30),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2047,(R (R (R Z7356 u16 16) u80 80) u92 92),Z2047,Z2047⟩,(R u128 Z3197 128)⟩,⟨⟨(R u65 Z440 65),Z5003,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z6769 u16 16) u80 80) u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7526 u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3528⟩,⟨⟨Z761,(R Z5185 u78 78),Z761,Z761⟩,⟨(R u63 Z1576 63),(R Z6972 u92 92),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2551 113),(R Z7787 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩⟩,⟨⟨⟨Z150,Z4430,Z150,Z150⟩,⟨Z1077,Z5483,Z1077,Z1077⟩,⟨(R u109 Z1924 109),(R (R Z7294 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z299 u78 78),Z4851,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1216 56),Z6308,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2066 56),(R (R Z7378 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3324⟩,⟨⟨(R u43 Z519 43),(R Z5064 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1427,Z6801,Z1427,Z1427⟩,⟨(R u45 Z2337 45),Z7628,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3616⟩,⟨⟨Z904,Z5220,Z904,Z904⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7037 u16 16) u80 80),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R Z2626 u123 123),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z5283,Z990,Z990⟩,⟨Z1770,(R (R (R Z7178 u16 16) u80 80) u92 92),Z1770,Z1770⟩,Z2731⟩,⟨⟨Z181,Z4734,Z181,Z181⟩,⟨Z1122,Z5715,Z1122,Z1122⟩,⟨Z1980,(R (R Z7320 u16 16) u80 80),Z1980,Z1980⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z354,(R Z4916 u78 78),Z354,Z354⟩,⟨(R u91 Z1284 91),(R Z6540 u92 92),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u106 Z2200 106),(R Z7424 u92 92),(R u106 Z2200 106),(R u106 Z2200 106)⟩,Z3418⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5097 u78 78),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1503,(R (R Z6917 u16 16) u80 80),Z1503,Z1503⟩,⟨(R u49 Z2496 49),(R Z7682 u55 55),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z5368,Z1006,Z1006⟩,⟨Z1847,(R Z7218 u30 30),Z1847,Z1847⟩,Z2779⟩,⟨⟨(R u65 Z225 65),(R Z4766 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z5789,Z1142,Z1142⟩,⟨Z1996,(R (R Z7338 u16 16) u80 80),Z1996,Z1996⟩,Z3158⟩,⟨⟨Z395,Z4955,Z395,Z395⟩,⟨Z1323,(R (R Z6715 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u107 Z2237 107),(R Z7456 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3464⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5150 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1554,Z6935,Z1554,Z1554⟩,⟨Z2522,(R (R Z7739 u30 30) u92 92),Z2522,Z2522⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1038,Z5456,Z1038,Z1038⟩,⟨Z1876,(R Z7250 u92 92),Z1876,Z1876⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨Z276,Z4802,Z276,Z276⟩,⟨Z1201,(R (R Z6244 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u56 Z2052 56),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3204⟩,⟨⟨Z459,Z5012,Z459,Z459⟩,⟨(R Z1359 u92 92),(R (R Z6774 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2317 109),Z7574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3553⟩,⟨⟨(R Z775 u80 80),Z5198,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u23 Z1586 23),(R Z6982 u92 92),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2555 113),(R Z7834 u55 55),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3847⟩⟩,⟨⟨⟨Z160,Z4514,Z160,Z160⟩,⟨(R Z1091 u87 87),Z5598,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1936 109),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u23 Z310 23),Z4860,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u56 Z1221 56),Z6328,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2076,(R (R (R Z7385 u16 16) u55 55) u80 80),Z2076,Z2076⟩,Z3328⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5071 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1437 u27 27) u60 60),Z6837,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2357 109),Z7641,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3620⟩,⟨⟨Z920,Z5239,Z920,Z920⟩,⟨Z1653,(R (R Z7056 u16 16) u80 80),Z1653,Z1653⟩,(R u124 Z2662 124),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4146 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,Z5296,Z994,Z994⟩,⟨(R u106 Z1775 106),(R (R Z7184 u16 16) u80 80),(R u106 Z1775 106),(R u106 Z1775 106)⟩,(R u56 Z2745 56)⟩,⟨⟨Z185,Z4746,Z185,Z185⟩,⟨Z1127,Z5730,Z1127,Z1127⟩,⟨Z1984,(R (R Z7324 u16 16) u80 80),Z1984,Z1984⟩,Z3105⟩,⟨⟨Z365,Z4926,Z365,Z365⟩,⟨(R u91 Z1293 91),(R Z6564 u92 92),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),Z7432,(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,Z3434⟩,⟨⟨Z618,(R Z5118 u78 78),Z618,Z618⟩,⟨Z1510,(R (R Z6921 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u113 Z2508 113),(R Z7690 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4213,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z5377,Z1016,Z1016⟩,⟨Z1856,(R Z7228 u92 92),Z1856,Z1856⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z232 65),Z4773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5830,Z1146,Z1146⟩,⟨(R (R Z2021 u47 47) u55 55),(R (R (R Z7343 u16 16) u80 80) u92 92),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z402,Z4961,Z402,Z402⟩,⟨Z1340,(R (R Z6748 u16 16) u80 80),Z1340,Z1340⟩,⟨(R u43 Z2249 43),Z7484,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3489⟩,⟨⟨(R Z696 u30 30),(R Z5158 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1566 u78 78),Z6944,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2527 49),(R Z7764 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5465,Z1042,Z1042⟩,⟨(R Z1885 u108 108),(R Z7257 u30 30),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z286,Z4806,Z286,Z286⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2056,(R (R (R Z7366 u16 16) u30 30) u80 80),Z2056,Z2056⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u106 Z489 106),Z5019,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u91 Z1403 91),Z6779,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2325 109),(R (R Z7588 u30 30) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5206,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 Z1599 91),(R Z6997 u92 92),(R u91 Z1599 91),(R u91 Z1599 91)⟩,Z2574,Z3861⟩⟩,⟨⟨⟨Z164,Z4556,Z164,Z164⟩,⟨Z1096,Z5609,Z1096,Z1096⟩,⟨Z1955,(R (R Z7302 u16 16) u80 80),Z1955,Z1955⟩,Z2979⟩,⟨⟨Z331,Z4878,Z331,Z331⟩,⟨Z1244,Z6344,Z1244,Z1244⟩,⟨Z2082,(R (R Z7390 u16 16) u80 80),Z2082,Z2082⟩,Z3352⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5078 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1489 u30 30),(R Z6850 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2363 109),(R Z7648 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3637⟩,⟨⟨Z930,Z5259,Z930,Z930⟩,⟨(R (R Z1672 u80 80) u92 92),(R (R Z7066 u16 16) u80 80),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R u124 Z2674 124),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5268,Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7140 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2713 113)⟩,⟨⟨Z173,Z4572,Z173,Z173⟩,⟨Z1105,Z5627,Z1105,Z1105⟩,⟨Z1967,(R (R Z7308 u16 16) u80 80),Z1967,Z1967⟩,(R u124 (R u106 Z2986 106) 124)⟩,⟨⟨(R Z347 u87 87),(R Z4906 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),Z6444,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2093,(R Z7402 u30 30),Z2093,Z2093⟩,Z3378⟩,⟨⟨(R Z586 u16 16),(R Z5086 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,Z6904,Z1495,Z1495⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7656 u30 30),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4158 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5319,Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z7193 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2754⟩,⟨⟨Z190,(R Z4755 u78 78),Z190,Z190⟩,⟨Z1132,Z5759,Z1132,Z1132⟩,⟨Z1989,(R (R Z7330 u16 16) u80 80),Z1989,Z1989⟩,(R u45 Z3125 45)⟩,⟨⟨Z380,Z4932,Z380,Z380⟩,⟨Z1310,(R Z6585 u30 30),Z1310,Z1310⟩,⟨(R u43 Z2214 43),(R Z7445 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3454⟩,⟨⟨(R u45 Z634 45),(R Z5138 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1517,(R (R Z6926 u16 16) u80 80),Z1517,Z1517⟩,⟨(R u113 Z2513 113),Z7721,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4228,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5433,Z1025,Z1025⟩,⟨Z1863,Z7236,Z1863,Z1863⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨Z247,Z4779,Z247,Z247⟩,⟨(R u23 Z1154 23),Z6008,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2043,(R (R Z7351 u16 16) u80 80),Z2043,Z2043⟩,Z3191⟩,⟨⟨(R u1 Z414 1),Z4986,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,(R (R Z6766 u16 16) u80 80),Z1351,Z1351⟩,⟨(R u45 Z2309 45),(R Z7512 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3517⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5170 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1572,Z6967,Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R Z7782 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4364,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1057 23),Z5474,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u45 Z1892 45),Z7281,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2942 u105 105) u123 123)⟩,⟨⟨Z296,Z4833,Z296,Z296⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z6288 u16 16) u80 80),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u56 Z2063 56),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u106 Z505 106),(R Z5060 u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R u91 Z1412 91) u123 123),Z6794,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2331 45),(R Z7601 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5214,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,(R (R Z7006 u30 30) u55 55),Z1625,Z1625⟩,(R u113 Z2613 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z5275,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1756 u42 42),(R (R Z7175 u16 16) u80 80),(R Z1756 u42 42),(R Z1756 u42 42)⟩,(R u113 Z2720 113)⟩,⟨⟨Z178,Z4702,Z178,Z178⟩,⟨Z1114,Z5709,Z1114,Z1114⟩,⟨Z1975,(R (R Z7315 u16 16) u80 80),Z1975,Z1975⟩,Z2990⟩,⟨⟨(R Z351 u87 87),(R Z4912 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1278 u27 27),(R Z6496 u92 92),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2100 u120 120),(R Z7414 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3399⟩,⟨⟨(R Z591 u16 16),(R Z5093 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1499,(R Z6908 u30 30),Z1499,Z1499⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7664 u55 55),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z5342,Z1003,Z1003⟩,⟨(R u107 Z1830 107),Z7215,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2770⟩,⟨⟨(R u1 Z200 1),(R Z4760 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1137,Z5769,Z1137,Z1137⟩,⟨Z1993,(R (R Z7335 u16 16) u80 80),Z1993,Z1993⟩,(R u109 Z3150 109)⟩,⟨⟨Z389,Z4942,Z389,Z389⟩,⟨Z1317,Z6624,Z1317,Z1317⟩,⟨(R u43 Z2223 43),(R Z7451 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3460⟩,⟨⟨(R u109 Z663 109),(R Z5146 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1549,(R (R Z6930 u16 16) u80 80),Z1549,Z1549⟩,⟨(R u113 Z2518 113),(R (R Z7734 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4254,Z88,Z88⟩,⟨Z1034,Z5441,Z1034,Z1034⟩,⟨Z1870,Z7244,Z1870,Z1870⟩,(R u56 Z2853 56)⟩,⟨⟨Z267,Z4789,Z267,Z267⟩,⟨(R u23 Z1165 23),Z6124,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2048,(R (R (R Z7357 u16 16) u80 80) u92 92),Z2048,Z2048⟩,(R u128 Z3198 128)⟩,⟨⟨(R u65 Z446 65),Z5004,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z6770 u16 16) u30 30) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2313 109),(R Z7534 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩,⟨⟨(R Z772 u80 80),Z5193,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u23 Z1580 23),(R Z6973 u30 30),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2552 113),(R (R Z7788 u30 30) u55 55),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3831⟩⟩,⟨⟨⟨Z156,Z4432,Z156,Z156⟩,⟨Z1078,Z5486,Z1078,Z1078⟩,⟨(R u109 Z1925 109),(R (R Z7295 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨Z300,Z4854,Z300,Z300⟩,⟨(R u56 Z1217 56),(R Z6312 u92 92),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2067,(R (R Z7379 u16 16) u80 80),Z2067,Z2067⟩,Z3325⟩,⟨⟨(R u107 Z542 107),(R Z5065 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1430,(R Z6820 u30 30),Z1430,Z1430⟩,⟨(R u45 Z2338 45),(R Z7633 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3617⟩,⟨⟨Z905,Z5236,Z905,Z905⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7053 u16 16) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2628,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4132 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z5287,Z991,Z991⟩,⟨(R u106 Z1771 106),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u106 Z1771 106),(R u106 Z1771 106)⟩,Z2734⟩,⟨⟨Z182,Z4740,Z182,Z182⟩,⟨Z1124,Z5720,Z1124,Z1124⟩,⟨Z1981,(R (R Z7321 u16 16) u80 80),Z1981,Z1981⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z356,(R Z4919 u78 78),Z356,Z356⟩,⟨Z1286,(R Z6548 u92 92),Z1286,Z1286⟩,⟨(R u106 Z2201 106),(R Z7425 u30 30),(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z3420⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5100 u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1504,(R (R Z6918 u16 16) u80 80),Z1504,Z1504⟩,⟨(R u49 Z2505 49),Z7683,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,Z5373,Z1007,Z1007⟩,⟨Z1849,Z7223,Z1849,Z1849⟩,Z2780⟩,⟨⟨(R u65 Z226 65),Z4768,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1143,Z5791,Z1143,Z1143⟩,⟨(R (R Z2017 u47 47) u55 55),(R (R Z7339 u16 16) u80 80),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R Z3179 u64 64)⟩,⟨⟨Z398,Z4956,Z398,Z398⟩,⟨Z1327,(R Z6722 u30 30),Z1327,Z1327⟩,⟨(R u107 Z2239 107),(R Z7457 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3465⟩,⟨⟨(R Z693 u16 16),(R Z5152 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1556,(R Z6936 u92 92),Z1556,Z1556⟩,⟨(R u49 Z2523 49),(R Z7752 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),Z5459,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,(R Z7251 u92 92),Z1879,Z1879⟩,(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩,⟨⟨Z277,Z4803,Z277,Z277⟩,⟨(R u23 Z1202 23),(R (R Z6248 u16 16) u80 80),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2053,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2053,Z2053⟩,Z3209⟩,⟨⟨Z471,Z5013,Z471,Z471⟩,⟨(R u91 Z1397 91),(R (R Z6775 u16 16) u80 80),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2319 109),Z7576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3560⟩,⟨⟨Z776,Z5199,Z776,Z776⟩,⟨(R u63 (R u23 Z1587 23) 63),Z6988,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2556 113),(R Z7837 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3848⟩⟩,⟨⟨⟨Z161,Z4515,Z161,Z161⟩,⟨Z1093,Z5603,Z1093,Z1093⟩,⟨Z1939,(R (R Z7299 u16 16) u80 80),Z1939,Z1939⟩,(R u124 (R u106 Z2975 106) 124)⟩,⟨⟨(R u23 Z320 23),Z4861,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1238,Z6332,Z1238,Z1238⟩,⟨Z2077,(R (R Z7386 u16 16) u80 80),Z2077,Z2077⟩,Z3337⟩,⟨⟨(R u107 Z551 107),(R Z5073 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1438 u27 27) u60 60),(R (R Z6839 u30 30) u92 92),(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u109 Z2358 109),(R (R Z7643 u30 30) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3632⟩,⟨⟨Z921,Z5242,Z921,Z921⟩,⟨(R u128 Z1655 128),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u124 Z2663 124),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4147 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z5305,Z995,Z995⟩,⟨Z1780,(R (R Z7186 u16 16) u80 80),Z1780,Z1780⟩,(R u56 Z2746 56)⟩,⟨⟨Z186,Z4749,Z186,Z186⟩,⟨Z1128,Z5745,Z1128,Z1128⟩,⟨Z1985,(R (R Z7325 u16 16) u80 80),Z1985,Z1985⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R Z374 u16 16),Z4927,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1296 91),(R Z6569 u30 30),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z7434 u92 92),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,Z3437⟩,⟨⟨(R u45 Z622 45),(R Z5119 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1513,(R (R (R Z6922 u16 16) u80 80) u92 92),Z1513,Z1513⟩,⟨(R u113 Z2509 113),(R Z7693 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4214,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z5380,Z1018,Z1018⟩,⟨Z1858,(R Z7229 u30 30),Z1858,Z1858⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z233 65),Z4774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z5972,Z1147,Z1147⟩,⟨(R (R Z2022 u47 47) u55 55),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4964,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1341,(R Z6754 u92 92),Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R Z7486 u55 55),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3493⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5160 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1568 u78 78),(R Z6950 u30 30),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u49 Z2528 49),(R Z7774 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4336,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1044 23),Z5466,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1887 u108 108),(R Z7259 u30 30),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u49 Z2902 49)⟩,⟨⟨Z289,Z4808,Z289,Z289⟩,⟨(R u23 Z1206 23),(R (R Z6264 u16 16) u80 80),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2057 56),(R (R (R (R Z7367 u16 16) u30 30) u55 55) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u106 Z495 106),Z5031,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z6781,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u109 Z2326 109),(R Z7593 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5209,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,(R Z6999 u92 92),Z1601,Z1601⟩,(R u49 Z2579 49),Z3866⟩⟩,⟨⟨⟨Z165,Z4558,Z165,Z165⟩,⟨Z1098,Z5610,Z1098,Z1098⟩,⟨Z1959,(R (R Z7303 u16 16) u80 80),Z1959,Z1959⟩,(R u106 Z2982 106)⟩,⟨⟨Z333,Z4881,Z333,Z333⟩,⟨(R Z1248 u87 87),Z6356,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2084,(R (R (R Z7392 u16 16) u55 55) u80 80),Z2084,Z2084⟩,Z3353⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5079 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1490 u30 30),(R Z6851 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7650 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3639⟩,⟨⟨Z931,Z5260,Z931,Z931⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7086 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2677 u120 120),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4052 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u27 27),Z5269,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1731,(R (R Z7142 u30 30) u55 55),Z1731,Z1731⟩,(R u113 Z2714 113)⟩,⟨⟨Z174,Z4582,Z174,Z174⟩,⟨Z1107,Z5630,Z1107,Z1107⟩,⟨Z1968,(R (R Z7309 u16 16) u80 80),Z1968,Z1968⟩,(R u124 Z2987 124)⟩,⟨⟨Z348,(R Z4908 u78 78),Z348,Z348⟩,⟨(R Z1253 u120 120),(R Z6456 u92 92),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2096 u120 120),Z7406,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3392⟩,⟨⟨(R Z587 u16 16),(R Z5089 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1496,Z6905,Z1496,Z1496⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7657 u30 30) u55 55),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4160 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,Z5320,Z1000,Z1000⟩,⟨(R u107 Z1819 107),Z7200,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2759⟩,⟨⟨Z191,(R Z4757 u78 78),Z191,Z191⟩,⟨Z1133,Z5761,Z1133,Z1133⟩,⟨Z1990,(R (R Z7332 u16 16) u80 80),Z1990,Z1990⟩,(R u109 Z3137 109)⟩,⟨⟨Z382,Z4935,Z382,Z382⟩,⟨Z1311,(R Z6588 u30 30),Z1311,Z1311⟩,⟨(R u43 Z2216 43),(R Z7448 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3455⟩,⟨⟨(R u109 Z657 109),(R Z5140 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R (R Z6927 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u113 Z2515 113),Z7728,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,Z5434,Z1027,Z1027⟩,⟨Z1864,(R Z7238 u92 92),Z1864,Z1864⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z261,Z4782,Z261,Z261⟩,⟨(R u23 Z1159 23),Z6012,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2044,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),Z2044,Z2044⟩,(R u128 Z3195 128)⟩,⟨⟨(R u65 Z434 65),Z4989,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R (R Z6767 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u45 Z2310 45),Z7520,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3521⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5173 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u23 Z1574 23),Z6969,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2549 113),(R Z7783 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3828⟩⟩,⟨⟨⟨Z139,Z4425,Z139,Z139⟩,⟨Z1067,Z5479,Z1067,Z1067⟩,⟨Z1913,Z7288,Z1913,Z1913⟩,Z2946⟩,⟨⟨(R Z297 u78 78),Z4836,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 Z1214 56),Z6296,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2064,(R (R Z7375 u16 16) u80 80),Z2064,Z2064⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R Z506 u78 78),(R Z5062 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1424,(R Z6796 u92 92),Z1424,Z1424⟩,⟨(R u45 Z2332 45),(R (R Z7602 u30 30) u55 55),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3614⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨(R (R Z1646 u16 16) u30 30),Z7012,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2614 113),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4126 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),Z5277,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u106 Z1768 106),(R (R Z7176 u16 16) u80 80),(R u106 Z1768 106),(R u106 Z1768 106)⟩,(R u113 Z2725 113)⟩,⟨⟨Z179,Z4704,Z179,Z179⟩,⟨(R Z1119 u30 30),Z5710,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1976,(R (R Z7316 u16 16) u80 80),Z1976,Z1976⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z352 u87 87),(R Z4913 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u91 Z1281 91),Z6528,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R Z2101 u120 120),Z7419,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3412⟩,⟨⟨Z593,(R Z5094 u78 78),Z593,Z593⟩,⟨Z1500,Z6913,Z1500,Z1500⟩,⟨(R u128 Z2475 128),(R Z7675 u55 55),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5350,Z1004,Z1004⟩,⟨Z1833,Z7216,Z1833,Z1833⟩,Z2777⟩,⟨⟨(R u1 Z206 1),(R Z4761 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1138,Z5772,Z1138,Z1138⟩,⟨Z1994,(R (R Z7336 u16 16) u80 80),Z1994,Z1994⟩,(R u109 Z3151 109)⟩,⟨⟨Z391,Z4943,Z391,Z391⟩,⟨Z1321,(R Z6644 u55 55),Z1321,Z1321⟩,⟨(R u43 Z2224 43),(R Z7453 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3462⟩,⟨⟨(R u109 Z664 109),(R Z5148 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1550,Z6933,Z1550,Z1550⟩,⟨(R u113 Z2519 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4256,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u92 92),Z5454,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1873,Z7246,Z1873,Z1873⟩,(R u56 Z2856 56)⟩,⟨⟨Z269,Z4794,Z269,Z269⟩,⟨(R (R u23 Z1172 23) u55 55),(R Z6160 u55 55),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z2049,(R (R (R Z7358 u16 16) u80 80) u92 92),Z2049,Z2049⟩,(R u128 Z3199 128)⟩,⟨⟨(R u65 Z449 65),Z5007,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1356 u92 92),(R (R Z6771 u16 16) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),(R Z7568 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨(R Z773 u80 80),Z5195,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z6978,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u113 Z2553 113),(R (R Z7791 u30 30) u55 55),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3842⟩⟩,⟨⟨⟨Z158,Z4444,Z158,Z158⟩,⟨(R Z1089 u87 87),Z5492,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z7296 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2971 u42 42)⟩,⟨⟨(R u23 Z308 23),Z4857,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u56 Z1219 56),(R Z6316 u30 30),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2068 56),(R (R Z7383 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3326⟩,⟨⟨(R u107 Z545 107),(R Z5066 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1434 u27 27),Z6824,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2339 45),(R Z7634 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3618⟩,⟨⟨Z906,Z5237,Z906,Z906⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7054 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u56 Z2647 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4138 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z5290,Z992,Z992⟩,⟨(R u106 Z1772 106),(R (R Z7182 u16 16) u80 80),(R u106 Z1772 106),(R u106 Z1772 106)⟩,(R u56 Z2736 56)⟩,⟨⟨Z183,Z4741,Z183,Z183⟩,⟨Z1125,Z5723,Z1125,Z1125⟩,⟨Z1982,(R (R (R Z7322 u16 16) u80 80) u92 92),Z1982,Z1982⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z359,Z4922,Z359,Z359⟩,⟨Z1287,(R Z6552 u92 92),Z1287,Z1287⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),Z7429,(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,Z3432⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5116 u78 78),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1507,(R (R Z6919 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u113 Z2506 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z5374,Z1008,Z1008⟩,⟨Z1850,Z7225,Z1850,Z1850⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1144,Z5797,Z1144,Z1144⟩,⟨(R Z2018 u47 47),(R (R (R Z7340 u16 16) u55 55) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4957,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1338,Z6727,Z1338,Z1338⟩,⟨(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u123 123),(R (R Z7458 u30 30) u55 55),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u123 123)⟩,Z3467⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5155 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1558,(R Z6937 u30 30),Z1558,Z1558⟩,⟨(R u49 Z2525 49),(R (R Z7756 u55 55) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4330,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u92 92),Z5462,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1882,(R Z7253 u92 92),Z1882,Z1882⟩,(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩,⟨⟨Z283,Z4804,Z283,Z283⟩,⟨(R u23 Z1203 23),(R (R Z6252 u16 16) u80 80),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2054,(R (R (R Z7364 u16 16) u30 30) u80 80),Z2054,Z2054⟩,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R Z483 u42 42),Z5014,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u91 Z1398 91),(R (R (R Z6776 u16 16) u55 55) u80 80),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u109 Z2320 109),(R Z7578 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5200,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 Z1588 63),Z6990,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2557 113),(R Z7843 u55 55),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3849⟩⟩,⟨⟨⟨Z162,Z4546,Z162,Z162⟩,⟨(R Z1094 u87 87),Z5606,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,(R (R Z7300 u16 16) u80 80),Z1943,Z1943⟩,(R u124 Z2976 124)⟩,⟨⟨Z328,Z4863,Z328,Z328⟩,⟨Z1239,Z6336,Z1239,Z1239⟩,⟨Z2079,(R (R Z7388 u16 16) u80 80),Z2079,Z2079⟩,Z3339⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5075 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1466,(R Z6846 u92 92),Z1466,Z1466⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7644 u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3633⟩,⟨⟨Z926,Z5245,Z926,Z926⟩,⟨(R u128 Z1660 128),(R (R Z7060 u16 16) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,Z2664,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4150 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,Z5314,Z996,Z996⟩,⟨Z1784,Z7190,Z1784,Z1784⟩,(R u56 Z2748 56)⟩,⟨⟨Z187,(R Z4751 u78 78),Z187,Z187⟩,⟨Z1129,Z5753,Z1129,Z1129⟩,⟨Z1986,(R (R Z7326 u16 16) u80 80),Z1986,Z1986⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z377 u16 16),Z4928,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1305,(R Z6576 u30 30),Z1305,Z1305⟩,⟨(R u106 (R Z2206 u105 105) 106),Z7440,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,Z3439⟩,⟨⟨(R u45 Z625 45),(R Z5120 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1514,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1514,Z1514⟩,⟨(R u113 Z2510 113),(R Z7695 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z5382,Z1019,Z1019⟩,⟨Z1859,Z7232,Z1859,Z1859⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z237 65),Z4775,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1149 23),Z5984,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2029,(R (R Z7347 u16 16) u80 80),Z2029,Z2029⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z404 u80 80),Z4981,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1342,Z6762,Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R Z7502 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨Z724,(R Z5163 u78 78),Z724,Z724⟩,⟨(R Z1569 u78 78),Z6959,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2529 49),(R Z7776 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1045 23),Z5468,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R Z1888 u108 108),(R Z7261 u30 30),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u113 Z2924 113)⟩,⟨⟨Z292,Z4811,Z292,Z292⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z6272 u16 16) u80 80),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2058,(R (R (R Z7368 u16 16) u30 30) u80 80),Z2058,Z2058⟩,(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨Z499,Z5049,Z499,Z499⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z6783 u92 92),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u109 Z2327 109),(R Z7595 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u91 Z1604 91),(R Z7003 u30 30),(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u113 Z2602 113),Z3868⟩⟩,⟨⟨⟨Z166,Z4562,Z166,Z166⟩,⟨Z1099,Z5612,Z1099,Z1099⟩,⟨Z1962,(R (R (R Z7304 u16 16) u55 55) u80 80),Z1962,Z1962⟩,(R u124 Z2983 124)⟩,⟨⟨Z335,Z4896,Z335,Z335⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z6364 u92 92),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2086,(R (R Z7393 u16 16) u80 80),Z2086,Z2086⟩,Z3357⟩,⟨⟨Z565,(R Z5080 u78 78),Z565,Z565⟩,⟨(R Z1491 u30 30),(R (R Z6853 u30 30) u55 55),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7652 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3641⟩,⟨⟨Z932,Z5261,Z932,Z932⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7128 u30 30) u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2688 49),Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28246 ok28246)
