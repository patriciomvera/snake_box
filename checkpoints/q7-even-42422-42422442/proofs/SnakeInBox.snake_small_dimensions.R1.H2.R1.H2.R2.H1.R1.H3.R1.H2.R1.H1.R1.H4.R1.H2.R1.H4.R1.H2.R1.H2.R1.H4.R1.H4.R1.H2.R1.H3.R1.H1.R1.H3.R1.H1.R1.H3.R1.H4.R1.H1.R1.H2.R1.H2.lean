import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1279072873654468628) (lf 9371702673355143708688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15369576645) (lf 139646433230906) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 10738581518) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 79169333968912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 864774695634288664) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 1004396185324437524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973843176) (lf 16375873652) (lf 15973843176) (lf 15973843176))) (node (node (lf 918828891648401540) (lf 89620801650718) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819193999) (lf 1144019866924613660) (lf 12819193999) (lf 12819193999)) (node (lf 16443285653) (lf 104466221785150) (lf 16443285653) (lf 16443285653)) (node (lf 1148555360443547838) (lf 12348489776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10182728842672787832836) (lf 107215269396544) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 466985) (lf 927833887450021928) (lf 466985) (lf 466985)) (node (lf 1826911) (lf 855758700152225800) (lf 1826911) (lf 1826911)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 7379562399781945344016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 927851480844189768) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 12617629710) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 89620398686232) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 918817893310365720) (lf 101716168335497) (lf 101716168335497)) (node (lf 8117504253868195217548) (lf 107762877620292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549875) (lf 1044925280483147812) (lf 16980549875) (lf 16980549875))) (node (node (lf 113810124972175) (lf 1134999476013858856) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132547092496) (lf 6346436652957855711262) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1827015) (lf 14966833214) (lf 1827015) (lf 1827015)) (node (lf 3211529) (lf 936852088934760504) (lf 3211529) (lf 3211529))) (node (node (lf 253975) (lf 1135019267223158860) (lf 253975) (lf 253975)) (node (lf 139101174472877) (lf 9371864816135868874792) (lf 139101174472877) (lf 139101174472877)) (node (lf 843843) (lf 114358336749576) (lf 843843) (lf 843843)) (lf 3326259))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 756688302966538264) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 1004380791356112904) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 11141382182) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476885643) (lf 94568939094044) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 86867861291036) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 1062972118746890278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056315) (lf 846770199574429734) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 94564442988588) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041813) (lf 864777994169171998) (lf 12685041813) (lf 12685041813)) (node (lf 14564270233) (lf 720652915320127496) (lf 14564270233) (lf 14564270233)) (node (lf 3227925) (lf 1044939579771912254) (lf 3227925) (lf 3227925))) (node (node (lf 10330573028832560988180) (lf 5829855753602429288464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 864785692898099244) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 6272631652368769122316) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9371657641756916432920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5167996939) (lf 122606285062156) (lf 5167996939) (lf 5167996939)) (node (lf 1648378493627318350) (lf 1310768) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 81000834017446539126980612) (lf 138549404860444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 927836086473162780) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 122608297689136) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065690716) (lf 130853024677926) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 720655664502898824) (lf 113262784528442) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098979476094877844) (lf 9298077834343338311710) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2056415) (lf 936836692550746120) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 8560172060188781084734) (lf 3408159) (lf 3408159))) (node (node (lf 7969822186296669536392) (lf 79171279880208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 869299194305118368) (lf 927847081589604410) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 7231952416195958210572) (lf 15906676933) (lf 15906676933)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 10551960965571011592206) (lf 7527046280379342618640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369543813) (lf 9298059838636526469184) (lf 15369543813) (lf 15369543813)) (node (lf 7047274569) (lf 846770197963816974) (lf 7047274569) (lf 7047274569))) (node (node (lf 92918464454791) (lf 918823943845543952) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786647049) (lf 83569326637080) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1062972117538930708) (lf 112713566560397) (lf 112713566560397)) (node (lf 15839592656) (lf 7674593222366639472676) (lf 15839592656) (lf 15839592656))) (node (node (lf 43432789794827) (lf 1135014319085289502) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583335) (lf 1135017065582231580) (lf 16040583335) (lf 16040583335)) (node (lf 134154915709076) (lf 114361826435152) (lf 134154915709076) (lf 134154915709076)) (node (lf 3162371) (lf 127555966140464) (lf 3162371) (lf 3162371))) (node (node (lf 1243008891927830532) (lf 1135014321366990912) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 3825541145) (lf 7379562412976084877352) (lf 3825541145) (lf 3825541145)) (node (lf 778271) (lf 8560117987306438590472) (lf 778271) (lf 778271)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 9298023783451228373008) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259986953) (lf 1144024264971386952) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 855771900063236116) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 9298086838244058185752) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898083468) (lf 130856850292846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 7674674287159932289060) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671480967) (lf 94562496757804) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381381648) (lf 7527028273677414498334) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1630359) (lf 1062972120760156228) (lf 1630359) (lf 1630359)) (node (lf 3178765) (lf 8560145035292481929272) (lf 3178765) (lf 3178765))) (node (node (lf 10268893319) (lf 1135020368882270286) (lf 10268893319) (lf 10268893319)) (node (lf 4362592315) (lf 1144006672785342504) (lf 4362592315) (lf 4362592315)) (node (lf 1990885) (lf 6789041407241773760524) (lf 1990885) (lf 1990885)) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 900803493189877784) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 122604673695752) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 103365502828586) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559947) (lf 4496769052) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131685) (lf 92362869375004) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 1004407181917274154) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523833459) (lf 1044926379994775590) (lf 8523833459) (lf 8523833459))) (node (node (lf 10035389073414974177288) (lf 1135001672419401772) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12685090965) (lf 86867861520414) (lf 12685090965) (lf 12685090965)) (node (lf 761883) (lf 7674476113383164837896) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 1044942878306795588) (lf 3375385) (lf 3375385))) (node (node (lf 101715631349911) (lf 7526956208386795044880) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581121) (lf 900814489917128748) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 13086703651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 7379454317788934766616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 1004410478438940684) (lf 15772278987) (lf 15772278987)) (node (lf 17114718439) (lf 936849888300892216) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 139651063988252) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 105557411708956) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448465) (lf 129757338239024) (lf 14027448465) (lf 14027448465)) (node (lf 1139548161054703836) (lf 846777896424374314) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 936836693155233928) (lf 138551552344122) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825623079) (lf 1134993975838244894) (lf 3825623079) (lf 3825623079)) (node (lf 2056347) (lf 738665108900970504) (lf 2056347) (lf 2056347)) (node (lf 3522847) (lf 127556100358206) (lf 3522847) (lf 3522847))) (node (node (lf 2080612379) (lf 6346391609265000529936) (lf 2080612379) (lf 2080612379)) (node (lf 106115490054304) (lf 918844280247222330) (lf 106115490054304) (lf 106115490054304)) (node (lf 15369543845) (lf 855787292689154060) (lf 15369543845) (lf 15369543845)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 9371720687753653223440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6912860231) (lf 9371864829330008408128) (lf 6912860231) (lf 6912860231)) (node (lf 7047028777) (lf 936826793187737614) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261111943) (lf 1134996725959720976) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 7527136356769936703512) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960662733) (lf 10738098224) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662515) (lf 846770199440212004) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961593097067841052682) (lf 92363473502248) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130854635782310) (lf 1135019264605519900) (lf 130854635782310) (lf 130854635782310)) (node (lf 680007) (lf 130854501072979) (lf 680007) (lf 680007)) (node (lf 3260675) (lf 12751192112) (lf 3260675) (lf 3260675))) (node (node (lf 10268876933) (lf 927851487487967304) (lf 10268876933) (lf 10268876933)) (node (lf 106115288604825) (lf 9371810772940340330536) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 936852085713534984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260721))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 105563922088088) (lf 918813495263854608) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729259970569) (lf 1135019264605683788) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 765702107344224292) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 89620398997528) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 9372080980121890029592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197556239) (lf 122608164306980) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114783975) (lf 882808892064038948) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 864785690951942188) (lf 1187857) (lf 1187857)) (node (lf 7718002739) (lf 9371702681051725103134) (lf 7718002739) (lf 7718002739)) (node (lf 6510288969) (lf 1062963868517163088) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 7674728341350577111096) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 139646433230883) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 918828887084318764) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 738678309214519308) (lf 1892547) (lf 1892547)) (lf 3244351))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 1134990677302804504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769540) (lf 122608164077576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484269) (lf 1098971778305130538) (lf 16980484269) (lf 16980484269))) (node (node (lf 42332338626565) (lf 105557613084700) (lf 42332338626565) (lf 42332338626565)) (node (lf 59926403964965) (lf 927833887449874460) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 1062972119015325738) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599027) (lf 7674674288259443916838) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697059469) (lf 105564055535674) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443187349) (lf 7527136360068471586846) (lf 16443187349) (lf 16443187349)) (node (lf 1007691) (lf 846754804398145544) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 1071971073140834384) (lf 3522841) (lf 3522841))) (node (node (lf 101715094446217) (lf 711647907975233552) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028280) (lf 9298077842039919706156) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 7010528436916257636364) (lf 7852564549) (lf 7852564549)) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 734170311808974864) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384489) (lf 774702702684110872) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 14966423564) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958095) (lf 1540256) (lf 1958095) (lf 1958095))) (node (node (lf 112709673787525) (lf 86865915363358) (lf 112709673787525) (lf 112709673787525)) (node (lf 846771849111306380) (lf 6442926108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399313) (lf 1826864) (lf 14027399313) (lf 14027399313)) (node (lf 9335178535360133824700) (lf 1044938479052324906) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422740499) (lf 900827140743299136) (lf 3422740499) (lf 3422740499)) (node (lf 1396146674166186006) (lf 7084324435803647606824) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 8389402717) (lf 90169080578056) (lf 8389402717) (lf 8389402717)) (lf 3260709)) (node (node (lf 2080595987) (lf 9297870661063897497616) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 927853678659469370) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1062952875548573708) (lf 7047274535) (lf 7047274535)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 105014166282383) (lf 927820693310488592) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 1135012667535917120) (lf 13893181639) (lf 13893181639)) (node (lf 15638241481) (lf 101164599672846) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187370117) (lf 878288798956634136) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 9371810764144247308312) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 122607895838776) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 103365099257892) (lf 2007157) (lf 2007157))) (node (node (lf 113809185431691) (lf 918841537642201128) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605737) (lf 1144027563506122780) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827033) (lf 1827004) (lf 1827033) (lf 1827033)) (node (lf 3326211) (lf 15838576688) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 9298059825442386935848) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315920) (lf 7231979435594699227144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 1134986279256850448) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 1144027563506270286) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 1062939682751217700) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 1144021517937393688) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 864777994168942620) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 122608164323366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 206715971502136) (lf 12617809956) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 26939175854089) (lf 918828887084392492) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685090995) (lf 7527046288075924013086) (lf 12685090995) (lf 12685090995)) (node (lf 5973286937) (lf 15570108499) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 114361557975096) (lf 3457297) (lf 3457297))) (node (node (lf 31337759285257) (lf 1144052852273938467) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705567) (lf 1144008871808286764) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990851) (lf 855771899526365196) (lf 1990851) (lf 1990851)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 11342749829) (lf 711652307900809240) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769480) (lf 1099000913752653832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 104464342564912) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 112163272884252) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926672416781) (lf 94561892663324) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 122607894986800) (lf 53331750395921) (lf 53331750395921)) (node (lf 2072701) (lf 1044938478783889446) (lf 2072701) (lf 2072701))) (node (node (lf 88520417976457) (lf 112155286781987) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443023509) (lf 9371810767442782191646) (lf 16443023509) (lf 16443023509)) (node (lf 1827037) (lf 87970057420808) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 15839232108) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007049) (lf 864770297587531792) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691421881) (lf 1144008871808598060) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443580645) (lf 936825693676109836) (lf 16443580645) (lf 16443580645)) (lf 3375437))) (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 7600833261072361553944) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625501773) (lf 1004403881503293454) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960209) (lf 13959954512) (lf 16040960209) (lf 16040960209))) (node (node (lf 918813498284261508) (lf 918823944785068062) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877763625100) (lf 918839882200645660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443449541) (lf 122608164470840) (lf 16443449541) (lf 16443449541)) (node (lf 1720444884831944766) (lf 103366441500720) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 801725406134829203) (lf 927848738507571264) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4362543145) (lf 9371720700947792756776) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 91268592222216) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 10671579275) (lf 7084306408210998558736) (lf 10671579275) (lf 10671579275)) (node (lf 11953940559313576148996) (lf 113256140750906) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375)) (lf 3473755))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 1279072873654468620) (lf 774698304637599760) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13490495621) (lf 1144052852273938490) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 738668407435853838) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869320014209030) (lf 107212047859728) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 900803493190123544) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 122605479002132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723298000) (lf 747687701318516772) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1171471) (lf 86867861594142) (lf 1171471) (lf 1171471)) (node (lf 16040583339) (lf 918844280247222300) (lf 16040583339) (lf 16040583339)) (node (lf 134155184308420) (lf 104466221883454) (lf 134155184308420) (lf 134155184308420)) (node (lf 1148555359906676926) (lf 104466221613104) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10182728842672787832836) (lf 1135012667535654947) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 466969) (lf 92365419659304) (lf 466969) (lf 466969)) (node (lf 794719) (lf 1044909887320358920) (lf 794719) (lf 794719)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 7527136352371890192400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 9298086864632337252424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 104463134605326) (lf 7315742795) (lf 7315742795))) (node (node (lf 6198790635083801870468) (lf 83567380480024) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 9298077831044803428376) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707800064226900869260) (lf 114359947386960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549875) (lf 11006246948) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 1135014319756378152) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381414440) (lf 756691602709479454) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023647) (lf 936856480203276356) (lf 2023647) (lf 2023647)) (node (lf 3227913) (lf 1044938479991849016) (lf 3227913) (lf 3227913))) (node (node (lf 188423) (lf 1135019269370642508) (lf 188423) (lf 188423)) (node (lf 16980091053) (lf 927833888658145320) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 774702701744455704) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 1004384089891045384) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 93469226172458) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 107213926793244) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 1134993975837704220) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 93464058789930) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523849851) (lf 828753594659766310) (lf 8523849851) (lf 8523849851))) (node (node (lf 44533509398541) (lf 107213927219244) (lf 44533509398541) (lf 44533509398541)) (node (lf 12013838485) (lf 900806791725006878) (lf 12013838485) (lf 12013838485)) (node (lf 761939) (lf 630578717843881992) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 1071961177536184382) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560988168) (lf 6346364587667236257808) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200686117023) (lf 9298023798844391161900) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 738667307924226060) (lf 7315726437) (lf 7315726437)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 6346436649659320827928) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1004393985764278284) (lf 13893214411) (lf 13893214411)) (node (lf 17114718443) (lf 11946688562) (lf 17114718443) (lf 17114718443))) (node (node (lf 81000834017453136398098442) (lf 138546787147804) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 94564442800156) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858316945) (lf 122608700391472) (lf 114912858316945) (lf 114912858316945)) (node (lf 14020088513050675347548) (lf 828755793683021866) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7674566190327676371080) (lf 10939531322) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098981675118133396) (lf 9371864810638310735902) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1826971) (lf 1044923083607834632) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 107764890763326) (lf 3440927) (lf 3440927))) (node (node (lf 7969822190145161576584) (lf 1134986279256293392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115624304824) (lf 105559559241786) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 7674674273965792755724) (lf 15906676901) (lf 15906676901)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399830) (lf 7600833256674315042832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 828740400520232974) (lf 7047274537) (lf 7047274537))) (node (node (lf 110510650499207) (lf 918841536031588368) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128485) (lf 1134990677303050264) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 122606553661476) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 8560036937906308562980) (lf 7852679219) (lf 7852679219))) (node (node (lf 43432789794823) (lf 1144021518340046878) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040386703) (lf 1144024264971190300) (lf 16040386703) (lf 16040386703)) (node (lf 134155184144532) (lf 122609506680912) (lf 134155184144532) (lf 134155184144532)) (node (lf 3187075) (lf 129754989428784) (lf 3187075) (lf 3187075))) (node (node (lf 10268876947) (lf 1144019869408149568) (lf 10268876947) (lf 10268876947)) (node (lf 12953526441) (lf 7527136365566029725736) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 101164197019656) (lf 1827023) (lf 1827023)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 106113677861009) (lf 9371810759746200797200) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729796874309) (lf 9372081006510169096264) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 7010591491709087449108) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793767399558) (lf 918841536568459288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 9371873814539030609944) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 1310803) (lf 1695823) (lf 1695823)) (node (lf 2072821) (lf 8560118002699601379364) (lf 2072821) (lf 2072821))) (node (node (lf 13892706439) (lf 107213926907948) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132547092496) (lf 7600815249972386922526) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023575) (lf 1071979320014913604) (lf 2023575) (lf 2023575)) (node (lf 3195149) (lf 8707718987882426777656) (lf 3195149) (lf 3195149))) (node (node (lf 10671546515) (lf 1144027568137027662) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 9372080988917983051816) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 7010402336126691033100) (lf 1876163) (lf 1876163)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 10773096719422698307588) (lf 918817891967795224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311039013001) (lf 1004400582565707784) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676941) (lf 882798996190953514) (lf 15906676941) (lf 15906676941))) (node (node (lf 42332338626571) (lf 13086703644) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941055131661) (lf 864783491727163420) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 1004410480452206634) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523833451) (lf 11140464678) (lf 8523833451) (lf 8523833451))) (node (node (lf 10035389090457605750796) (lf 1135014320024813612) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443220153) (lf 1134993975837933598) (lf 16443220153) (lf 16443220153)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (node (lf 3408153) (lf 13154877508) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 684626314640162832) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356228145) (lf 9298059827641410191404) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 765688905688498188) (lf 7852630117) (lf 7852630117)) (lf 3293509))) (node (node (node (lf 1122313) (lf 107215269134371) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 756688306724732952) (lf 11342766215) (lf 11342766215)) (node (lf 13893197963) (lf 1044957718492545036) (lf 13893197963) (lf 13893197963)) (node (lf 1958119) (lf 12349341752) (lf 1958119) (lf 1958119))) (node (node (lf 112709673787531) (lf 756694358199435294) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 109955995090972) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432137) (lf 130849266360368) (lf 14027432137) (lf 14027432137)) (node (lf 1139548161054703804) (lf 855787294702420010) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 936836693155217544) (lf 139646432993338) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4228325415) (lf 1144001175227203614) (lf 4228325415) (lf 4228325415)) (node (lf 1126021967398912154) (lf 6789140484234552836104) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 3178789)) (node (node (lf 1946378259) (lf 711647909854298128) (lf 1946378259) (lf 1946378259)) (node (lf 1597507) (lf 109957605818426) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 882808890453426188) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 864770297587777552) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302181895) (lf 927847082797678656) (lf 5302181895) (lf 5302181895)) (node (lf 13282128667113555558440) (lf 9529851918) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122371432581) (lf 1135014318145765392) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 7600923333064909127704) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510062301325) (lf 14966587440) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880243) (lf 7010528450110397169700) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593097067841052678) (lf 107213658472488) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130853293572238) (lf 1144026463994478620) (lf 130853293572238) (lf 130853293572238)) (node (lf 679959) (lf 130856850522222) (lf 679959) (lf 679959)) (node (lf 3285391) (lf 936856480001851440) (lf 3285391) (lf 3285391))) (node (node (lf 10268876933) (lf 109962102308936) (lf 10268876933) (lf 10268876933)) (node (lf 105565532782744) (lf 7527172394363048755240) (lf 105565532782744) (lf 105565532782744)) (node (lf 12986944728738600517712) (lf 1044938476770623496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3178869) (lf 2483200005) (lf 2483200005)) (node (lf 105563922088080) (lf 9298077826646756917264) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874249) (lf 1144026463994642508) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 90170691289124) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 83569326710808) (lf 2885787659) (lf 2885787659)) (node (lf 1044928033423917192) (lf 756691601501437980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 1004407181514620964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654554599654) (lf 936852087592583204) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 9346855575561) (lf 878307491996762156) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 774706001218994206) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794713) (lf 1071979320820219984) (lf 794713) (lf 794713)) (node (lf 3162383) (lf 8707746009480191049784) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 139648916504672) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 927836086473277484) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 765699906978791436) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 1143997876691763224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7969930299079227113608) (lf 1004407179635572744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906480301) (lf 11409817642) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740957921293) (lf 107215269134364) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 92365419511836) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 1099000916034355242) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599019) (lf 8560118003799113007142) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417992841) (lf 105557613084730) (lf 88520417992841) (lf 88520417992841)) (node (lf 12684927125) (lf 7600923336363444011038) (lf 12684927125) (lf 12684927125)) (node (lf 614427) (lf 7010402333927667777544) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 13960183888) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349897) (lf 756683904920027152) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 9371864818334892130348) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 828739301008605196) (lf 7852564517) (lf 7852564517)) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 878285499884830736) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663461) (lf 7084324427007554584600) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 122606285078542) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718443) (lf 12751994942) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 107212987383838) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763674276) (lf 138546787074076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 941365585509941392) (lf 1004407182454145074) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1139544861982818492) (lf 1062952877561839658) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 82814444134824463330082835) (lf 918839882200645667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1396149973103722518) (lf 7379472340983537303592) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6510321693) (lf 747672308155727880) (lf 6510321693) (lf 6510321693)) (lf 3309861)) (node (node (lf 3959676955) (lf 9371657637358869921808) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 112156629106746) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 12617613324) (lf 7449927719) (lf 7449927719)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 8191075032088930599054) (lf 79171280125968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 1144019866924875840) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 855787292823371790) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001391241) (lf 774708756306296856) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 900803494800850968) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886822541) (lf 12617777235) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566579) (lf 855774093315014692) (lf 8389566579) (lf 8389566579))) (node (node (lf 87420906365063) (lf 92365419511843) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 138546787385372) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777863) (lf 1044957721847988286) (lf 1777863) (lf 1777863)) (node (lf 3350935) (lf 16375513136) (lf 3350935) (lf 3350935))) (node (node (lf 1677910035) (lf 927853686511222860) (lf 1677910035) (lf 1677910035)) (node (lf 11585104749883086422042) (lf 9371846801737359360040) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843877) (lf 7674701293364533772296) (lf 843877) (lf 843877)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 1143993478645809168) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 9372081009808703979598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792478797) (lf 1098968479770247204) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 10994520700901422022666) (lf 900806791724777500) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405666967695) (lf 1004407181648838694) (lf 131405666967695) (lf 131405666967695)) (node (lf 206715971371064) (lf 104464611000356) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 44531361898505) (lf 918841537910636588) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416606373) (lf 774706003769131038) (lf 12416606373) (lf 12416606373)) (node (lf 729113) (lf 1071986468652433516) (lf 729113) (lf 729113)) (node (lf 3522833) (lf 127555697705016) (lf 3522833) (lf 3522833))) (node (node (lf 48932092846089) (lf 1144052852273938499) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523341855) (lf 7379562415175108132908) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 936836692819181580) (lf 1990819) (lf 1990819)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 15369314469) (lf 7084261376612771282968) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443753096) (lf 14966390792) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438324303) (lf 114359947362352) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 113262784528412) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 864785690750451740) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 12617146416) (lf 53331750363153) (lf 53331750363153)) (node (lf 14020088513050675347548) (lf 12617826342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 114908697043081) (lf 112161125400634) (lf 114908697043081) (lf 114908697043081)) (node (lf 846777896962130068) (lf 900806793335734302) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1810635) (lf 828750301493657608) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 15973449838) (lf 3490077) (lf 3490077))) (node (node (lf 6789122479188201341064) (lf 900799095143366672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691421857) (lf 9372080991117006307372) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638241477) (lf 9395634188) (lf 15638241477) (lf 15638241477)) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 878296495001272336) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 774702705234247704) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 122608164126734) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927441) (lf 15570567272) (lf 16040927441) (lf 16040927441))) (node (node (lf 7527046280383705464964) (lf 918841536971112478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819194023) (lf 927847081589604380) (lf 12819194023) (lf 12819194023)) (node (lf 14564237461) (lf 1062972119954849848) (lf 14564237461) (lf 14564237461)) (node (lf 1720444884026638398) (lf 855785088431358000) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1220629) (lf 105559559241763) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 864783491727310888) (lf 4362543129) (lf 4362543129)) (node (lf 1810637) (lf 846770197561163784) (lf 1810637) (lf 1810637)) (lf 3227943)) (node (node (lf 86871821664394) (lf 7527028265980833103888) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953940561512599404548) (lf 1135020364117164090) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 87970460073998) (lf 15638257863) (lf 15638257863)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 1279072873654419468) (lf 7084324422609508073488) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15369609413) (lf 7527172407557188288576) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 846766899428884494) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209028) (lf 864780748316999696) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 918817891968040984) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 1004407180440879124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973843152) (lf 6789149506826970382372) (lf 15973843152) (lf 15973843152))) (node (node (lf 17043571204107) (lf 107212987695134) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419471) (lf 927851479636181020) (lf 16040419471) (lf 16040419471)) (node (lf 120960776175764) (lf 122608298721342) (lf 120960776175764) (lf 120960776175764)) (node (lf 1148553160883421374) (lf 107764756545584) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1243006692703223812) (lf 1135012670153392192) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362543145) (lf 1134999473396072488) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 9127198728) (lf 778319) (lf 778319)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 7600923328666862616592) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 9371873840927309676616) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 7674728318260832927758) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379382255801213173892) (lf 107212584730648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 9371864807339775852568) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 122609506451536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007283) (lf 846777896021721124) (lf 2007283) (lf 2007283))) (node (node (lf 10671480971) (lf 94561892663331) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 7084306415907579953182) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1826967) (lf 1004417079266902084) (lf 1826967) (lf 1826967)) (node (lf 3293449) (lf 12617973816) (lf 3293449) (lf 3293449))) (node (node (lf 10268893331) (lf 1144026468625399884) (lf 10268893331) (lf 10268893331)) (node (lf 138551351550124) (lf 9371873823335123632168) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892581) (lf 720654015100207116) (lf 1892581) (lf 1892581)) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 83566776254488) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 122606285029384) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726093) (lf 801734202898137130) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 3892600860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 1144001175226662940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 122606955397162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615723) (lf 103365233475622) (lf 8389615723) (lf 8389615723))) (node (node (lf 44533509398537) (lf 1135001672419213347) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443138213) (lf 918821190502924318) (lf 16443138213) (lf 16443138213)) (node (lf 761931) (lf 846753704886501384) (lf 761931) (lf 761931)) (node (lf 3293461) (lf 12752224318) (lf 3293461) (lf 3293461))) (node (node (lf 10330573028832560971784) (lf 684626312090026000) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 846766899294666764) (lf 7852597349) (lf 7852597349)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 2751782919) (lf 756688304174596120) (lf 2751782919) (lf 2751782919)) (node (lf 15772262603) (lf 122604942131212) (lf 15772262603) (lf 15772262603)) (node (lf 16040943823) (lf 103366442352696) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136196747268) (lf 138551552344092) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884139) (lf 1135001672419213340) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448521) (lf 114354779979824) (lf 14027448521) (lf 14027448521)) (node (lf 1711436585663037532) (lf 103365501911082) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 936828446616682632) (lf 13087014970) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098981675520786580) (lf 927828391100006430) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2056395) (lf 10738532360) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 8560226103384309628990) (lf 3473695) (lf 3473695))) (node (node (lf 7969822190145161560200) (lf 1143993478645252112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115624304800) (lf 1135012667535654970) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547845) (lf 8707691942095406694412) (lf 16443547845) (lf 16443547845)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399822) (lf 774698307187736592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 918839883542921280) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 103363622862862) (lf 7047258185) (lf 7047258185))) (node (node (lf 92919001325703) (lf 89619862126608) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 1143997876692008984) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 122606687879206) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961376916589078724614) (lf 774711505823563816) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 927853678659469340) (lf 16040583311) (lf 16040583311)) (node (lf 729159) (lf 127558315638888) (lf 729159) (lf 729159)) (node (lf 3227907) (lf 130854501072944) (lf 3227907) (lf 3227907))) (node (node (lf 10268876947) (lf 1144021520621748288) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 864783493874843688) (lf 12953526425) (lf 12953526425)) (node (lf 2089183) (lf 855787292420718600) (lf 2089183) (lf 2089183)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745617040) (lf 900799096754339856) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120437257) (lf 927853679867445324) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 936852086518841364) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399556) (lf 927848735823216664) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 1134990677303361560) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139599) (lf 1826976) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007269) (lf 101166076067876) (lf 2007269) (lf 2007269))) (node (node (lf 13892837519) (lf 864785690750451747) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 756691605259616286) (lf 1466419) (lf 1466419)) (node (lf 1108007568620961942) (lf 13154017348) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3244301) (lf 8781505964177399201848) (lf 3244301) (lf 3244301))) (node (node (lf 10671546503) (lf 138549404860512) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 864785690750566444) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 7674485122781442850828) (lf 1925351) (lf 1925351)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923201055662114) (lf 927825091356753944) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128107132035209) (lf 1004403881100640264) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 1044928582776586282) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143932939) (lf 105557411520540) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416811) (lf 900812289282998300) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 1004417077522071594) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523833403) (lf 846777896155938854) (lf 8523833403) (lf 8523833403))) (node (node (lf 79724190736521) (lf 1144021519279570988) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416491669) (lf 1144001175226892318) (lf 12416491669) (lf 12416491669)) (node (lf 1007699) (lf 720654014831771656) (lf 1007699) (lf 1007699)) (node (lf 3424537) (lf 1044949475376562256) (lf 3424537) (lf 3424537))) (node (node (lf 88520954912905) (lf 9297843639466133225488) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 9371846803936382615596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 6789167508031340363788) (lf 7315693637) (lf 7315693637)) (lf 3342661))) (node (node (node (lf 13745036271623) (lf 113262784528419) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503532199) (lf 9297915701458217795608) (lf 15503532199) (lf 15503532199)) (node (lf 8634004080183119200394) (lf 1071979316256817164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718415) (lf 114361827065936) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835723) (lf 878294296917508126) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 112155286781980) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 130856849883184) (lf 114912724066449) (lf 114912724066449)) (node (lf 1139548161054572732) (lf 882808892466692138) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1543675923) (lf 139651063988282) (lf 1543675923) (lf 1543675923)) (node (lf 1396149973103820838) (lf 9372080983420424912926) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1810525) (lf 846766899026231304) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 1946378251) (lf 7084261372214724771856) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 1135017065582231610) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 936852085981970444) (lf 7449944167) (lf 7449944167)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 900799095143612432) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912794631) (lf 9298086860234290741312) (lf 6912794631) (lf 6912794631)) (node (lf 15638257865) (lf 7010591488410552565774) (lf 15638257865) (lf 15638257865))) (node (node (lf 92918464454789) (lf 1144021517400522768) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 864774697781821464) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323533) (lf 122607493185586) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315699) (lf 93469494558756) (lf 16846315699) (lf 16846315699))) (node (node (lf 87420906365067) (lf 864783498371137576) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635782286) (lf 113256140750876) (lf 130854635782286) (lf 130854635782286)) (node (lf 581655) (lf 1540179) (lf 581655) (lf 581655)) (node (lf 3293443) (lf 13959299120) (lf 3293443) (lf 3293443))) (node (node (lf 1253525) (lf 109964249792584) (lf 1253525) (lf 1253525)) (node (lf 34638576115755) (lf 7600959370658021179432) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457348696) (lf 1062952875280138248) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326257))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745617040) (lf 927820694518611984) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527527676485877828) (lf 9372081008709192351820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 103365100175396) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 107212585041944) (lf 2885804043) (lf 2885804043)) (node (lf 1044936279962468488) (lf 774706000279355420) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100948774286038799349235726) (lf 14966620196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852597305) (lf 1044938478649671716) (lf 7852597305) (lf 7852597305))) (node (node (lf 26939175854093) (lf 918828887084204067) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 7084324430306089467934) (lf 16308920467) (lf 16308920467)) (node (lf 6510288921) (lf 13959323728) (lf 6510288921) (lf 6510288921)) (node (lf 3293455) (lf 107764488110136) (lf 3293455) (lf 3293455))) (node (node (lf 31337759301653) (lf 139646433230915) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341791) (lf 94564442914860) (lf 4228341791) (lf 4228341791)) (node (lf 1925315) (lf 87970325856268) (lf 1925315) (lf 1925315)) (lf 3375425))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 11611218085) (lf 6198817661073102192664) (lf 11611218085) (lf 11611218085)) (node (lf 8560226109437932765320) (lf 1004417075240370184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 101165807632432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42333143965709) (lf 109964249595932) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 1134999473395925020) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 122607492284464) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114816755) (lf 101166210285606) (lf 17114816755) (lf 17114816755))) (node (node (lf 114908697059465) (lf 107215269134394) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443220133) (lf 864777996316704798) (lf 16443220133) (lf 16443220133)) (node (lf 1007643) (lf 78074452492296) (lf 1007643) (lf 1007643)) (node (lf 3391773) (lf 1062977068025610344) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394313) (lf 774698303697944592) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047669808) (lf 927836087681400876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 103363488645132) (lf 6778560549) (lf 6778560549)) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 107212047613968) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 7379472332187444281368) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 122605076348942) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718415) (lf 13154648132) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 878307491057238046) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 139646432919580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 942163) (lf 1062972119552196658) (lf 942163) (lf 942163)) (node (lf 2089087) (lf 12617859114) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 918839882200670272) (lf 10403094675) (lf 10403094675)) (node (lf 1396149972701069334) (lf 7527046293573482151976) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8389369933) (lf 6789149491433807593480) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 3959644179) (lf 6346436645261274316816) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1135019264605519930) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 104463000387596) (lf 6912794663) (lf 6912794663)) (lf 3359067)))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104918) (lf 1134986279256539152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 9372081002112122585152) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 936852086116188174) (lf 15638012073) (lf 15638012073))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 9298059816646293913624) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 14966816928) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566565) (lf 882795691481890852) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731956871) (lf 92365419733032) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 139646433230876) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023641) (lf 1062972120357503038) (lf 2023641) (lf 2023641)) (node (lf 3547567) (lf 12617924658) (lf 3547567) (lf 3547567))) (node (node (lf 2080579607) (lf 112161125564492) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 7600977385056530694184) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 8560145008904202862600) (lf 876645) (lf 876645)) (lf 3277107))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 9372080975723843518480) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 1144052852273938528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792233005) (lf 11007164452) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 92369915805724) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380184383522) (lf 918821190502694940) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092566125297862) (lf 1004410480183771174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693417238545760312) (lf 127554355527716) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 44533509398543) (lf 94564442800163) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443187379) (lf 9297933719155262193694) (lf 16443187379) (lf 16443187379)) (node (lf 1777865) (lf 1099008066416705644) (lf 1777865) (lf 1777865)) (node (lf 3391763) (lf 129754720993336) (lf 3391763) (lf 3391763))) (node (node (lf 10330428896601853558792) (lf 1144052856904466556) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11732696719620923932702) (lf 7527136367765052981292) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1597603) (lf 1062937482385784844) (lf 1597603) (lf 1597603)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 11611185285) (lf 711652310450946072) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1004380791624548364) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 129753110380592) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 80999653353768227677749252) (lf 10939531292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 900814488306286620) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 14966816816) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436586065756268) (lf 127554489745446) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114909770817677) (lf 112155286855738) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098981675520901284) (lf 9298059819944828796958) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2056413) (lf 103364831543304) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 16376103028) (lf 3522845) (lf 3522845))) (node (node (lf 7969714099905612644488) (lf 918813493921284112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 900825483422728250) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241445) (lf 846777894411108364) (lf 15638241445) (lf 15638241445)) (lf 3440973))) (node (node (node (lf 79790579942186610048679940) (lf 79168729800720) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 9297933715856727310360) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 1004417075643023374) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906709713) (lf 1099008062188847212) (lf 15906709713) (lf 15906709713))) (node (node (lf 918828891648401546) (lf 927848736225869854) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11476983951) (lf 105559559241756) (lf 11476983951) (lf 11476983951)) (node (lf 16443482309) (lf 12348710968) (lf 16443482309) (lf 16443482309)) (node (lf 14093884496544365527102) (lf 936849882931986480) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15944596496403) (lf 105564055797824) (lf 15944596496403) (lf 15944596496403)) (node (lf 532537) (lf 900812289283145768) (lf 532537) (lf 532537)) (node (lf 2072797) (lf 828737101985349640) (lf 2072797) (lf 2072797)) (lf 3309863)) (node (node (lf 1279038238836817932) (lf 756683908678221840) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758963909) (lf 1144027563506122810) (lf 13758963909) (lf 13758963909)) (node (lf 15638257831) (lf 855771899660582926) (lf 15638257831) (lf 15638257831)) (lf 3539291))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 7379472327789397770256) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 900825485033406528) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 878307490117713936) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061861) (lf 927825091356999704) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 1044957719029415956) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973810384) (lf 846768000416923684) (lf 15973810384) (lf 15973810384))) (node (node (lf 43432789811215) (lf 1134996726899245086) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 109957605818396) (lf 12819161231) (lf 12819161231)) (node (lf 134155184308372) (lf 122608701374532) (lf 134155184308372) (lf 134155184308372)) (node (lf 9408965512754617893054) (lf 114361826410544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1243008891726479364) (lf 1135012667535679552) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362543129) (lf 1144006672785031208) (lf 4362543129) (lf 4362543129)) (node (lf 1040479) (lf 846777894142672904) (lf 1040479) (lf 1040479)) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 864770299735310352) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259987013) (lf 1135017065582428232) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 765699907515662356) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454313395251101828) (lf 864780748853870616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 927825092565123096) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 129757338665068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549861) (lf 7010591500505180471332) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 94568939208748) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381414416) (lf 7379454321087469649950) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2023623) (lf 1044957722250641476) (lf 2023623) (lf 2023623)) (node (lf 3326217) (lf 7231979461982978293816) (lf 3326217) (lf 3326217))) (node (node (lf 10671562903) (lf 113262784675918) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 1134999473396383784) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 639588116121894924) (lf 1925349) (lf 1925349)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 864774695634042904) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 1004396184519131144) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726061) (lf 828755800662409258) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 10939219996) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 774711497837576220) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 122608164356138) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 936839987327270950) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035244958226898321416) (lf 1135001675037114412) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12685090981) (lf 927828389891883038) (lf 12685090981) (lf 12685090981)) (node (lf 1007709) (lf 7010393326728413020168) (lf 1007709) (lf 1007709)) (node (lf 3326229) (lf 936856487249707076) (lf 3326229) (lf 3326229))) (node (node (lf 88520954929289) (lf 7084234350616960499728) (lf 88520954929289) (lf 88520954929289)) (node (lf 139650863194270) (lf 7527172396562072010796) (lf 139650863194270) (lf 139650863194270)) (node (lf 7047258181) (lf 7010501415318493364236) (lf 7047258181) (lf 7047258181)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 6912548903) (lf 7084306412609045069848) (lf 6912548903) (lf 6912548903)) (node (lf 13758980235) (lf 122608164110348) (lf 13758980235) (lf 13758980235)) (node (lf 1958123) (lf 855785095008075832) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017453136398098436) (lf 139648916504604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 1144008871808172060) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858284177) (lf 122609505796144) (lf 114912858284177) (lf 114912858284177)) (node (lf 139105067245805) (lf 855777391849898026) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 936836693155233932) (lf 138549404860474) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228325427) (lf 9298086841542593069086) (lf 4228325427) (lf 4228325427)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 114361960628286) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 6198817656675055681552) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 1144019866924613690) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777367054) (lf 9297933711458680799248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 9298077853035035983936) (lf 5302198343) (lf 5302198343)) (node (lf 7047258153) (lf 855761998687109134) (lf 7047258153) (lf 7047258153))) (node (node (lf 110511187370119) (lf 107212048171024) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 7379562404179991855128) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 122606956314666) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 765702099828031524) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961593089371192508422) (lf 92362869375011) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 104465014505614) (lf 112156629106716) (lf 104465014505614) (lf 104465014505614)) (node (lf 729111) (lf 129757338894444) (lf 729111) (lf 729111)) (node (lf 3252619) (lf 1540144) (lf 3252619) (lf 3252619))) (node (node (lf 1220755) (lf 918844288233209928) (lf 1220755) (lf 1220755)) (node (lf 12416524441) (lf 9298023796645367906344) (lf 12416524441) (lf 12416524441)) (node (lf 1826975) (lf 882808890184990728) (lf 1826975) (lf 1826975)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 88521290481808) (lf 9298059812248247402512) (lf 88521290481808) (lf 88521290481808)) (node (lf 57730333745221) (lf 9298086866831360507980) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846282987) (lf 12617678868) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 83569326448664) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 1143997876692320280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028331806735) (lf 90165523906596) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783987) (lf 855787294299766820) (lf 17114783987) (lf 17114783987))) (node (node (lf 7600770206283894702214) (lf 864785697394393132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959840787) (lf 9297915704756752678942) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 1044957723055947856) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 104465953177656) (lf 3293453) (lf 3293453))) (node (node (lf 711652314142883974) (lf 138551552344160) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592287) (lf 900814488306401324) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 83569326391320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906121) (lf 103363220496392) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484301) (lf 1062942981286101034) (lf 16980484301) (lf 16980484301))) (node (node (lf 15944059559941) (lf 105564055535644) (lf 15944059559941) (lf 15944059559941)) (node (lf 24741897609229) (lf 918826688060915740) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1044957720505810986) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114833147) (lf 7010591501604692099110) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520417992845) (lf 105557411708963) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443187365) (lf 7379562407478526738462) (lf 16443187365) (lf 16443187365)) (node (lf 679963) (lf 639585917098639368) (lf 679963) (lf 679963)) (node (lf 3490073) (lf 1062963873886077008) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349909) (lf 9371630615761105649680) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047669808) (lf 918828888426643500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 846770197829599244) (lf 7315693605) (lf 7315693605)) (lf 3342663))) (node (node (node (lf 40133852209159) (lf 13087014947) (lf 40133852209159) (lf 40133852209159)) (node (lf 1035920284480454790) (lf 9371702677753190219800) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 1099000914021089292) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 129754989854828) (lf 2089199) (lf 2089199))) (node (node (lf 95117487743109) (lf 878296495940796446) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 113254932627484) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432081) (lf 679984) (lf 14027432081) (lf 14027432081)) (node (lf 1139548160517701820) (lf 936852087995236394) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3422724115) (lf 900825489529700416) (lf 3422724115) (lf 3422724115)) (node (lf 1396149973103820822) (lf 774711498777133096) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 6510321741) (lf 8560027915313891016712) (lf 6510321741) (lf 6510321741)) (lf 3227941)) (node (node (lf 3959660571) (lf 711647912404434960) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 1144024264971190330) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1044938477039058956) (lf 7047274567) (lf 7047274567)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 918813493921529872) (lf 105014166282395) (lf 105014166282395)) (node (lf 98531217785703672605851654) (lf 9371873836529263165504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 7674674275065304383502) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325701) (lf 107212584484888) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 9298023787849274884120) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629957) (lf 101165807853624) (lf 130306960629957) (lf 130306960629957)) (node (lf 1126035163149394098) (lf 828752495148138532) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 9731956875) (lf 878307491728326696) (lf 9731956875) (lf 9731956875)) (node (lf 130854635749518) (lf 1135020364117164060) (lf 130854635749518) (lf 130854635749518)) (node (lf 12617996333166321254422) (lf 1540191) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 3318163) (lf 15570108464) (lf 3318163) (lf 3318163))) (node (node (lf 1220741) (lf 1135017068199903304) (lf 1220741) (lf 1220741)) (node (lf 11585104751532957909018) (lf 900812290893873192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457348688) (lf 12617580552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 105563922038928) (lf 9298086833846011674640) (lf 105563922038928) (lf 105563922038928)) (node (lf 99135164195684672269221896) (lf 1135020364117311566) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 936838893184614436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 1135014318682636312) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962452104) (lf 86865311154204) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465358) (lf 122606686961702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 206715971502168) (lf 1062952877159186468) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 44531361898509) (lf 918828892922937388) (lf 44531361898509) (lf 44531361898509)) (node (lf 133052920774802) (lf 7379472335485979164702) (lf 133052920774802) (lf 133052920774802)) (node (lf 729161) (lf 1099005867393450088) (lf 729161) (lf 729161)) (node (lf 3326223) (lf 8707800052675719594040) (lf 3326223) (lf 3326223))) (node (node (lf 31337759301641) (lf 139651063988320) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341883) (lf 1135001672419328044) (lf 8523341883) (lf 8523341883)) (node (lf 1925283) (lf 103364831576076) (lf 1925283) (lf 1925283)) (lf 3408193))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 95119098552453) (lf 6346391613663047041048) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262138234951729288) (lf 1062972116733624328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298226494919463764140) (lf 12617777200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217707533) (lf 112161125400604) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 1144006672784883740) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 101160640249904) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114816747) (lf 936852087726800934) (lf 17114816747) (lf 17114816747))) (node (node (lf 114909770817679) (lf 109964249595962) (lf 114909770817679) (lf 114909770817679)) (node (lf 16443220117) (lf 9298023791147809767454) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608356753915930) (lf 765699906710355976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 15570796648) (lf 3440925) (lf 3440925))) (node (node (lf 119309428072601) (lf 79168729743376) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926222979120) (lf 1135001672419639340) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906709733) (lf 855760899175481356) (lf 15906709733) (lf 15906709733)) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 7527046284777389129752) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1004400582968360974) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960233) (lf 1044949473497514064) (lf 16040960233) (lf 16040960233))) (node (node (lf 774698310208405636) (lf 900827138461597726) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 900825483422728220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 679955) (lf 103366441721912) (lf 679955) (lf 679955)) (node (lf 1720444884832075870) (lf 103366038798384) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 774711501327269928) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 10671579283) (lf 756683906128085008) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 1144026463994478650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 8560226075896518934540) (lf 16040927463) (lf 16040927463)) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 1143993478645497872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 9298077857433082495048) (lf 15503843527) (lf 15503843527)) (node (lf 1049465172316979368) (lf 1062952875682791438) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261177481) (lf 83566776311832) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 9371846792941266337816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 122608298491966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1675407238955417700) (lf 936838887815643172) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10671497359) (lf 107213658783784) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 1144052852273938460) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777815) (lf 1099000917376532542) (lf 1777815) (lf 1777815)) (node (lf 3178761) (lf 855787295641944120) (lf 3178761) (lf 3178761))) (node (node (lf 204823) (lf 112163273048140) (lf 204823) (lf 204823)) (node (lf 16980123837) (lf 918826689403387944) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 104462731952136) (lf 876647) (lf 876647)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 711652306021744664) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 122605076635662) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590572) (lf 765703206855852070) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 107213658325020) (lf 11476787339) (lf 11476787339)) (node (lf 10994736873683535806474) (lf 927828389891653660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 1004417077253636134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 206715166064696) (lf 129753378816036) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 26939175837705) (lf 94568939520044) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685041829) (lf 9371720695450234617886) (lf 12685041829) (lf 12685041829)) (node (lf 1777817) (lf 5239505895649074839560) (lf 1777817) (lf 1777817)) (node (lf 3178773) (lf 936853188714823742) (lf 3178773) (lf 3178773))) (node (node (lf 10330573011789929414664) (lf 684626310076760080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 7600923344060025405484) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 10738565132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 15369347237) (lf 9297870665461944008728) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 1004384090159480844) (lf 5302231115) (lf 5302231115)) (node (lf 1648386740300103782) (lf 134151156957232) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 81000833945388945089052676) (lf 13087014940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 918828887084204060) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 104459175182384) (lf 114912858317001) (lf 114912858317001)) (node (lf 1711436586065756252) (lf 129753513033766) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 114909770817673) (lf 112163272884282) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098981675520901268) (lf 918821191845249054) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1810587) (lf 855771899257929736) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 7674728344649111994430) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576596) (lf 927820693310242832) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115557171361) (lf 918839882200645690) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 7010591487311040937996) (lf 16443613413) (lf 16443613413)) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 89619861815312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 9371720692151699734552) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 1062972117136277518) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723298000) (lf 15839002732) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 918828891447050372) (lf 86867861331998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419495) (lf 1135012667535654940) (lf 16040419495) (lf 16040419495)) (node (lf 14832672917) (lf 14966784056) (lf 14832672917) (lf 14832672917)) (node (lf 1148555360443678942) (lf 1044936275599491120) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944596496389) (lf 105559559266368) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825541145) (lf 918826688061063208) (lf 3825541145) (lf 3825541145)) (node (lf 16980353229) (lf 103363220209672) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 10478164980977407000588) (lf 9297915697060171284496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 138546787385402) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 936836692953399310) (lf 16577847527) (lf 16577847527)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p35197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14245ba83f501aa3dce7b990cf8aa6080a866c6ab0afa1bb2865c69906bd43162c190c4a19319bc38150c596f2201c40487bd06fa0f4219bc337164243145bb50c781fa03546df50998b120eec84c50c5958e416e0f485890a6615cc2ca880110ba1d7c82d8f74a1870e340ed50af8d5642ba85bc39f071a0fa2837c37d204d2de629985730b292dbe2c390b6921b160c36683b720a50cde5638b7116ee41bc5bc83c30b1e24342c185330ae62dbc0f785951006201442888410eaa1d3419b8569043a087c0cc81a7023e298c4fa82030706070c09f8e60866f39cc2c787010e0614ac3578673043a405c16281f71ca60cdc1ca8e6296e32b1c5bb8b7106fa160c29985730b2a201c40487bd16de43061d483d0a0df2ddc2c385330ae61654400885d10b641bc1db8b6ea0df161c37c86cd16dd0db61be83b10b0e14cc2b9906e82e30db41b98171066542fe0ca8506a17b3dbc01050bb89d2130a85cc6c3208142de1db86f8a0a3190c36986e8a033406482850b583ee008284cc6c321323dd2859c53109b6164a858c3b7077e39ca857c57d0a0d42b642e885b208542ae2b9903ea153047c11b50a7a07e0674405820b0ed31f043b450a586de1e9e42087a6a14715cc29a903f2143070484fc805213b21043a6509b90ba414284ccf852081425e428884f0dc14256366908ea1271ed43de885d10121d7c403820b0a921652848d0250415423e1d8903da07a410a810d02110b542363da83cea11719b425e50898b1a0f0c10e85690e01421e0cf83b5210d415682a875ea10f14d42c181f320ca082a842c6d70daa16fa841c6d50d2d42062c184d50b2541fe42e875f1ef941f609084bea0f715ec283507987fa140a83bc1a1206941d60638202a0e7080c0638160a0e32024403506fa09a1652836c19f038141ae0f78200a0d30804833d02d0e9540760f4819d203a082a832cf8b038102b62c683c50cde1c12055c0ab001202b2831c37b07a141863af885d0f6a0f4a82fc0d51be5417633786fea0b70ed45b750598d8e1b7a331c6630cd216fa82bc58720a5415642e8800a0a3161c82850538b2a200442e905190b61be2827c1f9022a086a826c3d12097201c40487bca0932004823c85d10b541162bf864f0ddd410e2c383b10df141062c383bb0df140fe29a8594a07b216c42e87b507a140ee1d98571206140e620c8458a06f214442750358b120eac0f9820aa067213c428885ea063161c361901f109e214442f86f8a05f1b7c2ca8f9d9f3a213a3b3c8090ecd40b64288754a0571aec814c80710122112813c3af1efa40961e890238ebe408642e87b4a03f1b0c36f501d8402406e3af901990ba1d4a80bc1f90439093e01b824ea02b15ec1fe85048eef0e1c29d81c28c0b01fc3bb88490e3d180e30286030a5920de1218605106d1e061228780a0270b0c2df5011908a20243a747838f06212c3c683269f5b176c7d6861ea01f1db4425900d8f1a0c9215ec239072a0b4415e482b9056197a3c0c62d01760b9c162410186421e043b640fd81fa002c080500b8c4e401a804c05504724024134859b0b3e09348019006a01308e43bb87791092212c3b58783049a1674803c0b5057d40163a1882d0ee1400e7e5876a8f971ffc3e550019fbe1daa7ffc4990ad53ff620e802087f30fb41fc42bb816a0aea7fdc76d0f020c8a7fcc6210c7d3fde058813501b90aee11c82c905753fd629e852c9fe7191c2df483780ce09ba38dc71b106d206641c88188e57212c39547098e12001a7f8c13506413fbe3bb88490f160c827f6c83910453fae7e983289fd31d0441c872c9fcf14f42834487892e121c2b54fe58e7e1e5e42487968ea3070c38ec71d0ea120d62b284a48de71a7c0c3871710691bae375855d0de53f8e3c088208e2705bc3e487130e860e0c0c2470b8c4a08f43854fe18e561e06425878c8e1702cc23f8641103e1c2c3c082be904f1c6c4134fdf90921dda3bdc81f0c811c3e387877a9fbb1e247edc5a30e36204a15ec62505793f663c0870b0f160c8a7ebc3cb06453f561918fd38eee21243c54fd18f160c927e7c84b0f051e76389879c9f9b3f2c394474587de012c2f4840a8e2f1c5c3a24fcb90921e027e4c7790f33212c3cc44a98af6127a251c4a90ab6128a397c7ff0e5d3f1e3968fc590721f1a7e1c241009617a4130476f904618d641c876e818718d406182c49f830c14343480f8e1e203c2d14fbf8c823ef63c08849103d3eee11e805504d13ee642e875e9f6f145c3b188410fe13ed602985f104d13ece061856a9f6320fc42087b89f5f210c3eac8310fa935be13f82731add3eb6223843f0a59338e671852c9f57091c19b4fa99efe088c22dc1f90041115622d851b08a93e9e2a081e09f4b15040f14fa383f203127d0c57303fe164c7cfc7551f3b21444014f9b88be120a7ccc3c5170d3e5e1c78f95832a07827c9c58b0832118c26f84be9f2310642614f8f88c6127a7c6cd731afa0a0c6c14f8b8ebe21743a44f898b1207cc366820d1f0f1be47c2c767101221920f2c1ef072d076e0f2851f03b53e0e06082c49f0317b431386609eff06ac0fb82229efb16240f48f769ef7028422b4f798a760e0c35d4f77875e3dd60d0820a9ee715bc26c84829ee315bc2c184d90b2314d42c84f6f817202f42b54f6d8472093a7b5c04101f1) (ReplayFast.packedGroup 6 0x1d7e8a985958b06165233fc33702e22f0c33f85330b0615e42ca88011006201c42e885110121d7c3aa8845175a07bc87d820104061a640bd850720f615745de912101aa181c3088a051776459c2c6822509e2027459a845903d23dd429383a721b1459e278809d03ba14a422c513f8a66459a87dc6c720ed216e0ce90fa8e9f14ec1c4807b0c221d3c0e1467f8cfe29cc29d833707122f140b88bc30d86161c2bc8bc121562004401880710ba2144404885b0fb6211437b86bf0cb244fa33fc53f0cfe2f028b3c6bb107a214442786dea2c720f435b467f978a14cc0b88bc30b0e15e419b85951002200c403885d10a2202442d87db109e21141c0817117861b0c2c386f70cb215e419b86bf0d76181c30886991776065483d8509177a0fd437086390cfe131c27884e5140a2efc06a8f9aa22f14ec35f51058b1206741055101900e20243de838507ad43260bd8506a04340841e750af8c221afa846c6d30da216fa82ec55f0ad21bc23e9c8410fa5204e84f81bc8e9b445c0e1460f8c9245da0b8c74d066e05c428c851d0c1e1b3c82e47c1a27a0f32307c53d0c1d1e8e405906b0ebb1f043ae460fa20a459c8bc41718e9a0cdc1c2881302e2183c5da81ef22d24232307d0c902e30e148b883850b0642bc4928929177214cc5bc8801100e217440487a310b61ef442286bf0c1e05c2857c5730b062de440188510eaa41ac0bd90ae90270cdc3a69101070a458c40990c917922ed459d8a7b0a7201ec0ce81c31f1640d2409d10522ce2ee453888131665458e8b49162a2cf459c5e45179a20a2ed2846cbb516760eac2c48943127e1b3c2c6866f0dfe1abc35891791eee28343af885d063e42328bcc4f10d0e1a1430c91778c8616fa864c583219145d60d38225013a07728b9c1e9225d3e463388f90a2e32ed484a8bd8a2df089404e84f122db047c0b451278d9e449a8b5c6cf22c145a63679146a2c70cdc3a6916322d22f345d78385212945a619b874d176a459e5ec86110a6e0e1436683ad22cb1afc84d883aa2c7160c88290c98b1a1b3c1c28b79100e20243de90c907a1451e2c6866f228d45862c6905ca20b44145e68baf0a6615cc8afc5830d9a165485688008f3720e43cd51058a62160c1c28b790c2244128adc58322b642aa8aec64f0dd5456e400915990ba216c5b7c6cd16dd45162b986cd20af07bc1dc90570a1e3e1a884c225034e163c08f81690436021c04981f708b5441e11281a70b1e157c08f821a8e9b0cdc8a78bc114e60e2429d9159178a1d348848b34a20b4414403474d8d9e15cc2c1819f220e1d3442088050b26452c5de84d9099628148a28bbea29715fc8a5515994e615cc29d890d1759455e2c6866d0dfe149c09190baa2ab14cc36683b920ad41f62c7841909ce41f28a9c80710122114890515189d619fa8a7c53f220145360638484a297193c8a4c6ab0dd1451e1e28702a28b163c33681210dfe149c85d4f918b1e3e428a1c0f100414506299857312193e460968f90a27f181c30886870d022eec26384eb0c7213c42728bbd140a2efc06a845f0909442e885874ca27b40b43db474fa20a1d3a875c57721d5448e120835ca1cb0d74891835e90270ecc1c28589033a14ec40990e4a2771e9c1b94715800e1ffc38a51398ae607a4853c589214d44063559100a26f06740e05135813a13c40b4507f8b122de483f8800a267031c0b250c9874e4322898c075038544be2c483bb1ee944b61c086baa257200c894c8510eaa080a893c3a7223144963089120a247011c130512187021afa88fc17b018e07fa884c5330b1206741c49108a1171064845511d8a8202740b58169016e03fc022804108a614a40ee511b8d7e20fc885c84122151cee3e0873a8fc321743f041c5807203da0dec1c50a1e06f288cc58d2191445e84e87b8a22b0354266814a80f3184429b8079081e134421d511387620f42888c57f0c9e1ba2887c19f2145443613b8d7ca2171ee41eb5109a20e1d3442088052155441e0e081c302f601ec5dd8fe78afa1aac7f351059012211435f510382f6079c10051018afa42fa7c6cec905323e32365c18b21a105c630583850762410c1ea86c90d9605c287fc31f07ad204e42e87b510761d241ea86bf052e070a0b8c27f0b4605c440987b30f4143f60cf8371050a070a87dc6c721e942462c49090a1f304cc10150e1a1c2213a811c3ab033a0f448119034a1ef1b3487ac3b91f0f161c7c350e38a76438a879d0ef06be43c635286ad0b7d43be0cb818f004143b62be86f0a1d703540ff50e98ace129a873c6a10b7d414e2c185710d86414a872c75f10b6082c2aa86f8a1c7070480886baa1c3214441e475b8eb6202442b4f879f0e082a86fc53f03bd43763558506a1b740841e950d98cde1c1a86bc17b0401435629f907aa1a702747d250d18126021c01050778b0614cc2b8902e8f4b0dbc1cb87a50f5b21443d6505b90ba1e8a339c67316e94096823883a96ef103c3f6c85d0fda145a5bac6af0d6216fa5b9c3af204a41da5b8c32d06dd2c862aa9040958f1a6435d47bf8f821efa3f2c8310fc9298e32789f589de129219bcac7066e2dc44fa8b2120b62dda4fac229044e27d45bb8a630b0614cc2b98595033e0e0c4018807100a428c4288809108205ec3aa87db108a1d3435d81c30d3201dc5b9853d202a)) (q (ReplayFast.packedGroup 6 0x39a46b082ad054e027c73b8e371cb62eec306803322db04047b641b38e362f040d9916d166a01ac539853515b6459c40088050fc242740e0816b02d2145406381030242212c5df91998aa612d28b6ca730a6a06748cc81c0836701ac38d81b322da2cd20d9c71b14e606cc0358bc115b6459c0f488011f7205a48d5c103041145fe0d581788e3729cc1c1871a925b14ec0bd857d0d5624b4285853d07ea2eec21b840f09d22efa38dc71b15b629cc5e0857322fd1c6e53983830e3546a61d382229263142c3a28364925b05ec86e471b8e362b6c5398bc12352067c21a481d819a1c2221ac6d922ce201484e87d310061f6c40087e10ae614ec498892d038205ec0bf817d0afa1aac27884e909de142c5dd8bbf177a0fd4037840f1f36117c0668435090212cc38a8825103946a6539819f14e62b6c5e18bc122ce201484e87ef10061f6c40085730b061c6c29d81c102fe05f485dc7e10a7624c44968f790d7e1a7434d84f1177601bc21484310c121fb427484ef0a962efc5de8483090212cc066862121671c543fa471b94e62f041c18a7315b615cc8bf8a73070629cc0cf867f217629cc56d8bc122ce201484e87ef100215cc2c1806b0db214ec0988271038205ec859871b1775469e21487ec8e3714ec7bc86bf0b8a10a43f684f519ca1a7c195871b0f2946962ed840aa3470e0c88bc7ef222d42ee5398383217546862bc9058a17742ec56d8bc30af229cc8bf8bc0a17729cc1c190baa30702ec07f50bb94e6067c33f8adb178615e40358a731782459c402909d046214ec0e0817b21662eec85d80c722ce20143f78803205a20042c185790a761afc21487ed0a9e080a859c8030fb620043f0853d0c3a460c80a845908aa2efc5de840d07ea117c25a90b30905467e34c8f78a33b1c2439f519b8c620b128c0c6392301466653991978a7642744028598a32b3ee44008598a32714ec2cc51918d9e1bfa8c7d1770dfd461622f84b2a2cf15cc8c5513f8c0e10d2899c4810aa21b82889c049081543f623184bea177047c0b250b3820644ca851c7730e5e039a33fc67f15b5424e0bd907aa1170dfc8bf501d807600fc282500780c214b27fcc6991f6b05ec2844fa98c721b827d0c6990c721b6a7cbc37f21f93e262c291848d9714fc3654d6f8ae244fa5bcc583214521762c1909290b7162480e48518b1e3ea2425c5831f4121262a09166908307cc42d483f86fa444a41cc53312191c2e169870a90630ee47c4482f89ca422a416c58b217520a62c190b2849f175412748218b062de240ec5c31ff1204611d9006901b09f46b74809850a3ed23ffc53f1f2d08362c4820c8b33160c2cc4333847e0cca134c23b04d10afe11e82be87ef0fb41fb43fb87da0fea126c2390499094e11c8252896b161425a45978b06165a37cc5870df108462c4821084131624104420f8b12083a37bc5870ded1bf62c386fc8973161425c44b38b0a12ca25bc585096d094611c8250849708e412547f190121fc239ec8090e791f5e40487d68e1b20e4386474190721d02391c8390e451f1642587c48edb212c3b647fd909620823efc8310fbd1ce641887388a2f210428b47ef908220fa3e7c8510f9d05ce42881728fb721443ed47b390ba1fba3d5c85d0f55105e3d984168ff71ecc41747f98f6620723f5c7b30fd51f363d987cc8fd31ffc3f447358ffe1cd2392c7ff0e491d0e41687428b4721242d1470990921c223fbc84910511cce42487328b4720342d147f59022168a2abc7fd0aad1fce3fc85568fe31fec2ab47ef8fea155a3e7c7f70aad145e3f885168e7b1fcc28b47198fde145a20bc7cf082d05ce39e8172800f1c6400347118e22001a386c70d000d43d636681f321e946360d0820b8b12082a8c5c5350b27160c2c950798a7a15ec83c46fb8b0e1bea7bbc5891eed45d62a091749f2313947c851898d9e446280bc58f202d402e11e900a9f0709147c1426184820982137c24304dd11b61f9846c88170fbc20544bf8b1612fa211c3f108450b1612282c48983162c26044bd8b1612f2261c58b098513162c584c48e0f163438346ff8b1a1bfa381c58d0e0508862c782208437163c10d421d8b1e087210fc58f043d1c062c687008e0b163438250838d5e420a061c24501853dfe2c78f7ea30f06940ee42238b1e088a8c2c2090aa612d28c1c41909ce11628c0c45f090145fe0cf85918a6a160c0e1909f0b211d463a8880aa2fb00e4051517b82be02aa8bcc19f06e545de35386a10cc545c63218b74a21f17e430f50d98f5a1d82365c1df0d96078a827c58f209d42be06384a49fdb160c1bf910e8f8f19047f687c6a15715e4835503f83d24262817c1e904013dd636185790dbd1d562c1902e8cff05c45e18579066e19fc53987550a7a2f045dd88078b0640fc4038809108a1d7a427c58321551d560b88bc30cfe29cc5e085832156200c4288337100e2024422875f1776213c3aa880110ba1fd42bc8f75046e13c41d28bad03de1b1c10082030dc205ec80a8bbd08e611ec6848556822b045408d80209eeb05c45e1867f14e6160c855880310a20cdc4038809108a1d7c5dd884f0eaa200442e87f50af20e945d681ef0d8e08041018c9b0dc2155c0bd8473202a2ef23afc53b071242ba33fc171178615e419b867f0a5e15045e08bbb0c221d7a33fc67f1781) (ReplayFast.packedGroup 6 0x3b92944c2c905aa373a943c2cf1ba94a0674c92811d214a1616482d71de54a0e1688f0aa5030b2c6e2527f8ca20bca832c19d20ca441293ec0770b2149ee4308b6ea4f3151c2ca52778bf617e42965275897e0c3425e52458bb24912939c23d0592093a938d09b0b2542868508f70a4df427c2ca526d8d7649ae8148592a4d315242a38f86a1c7067c87152679ef240968128b6ea14b42944304fcf9f9e1e326fdc187019a1c526d2c1ef0af2080a6a6cda51a9a04fc6fd484b8a66212a932c533241940be2b9902e90bb0ebc0d0885d07a1498e84e8f8aa4c31aa4375525f904e19027dec6250b9619047de82bea4bb07bc101525b877644e2819c6c30772468481986f8a1ef06740f490f6a4b33ee48dd8bb6a137426c4005257871201d40de52558afe193c24f5253833e2de2928c4ef02c907b60f68714a49f468481b8760a49b002c0525225a44a1d4a925c04301ed492653f8b6f14e1491e05f8020a48b175c3755243825a1312920cf9f109d48fe3388686a47b1364908523b89c21a12898c389226148e634c921ca46f2c84400523589c21302919c4d909b62f1a918c3f30ad548be1c582b4a45b19bc382522b882e1652914c66d0979489e8f291baa44b3ee48dd52238a56088a910d0850dfd105e1da81f310023ee48c64007882e001a90fc26b055d48763f78f78a43740a47bc52199f8e0fda8cfc107233e12da90bc10704114856402909d1002416c0cf81c1038605ec0359214a3a707cc8e9521586be0ad4196826306e1484e1448f00a42301d4845520b8f9a1dd2903c5e10815475e0f4820a9787068487a4bc183f2049410d473d8e7a21125ddc51710c12cd63a98fb90fc22b6e8eb82088cff068410441b38366453c33f4a058ed2211a33fca05036614fc5e08bc30ae219fc9058bbb0a622b6c903859510023ee459a819503bd483e817920d9f3e1652905c67f140a06cc0509207241306540ed51db908a433e83885949bff041c6ff4a058366453c5024bbd8c9e19242054bad816e03da502cbc103662f0c2b891db177614c42ca88011f722b6c59a819514092cd60d98199034e2cd40f4820b076a2eb2502cbc30cfe476c5dd8bc10a6215c42ca920715b6200c81b87db205a06cc29f81e10136281426d8bbd23422eb25dec1b30a7e1a6483d8509177a0fd406a90cf0905481e1c781b2a3b719fc0d9861d0142476c3ff5205883212f2901d07b0d321ada900c551090947fe8388596a2e319248b851fd88be1eca8fdc64f09de1a228fcc52b03bd47de2b384a4a3eb103c8c251f381360ada8f8c22323df04940948020a3db138423190b49f1f13847c7477b8b461dea311c6230f6547ae30886b6a3d319c441651e784d601a28f2d0550b25478e04d81daa3c318e425351df8b1e149c38382170ad5477628d852903c1476e2a08529034e11642788232a3b3069c0f151d78a2a12d28ddc3b503e646328cfc55304112efe02f82b094e714f42be864f09d640541fe91ba836729cc5e085350366281456d8bbf22ce201484e919f177646ce03b8f8aa33f2f0456d81b3140a2efc8d9919f218e2ef28eac5270989467e5398adb1782459c40287ef233e41e28e9c3b922094746022840aa39f161c0cf873d10ca1bda5dfc4c70366281426d84d909a62eec5de8bbf0832118c8e6c6710979472e05b80faa39314ac10e51b18fa610da21ec5390d32142c1fa843d236210da8e3c6390d01471606384a6a387040c11151c1890a1f7c3ac51bf80b602928dec7e50ec946ee24f84a308ce44be02080f696433ee48238b21225d46e62f686210b86184c32087fd102d46de36186f6a0233e2c80890ba8e3b1c744334f898ec61f8c7c451b59f1640447bc51b3836608da8d8c5150d6a070a8d7cb750dfd43c636686f8a1931a6486450bb87061afa83ec46709413e2e0cf838303852f1620784b492670f14111492d816e03fa20fc123098106ce0d984c70cfe2f0420f8bbd09aa132c5dd8bbf013e24b4497c12302d124b60d98bc1083e2ef426a8bbb098e19fc04f861d08aa132c5df823120fa04842358165008a03fa20fcbc10366131c5398f8b1776133c5df846321762b6c5e2806b083e2f0c327857f094a053485a441f8ae6118c29a892f126624b42ca817b10023ee48d784bf0982146c20f866521e241ea8d7c10302422cd48c9c19d03d208225e2c5730a6a05a40818121166a06745e250bb83662f047c58bbb099e2efc23184c70462048485ac67109813e2e33f81b3098e027c30e83fd08a9356e2b98bc58b2a07a44008fb9041124b62b88535125a040c0908b35033a07a40df8f8b041124b626086590cda2f1436185951002411c37b471b9006164a0d9ca73033e06cc5398bc1232614d4402909d086b0e0c0e041b383661c6c33f8a73125e24cc21a806b0112025404f8155216a2f0429a9193100a1f4c5dd909d1002160c0e1892d178613a45df840f08761ad43f6854d20ed10d6539819f15b629cc0bf817d1ab62f042b98a730366464c402909d0fde200c3ed88010a6a160c1bb81c3086a42ec5e151ad835600826adca730e3646b41c18d5aa35b1c6c53981b91cd5465e36186f8a16b06640ce8b35209e42d410d4e778ace13120d9ca73070606ca734c5e5081538de23184bc83672f0471b81b314e6465c0de4e3783661c6c33f813104e2))) (q (q (ReplayFast.packedGroup 6 0x174c2e78c8905ce0afc6658c810a02334a62fc24b049a174c63785d518d200cc2808c5ea1bb43746768309061a32dc8048c74a1bb189c80582bf18ea00141838f95973e32da69ec055173d34a62c6858f16460eec5c34c89991234f42808d28998f2e7c65c4c3f80aa09a25d2c47919692e862c6858f078d2e7e2f982689657189c9aa49e78c4e4dca433c0550be209a223cc47905ba0b7c633447988f2219c63341ff83d215cc0ff48678ab214642c0c35506a6141a23cc2e919ba4dc412a8cc710ce11e42c0926913cd16062c5858d174a28040ae80f3029e16045d049e78b16163c59589e702ba03cc0a78b290b03132c63e447990ce331c176937104aa16042c6858f0ab214645d48b2d13fa0574079814f173e2b4c63f8c3f18fa11c423c81e9077646343b0902d0f9e07fc361817b21ba2e9a433ccc704aa3e549bd81f326fa0ee4106876910ce2dba9bfc34303c14df62c68ba903e60ed4299858d1752162c8ca8ba4a6f709542c68b8704aa2e0c17482ed04aa0eec2c58b8109a64dec5c2909b8ae21b0c84d8596a6f715842ac86ab0de13e5612a858f1646163c12a8b2d0b162cac2699382998f331c9b882550b1e3e540ac937b027a4df49bf93839566163c59681ef0ae64e068958596a6ff162c2c68107174a2e8c8a28ad0a6fb162c2c78b23020e2e029bdc2e905da163c9bd82329f2b4dc46638f95079202d417482ed058e4dec09c8c570c4a3f6415f537b879202d416393550c4a343a7cac58f0ab214641188f95069e0d342834f958a4a14647ca4cc785d2331a9bcc07f0e461e3a9bbc2690c264dd63fc877e9a77016c0974cc19a760c246605373816a4d569aa8320a6e331841748c9c9917189c163858b0a4a163c28c9363016604c409a813f057e08cc6398c450f0a016c31a812f00164dbc645834706a609540ef80a2a6df00bc125536d8b1e04c41198ca8a6d700c41fb8fc701bd4da60148f6ca6cf173c9af876f0c814d962f69360a6c702cc9ac53618b924b0c9afc02f1ed94d763a2840b007e0ada9adc4450e894d663139357864a4d567e782bea6a301549a85353864a3f8407053518be23f4e1928fd304d14d3e2cd859f0c814d3603f934b8f9a1c9a9a4c0b3057d4a9e1df92a6a32b041c269919504194d1e20784cf09694a9e11492a6a68b08ac1f053438072053497c53418af6118c270864b080a127a99fc531099e164a975c53125d54cf6298859890c71bdc43188650fca41c4259850d0b254cee29f80930326077299cc573209a165299bcdd51d320b6c7855311807e176c224840a9ae70b7c02180fe9acf35cc145827f052e359a6b9d311052209e46b95335a66a3c3a988d3111ad14cd675c82d51be54cce7788eb505923c22998ceb51bde0b54784532f8cda13cc344403b807602a2996c365265705dc7d5532984f209fc74c5327803a004407f50878706421a992c5e304c14c8e1c583e2a6430e5477a531f8e76202a98ec22704394c6e7598ded05aa3c1a98cc0bb23354c5e09a8143262b47941044ebf9ede44ba38dd02d0e353a5612082451d2937267518dc905b23afa989c3951ca53e0e7c1856aa4d749ac35f5311850a3a0a987cf6f008203da986c00f00222dd2102cbb501a6286a0fec1fd0a920812985c571261314cc2ca53078afa192435386e8a60b0e9c96d53038ade164a980c3c3022942062b79080a5ff152c28b52fd808a4be297dc1391c014be605b80f89ee7200c3ed902d0ae63dca97bc0bb01f14bd629a84db00ee166484f8f8aa5e713cc25dc68909761a02978c04700961412971c69920514b2627092c8a4d3068429983bb24d2463e91b8594a2ef45dc8c78684a1c71fbc84e92e2a02b14f483c90150d3205ec871423f847608fc1b852ef8c121202976c6170cd61a1a975c5710b254ba63b287e50ec61624083840f0a2e4b9e2a584b4838314ec0e052e38a764b8c7bc52e58442159c29484c4a5c743240e052e1827212d296fc57b0a154b76278861d08b14b6e33787050e061474358855d0a0a141c2f29084a5b311ac01052d789861304294856704454b5629e9014a5a714f422c52d18c0e1afa020c041008a141208ad2bb02294b3e84686eea31f1b3c8b8918e822b045422dd2bb0442087c0d6845aa59b045c08e8020a59702540448020a59319b42318687097a185c30d8527244119ce38086730e0549f626d927ca58f13943368686a58b1b6c06b92009bf714d42ca47178cb6168a240c4d50ae214d42c185910382009c214806f08621fb42a584f70906120431d87f50e2e37ea961c6130ff21dd2952c22925494b0630e8686a57f1b34938528b8aca127a814cf792052213a2f7c09f2515001e2f78006a57b0f7473852bb83ee06ac10e52b9a4160fda95bc4f102d545fe0fb917ea56b1aec87086e4a567184c03f92b18e4a206a957c1f70ad54ab601c80f8896f117c25b52ab8ca21bba954c5650e0546b60d691aca54f047c10f52a5877e4a8e08f8220a113147428f90888e7b1cf435f52a18abe15741e191c9253f0f0c38052638a76498a94ec3bf04412dde2c28b76a53719bc340529983d2441294bc0d50aee080a8d9c53b23654a5629d806b1f154a4e096821ea5230b1418286d70e0d4a3e31a872ca51b18f4370528b8c3a13c422a52898ae220e2943c65105f14a069409289250e) (ReplayFast.packedGroup 6 0xaee1dd83b7168109362c6858f171e2c945c88b8d16f62b2c124c5790d8e415a11ac39d0046031c1638249005e4dbc3b9872505ca0aec11a82f50c720af42f28c74846b0aec17282c700464dbc3b6878d04920e7406382f505de08d412642ef80d64dbc3b987250e5e1dac7e58fdf005e162c292858f0a32331426b8395068202cc1778c93046208cc0d881e1071e055c0428ce709aa13245d142bb85ca0b1c011936f0ee61c943b587331fbe00bc1ce82bb0a4633b42e08cb70bca0bf463a45e58b1e0144099807d036208c464945c180a62e7a291c52306063382291c58d060a31d40588051026604341dd83af06cf0ed45f342bb85ca0b1c011936f027e0aea172c2c700464dbc3b6878d073a162c2c783670a460b9405785c10649148e15d858f026208cc62242e58046031c12482e50c720e7416382f506ce0b049b787730e5e00bc2c5858f0a4603842e0c131026a08cc69d8c728a4709149b7876d0f1a156428c846f08f611fc2918d2507de4c4401f8d2f0b82109420585e50a0e43bc192805b026a31f22e0d36526c234cc2f882ff197d148e23f846f0b82109422684451a4e4d949b08d2b0be20bfc65e436780460e7401782c726de1dcc39782e506ce1dac7ef858b0a42148c2928519189233145d282ef08de11ec23f8ce719c61114279815f19250bbe2c782ef01c12e9600280b118ea0c1417e8f9519d90d9e163936f0ed63f2c312934885cb0af46748023057a0b9405982c726de1dcc397802f073a148429185250b1e1464624839501c211bc64982310466024c04e815f19ce11dc9038ce286830d241a08cd906ce33521cac58f05df04c41198c9285cb33a41728cc4857b0b1c011936f0eda1e341ce858f046a093415d81310466329a15dc76d0f1a0b1c192424d858e0b9415e4235858e008c9b7876d0f1a09241ce80c70b1e0ae417a8c8b064a04c40a1936d046619e4652404f8b1e3152011c2c7174a008c1ce804f046a0bbc171824d0ed63f7c7e582bb09ae0e5462b8cd11a3a314463f90092016330226bccc521ba33821cac2c705de09343b6878d0eea209c3b58fcb05c60af431282bf016a02bc2e783250c8204c423780f9001200e426b8c40857b163c15e42bb849a1db43c6858f185a0aec15ec325026208cc64742bb849a1db43c6876b1f960aec6288c57057a312c19c8fd718990aee15d8c7f057a31dc19c8fd718f1093611c824f0496093401985d319110aee23c82bb0b3a18941ca824d19ea1db419c878d1fae33ea616cc4919d2331462885cf0c4a31d4126900308f108d61638c5f0eda1e3411a8c6489af162c2c780af000604bc1258131201d11e605a82be809f013c632804f174a0b1c014824b0ed63f2c7ef802305de0b8c6748cc521ba338431285cf0052092c3ba88270ee61c943b58fcb0b160afc002864108de0af466a83410672320c66c81b9010201f4212813109ae13cc673404f974a0b1c014824b0eda1e343b58fdf00460e7423c823505de30b462e83250b16163c0988139046631cc05b830d060e04bc6548c8d009e2e7a62ec58f064a31560988233193d30b6014824b0eda1e343b58fcb064a162c2c78131027208cc6398ca7191e02dc09782bd00c63254646833906d6326211ac2c7064a163c11a4479858e163c1718325046b04c41198c60804711e45d28cdd004608d4163802904961db43c68c5518593166219861298ab0c9409c8c7b060a344a616c2f31a260b1c19281450cf2342a11ac02319ba2e9423c823505e60bc41638c2d1a2531462c5858f18a930b661686771a1930b6628858b0b1e19e46168c55816e332a616c5c9049a1db43c68c87064908d60118ba5058e08d41738c6d0cee31ac2e4824d0ed63f7c61682ff18c530b62f8826900aa0c1462e4235804633745d282c7185a1db43c68234985b09342e78d0e846b0b1c62c82c7064608d468983031a0908d61e4858f18aa08d4628402399ba2e94163858b0b1e319c6348023017630b462c8c9d025e016c6284c9d974a33746338c69058e008c1738c2d18b20c8c1e4858f198e314465c8c55046b08d464e4cb999720bec6824c898b9e3222663cd0f18f6173c69e90010499321e63d813d1a1508d60e9823498ab0f2c67c4c2d858e02ec6348c590052092c3b58fdf0b16163c192813918f604bc17e804f198d17062c58c5909e5008e5d28cdd18ce31a423c82c705e6008c3b587731fbe3f2c3e585c1185a31542c5858f190e0c940988139028a31f405b812f009e018c5cf8cbe999b189c15f4c8798b2333a62ac06b0a421464229867d08ad30b668380370baa31a464382c7199a0fdc1638ccd0b160c940988ccf18aa134426d86531859333e2c5849509e531562c5858f18a933362c5858f08de0c9409884f309ae31566668c550c4e402c15f8c7d015e34ea26bc58b09b2133426b8c209997053469d4c879a0e10941fc45c18046011424d85e10816109464085c08047092c011824c8b831784022849b08161704313876b1f960afc05780f918b304c419245c1999e31642e04c818b9217b4961824c98df17b43094c5988863334623c1450649310e09880f88b83311c2248cce8047174c2e485d50b82008c01480331a0e126c2058c430a0234dc9888c589887310c2248c8698d308e4163878f0f1618d47e5824f0496093400180330b3a)) (q (ReplayFast.packedGroup 6 0x15d494650e78aea4162354c6a921cd4e4e387872ca29b0bcc178863922994e462668f9aa71f0ae41cc538d899a12d29c5c25507253ff61f88ffca71301dc67453878e561c829c2c61d0d054e0e1648eb8a6fb1b0c3638be6a6f70df435d53718cde0c4a82bc57520ad4db61c387ef213a1e9c66c8f790dca1ddc1b783730d1605bc9b646059012014c302536d86663f2440447998ef21e6419953678e2a1df28c2d0f518351fce3f287f28a23117c3f087b30a2246128dac66d23694d8e03d81c2a6c3180415a53578c0609ba9aac5b10b721acc68952b7813a4ada37dd0470df54d4612a8364a65b4cb41ae532f9f5616a4205532b8c5a0b12992c241048a0bc298ec3b507763002502cf79140a46ea97dc6ab12614b6612a82f8a34b110c8d252c79aca4bec73052c5820e12d2636c3bb18d94b0e02d80a2a523067490b528f8d8e1b0c60052838a3a1c1a92ac06b02d148de2659302a43f02ec07d521d8c720bda900c07717d547e690e8852a36b13a426051af87061fbc3d38f7906de1a64196835ea17719b485d518787823d12210c421098944de274841f8ce2107a870c0bf062d04ae0958020a1bb147491650bb849e4b1c2b284690c3246ba5dfcbbf056d42867ce90589faf3f5c4264cc9999248b282bc6c725192efe5df80a4a04b4cbc34050118d32321a807c3b921e140261c583e0a0070f041f15001833e428208cc41902313f5e82391969fa701dc21e49318a0e14f44984f95a06e1f6c2ba863d25893e2e26c93029f0b09041ad4f7b8a76070c35f806b0c0e0ad26e6c56f1bf535ce2f386f09acf0ee495f4d3ba26e427c6fd4d37a03a0772699d0e10d7134be0ce90f49a570ec41d48b4c9a530c741eb4d278a8e4802692c3ad20423342690c53b070e1afa68fc6170c364212689c3f10a592c1668984cb1609347607480ef0041346e0c691869a27132426a8b1482f306940bc4d0f8a3a47e2660c1a900d124be274892e995302746608ca89a1b016c01c80a6810b06546854083810600040424d0b871e478a683c2551a0b0d941ad86911f5533fe4838909004133ee050838f03b532061458c8099f30b6c9b34cf584fe4d42679c573231d33c605f929099db14ec8984ce98a7646d2673c53b20211af629d86bc98ff0e2c63f4ce385964d22670c39d26453376164928299b314ec85d4cd58a763e2a0b9c4f702e5334e0d3931c905f02ec6b9424f8b1a20ba11cc239049d334636683ad0df1333e196839b05720bdc19f82f49997130c260842125b1332635886af210a198c38144b3899e103c259406180c2110421146bd87061af2663c45f268d33161e09188998316c42d58c850c3d32fe27784a0997b0e341f04cbb873a0fa265cc3c107cd32de1f78cb58a7e06542824cb38d9a1b0c4b44cb1820601ac0b04c938ad21bba642c4f1192520366b38c85101a3a2c1448d7699530fbc1f8854108ad329e1d083e8994b004400e80f701fe32562778c94993f15041f783f10c3a3dea64ec4e11929326664c84cb09aa264264cc99b099e263a64ac3ef07e64952649c3ef07e202742a08452991f13a46444c8d87de0fcc2bf864f094d322e6e98de5059a3732644c3f307e248a2643c65107461baa642cd671b063a8413b8ec89907036c0fe4c7f84aa0ada372c3870381046608c846b097d18be2fb862f0b7d1b7636e85470dc931f65dc9099176d19fe4008fb90cfd31ee91b859698f3151c2aa90a698ef14ec81290ba98eb133c57b4c738112487a638c66b0cce16fa62bc58d0b1e0f1c62b4c6d876a287a635c309056923be461889d11de44e44a14c6980aa3f4a404c23b1011319e0ad80f682e30f242c6858f078e05c2632c245058a16d40104c4d801e03fa172c14f06250af6021932482e3319415e83c902e231340ca82e4989b0f242c78231189931062ee8ba180860982172c5250b1e146462081de849b05641194171879209341e4858d0b1e0f1c5d0834b06720d241a383c90046163c6598c8519e6347c019816f0ba6094c3b88743193e0b9411883a5036205c40c04ba1868e0af45d08cb319c20b5c1648d1d0f023322172c3c905c931961e48c5698c71a2c1994ba398ce2e8c6584c57849a34125d1c2d519b90af662b8c4d0792163c15e8cf118e2315c62683c91a32008c2c78347196a0b5419b8ba3046131863a0878498bf07cc8824c5d8bba317262bcba118ad31761558c5b807a09825d0c3c91741179615285e498af348467883cb19fd315604d823098a71c943b94c4d87922e846264c5185964d8a626c24d193d312e5618b1b24d22c7a011c0231a313126300826e988b11340534c41846605640f04c2d8bfa09ba5d2c05f00b60c4a5d1ccad196a074c1448c5a8e1719443784023873a008c126c58d0b1e093415dc2bb06ce2d62011c39d0b1a163c1e380228b03173438540238ab2146401185811965008e011827119c20a2c13982891a3632ec62985e58bfa162e02f826e8a47189415f44d78c4219021cac15f0d0d0d06099805100f90bbe7c286fc8047008c68c42eb848e09ac99585b900410b962c782bd871e08c2126c3b10b1a163c1d483af169908d694780dc809f1cbc06e402380460b1c2c6858f073a0e8c11a825505ba0bac126804f1a520eac1d68b30809f2e846708ba11992347402780b30c4a4d5a11ac2351969) (q (ReplayFast.packedGroup 6 0x3734580926915f94fe6283850b0a7a1d126e6d3b515f2291c57e8dcd10023ee49da816315d2449c62f53f7a4d22f9a9facc0b21ea2f729f9c4070a1544463679110a2af1b3c8ab436787760d9a9f7d3b527dd4fc61c0838314cd4fbe1c98e6b148e0e2456553ed899639e271ece3d04e639029f5cd1d02c145de16d8e5ca22313bc8bb9110883f131c2678b131632118c20f53e98ff61dfa835c17b20d539a62828e690a0d433e86787bca3b7459435f854723b54f9e1e893cb8a664f2a978c54103264bc29f1d0d70a0d4f2e3da87bd208e41c49e553b5a7324ed48378af0a777415441052558cde193c8f4c4ef0d0946d613e85c0a1db0e4c732507382063e4a813c6ab21d91fc62be92fa8fcb1b3c8884557824647a20b1d02702c6306457f85730a6616544008fb923762f920b1c557204e058c9ea87e520e614dc2bd853f010a06542838699236a2e343f8883d206e46845f151b58d3214dc81393ad21f6201483a861116f541d63f785370d6d41ce2bc81e909de301c0d08533275a20044018fb9205a082483a93ba8fcb058c9ea902720e62bdc2b885330fca20ec422904720e2495499f8afb024646d29eac19525a94f4e32982f88aaf409c2ab8a4703d22a542b8816327a62a3c29b93ad100640b483a88011f7213bc0d093e2a7a7058c2ab902725aa05ec54a8a470a664eb49d4c803205a40ba92ad0b91601328e1c08aca9093018c13747f1a24a448460386071091177e2f085df0a05058e2ab902702c61fc465150fd99e62a62651ca95010a0e045c647f18fe2058c29993ad10023ee42ab9027194602148dd838116f5328e5488a810a664f4c9d641638fe207a4813858902c6021487e8c0d17c62e3436391bb0ec21d8c65187ef09e2449460350fd83d214cc9d68801100a3ee43f781a12376082435f8b7b0206184489a93d482c7155c8138a91152a2a042998163275a325c9d447f18aae409c8398a470a664eb440287ef0a661f96042819515964484892860710922bda2abc557204e1fc460c473d8a760e0c39e45578aae13bc9f381e90fe214ec0ce902707061f948dd8be28fcb15e43b08763205a427483a93c30385155e9f387f1204e155c60647658af249522abc3830af207a429d81310b122f8c36390fd23760ed427884e90ec21d8c3b28769180e304c81687ad0fde1f94892845f23ea36941cc855718a232429f3c7f120e54f7696a835120f14f0e035816aa4ab18f49e4875b8eb61b8287ec6c703d206742c48ca30ec21d2c9e15073a04e2bf23f8d0270fe243f4607907303d2067442788011f7208240818805213a13bc92a8cd4a1fb1fc481393dd17c932c627190fc8fe341cc0f48573109e200c81687f119614f9616383a48fe341d40ce88011f72082408187f0996306c46585073a04e41cc57f53e3a77608229eec4171b9941ce81381b127ba2ba2658ccb120e54f7e1c18e6a99630e0c65853d399564ea2658c533275a200c81681e9100a42744008fb90ae232c2839c571204e291c6fd8805213a1fbc0ce81630a6616248398af70706335466c8c9700d6181c28b853d081a46ae2788458a0e7409c523838327a5058e9ef90730a664eb4401902d10023ee40f485710726027c0d091ab09e241d40b153e18d3214229d4c803205a07a42c486c727523692658d07519614f7e8138ae9204e4f72839c3770a66409c839839327a64f7c9d68805213a20047dc81e906ee32c40d08cf3231a082454c83a7020619bc0b082a1062d4f7e29993ad100640b40f4857120e94f4e2b88af911a2233452384d5033a37ec4008803100a49b43ed87ef213a4f4a658c1e9033a070c6588208a0e70ddc2b8853315ee2a3c0f4819d109e200440188051f7240b484e82090386040c0359072a7bb07cc52393db876a429a920d2411b494f66838930aa7af19648db4ee3a59a0582645c63919160b4c16c8ee2a14f15c48534d3b8ae234ea9ead1bb17b94f4e66c869b0d3a4bba9e8c19d17be43d460850d9a1b20e62892c53722494f3e277816aa27b0f4c89e8202a79b0e3c1be8e6aa1b7436c66853cba4f21be2813d3b506fa409a9e3c0970322076a813d027278d4f262bb80db04054f1e7e48af2a78b021c68e81669f9341bc7e453b389de128a7e4c3330f534ed45784333a76a14cc9d6880b0f7e20143f7880120b63ee41be83af03421ea49d98f7706e61afc1ea820f0d3607c402a85f104fe0ccc7e48268a78708240e1810324a9328e2bc902d206e080c370847308f6328c3e753c18d5a101428547f189de059a3d7c7f10f5d4ea64008803206e4ea29dfc7bf107d4ef618e83d2a777040c0b353b981a6080a236cf6f08d94ede9b687629fcb3f940c352f18806407402092f100994186830820aa3eb13248fa51b588c646d29dac37d16e54ec682693aca36346c440247a983420dbc3d490710ece4ec29d9d37b107621147dc907127633ddc9d7c5490b294eb62b88594a7571fec3ba526d8a6649b2287c50f0d754ea62ba87b308e61b829d3c63d01ae349c9ca53a586fa0f5a899c57522654e8e3ad8202a74319c4340539f89e21a229cece611aca0a2471e4b35820e117c59a820288e311c4370506981aa470494b46e5a0d21b929cdc385063e0f529ccc53306fa21729c6c45f27194d461c793509c27376c6c281331c254e5e16f921ea72b) (ReplayFast.packedGroup 6 0x48aa0f2c6c703c93c4678883d91e014efe9df880aa92f14cc8295495a19e0f4aa49c6c328530df4847482b901e20aa3f1d1a102f60cb434c83608ed316243f187e70a2e1da4a1454918d86521a423c847291f1efca4653d9a7b252361be90c0a9170ae417a54898ae214d48679458a7b34f643de515f8a66457a7d2c1a9011e3e9221ac19f0869521e1bd908ea90b0e1c81e5223a4461c1aa41c3872129520681693c8a8ff40dca0b547d8c9616fa85ec531081e42f2a3dc0ed01ea0082a3cc4cb260650bc40050a9843a42a4111547786461e3c3878d3c88f3189423c547588ea10b41fb5473895e1372a38c5fd00c951be32984a280cb20dc13780650a5951b63b78252a8d7112498954698be609cc634546781ee02e410d546585c23172700ce611c0204d46df54638026002c05147c9806a1f22a30c68d0d260d8a0ecc1d9089e02aa2e9c16f030909462e9803304a1314e0158c5300fd517e3bf878928bb09a400282bea8b715a4111545986f64302836c37b20d948863368b7524414c4e2ed861e9ffb15047fe8021011e114a949c3bf25254bc61e19188a0fb07dc10d44ed813a15042bd83fd25aa13b49788453031a3ff4075907c9cc739cc9898e6285d30ba462047c9830a1f241fd427784ee0a2476554579b2e10c47a5545583424c7a33fc57303d219fc2cb5453845602741c69208a8a3232c1da88ba98a7314c11c544f8aee15e4618526b8a6649aa9a5cb1109962c5a98ac1e90a6615cc98a50658a66419298fc5331ab5430e115809d2185052e98f814a8107171c218808326960fdaa26cf9f2155512e11381a7078608742b49118a893478c04d8353055d3c6e78b86b51e354a760d38227253934de29f81931a6d511e0d392a4a88b07cc0d083b50421510e2ba80d50e363692a20c051004a04cc03f4c598b8617c462c543f8b8e20241fb87c50ef150860e980a2a66f134ca104dc5a66e3712870d0e1058950f61a382b2836f14e428a81b7087542fe29f90bea2bb1aac1cf915c8c6718cc162543ba872412466854398a661662a1bc53b070e1aeaa1ac28b26bd50ce02f829d01513aae74b8eab04fe3a1299bd433266e0b546f8543385b60b5c6ea4dc59d6e371499b519d98e21a020c1d19d03052b6e3f08fb915b550c62b784d90b2d50be2c2856f23f950b62be86cf0dd150ae294821a89c719c427154298a9e0842a13c43107ed41861d781a103d24182a12c7bf218141568dd90552615508e2b98594a84315c42cb44b9820e3ee43f0820f074e1c1432c84b8841b134c1078801041934ae1d78d2aa2330f0488c4d0d829a3432901c5372405438e1c190e2a3d714dc8f542eb82ee0baa80ac38320294ba626892e8a83b0f0488c866f245a1b5c342864b16e947562b88828a37b475438250a18d0e12343404f878ae242849d64545a08e403a286c1a11f0d083608384d3283a16642a485450a1a08348de92c4a83f136c99e541d89a6165c1078800a837192c3444dc585b23712a0cc26d05695056a0a8f0e894f0fcc1f784a6a82f1b0c3704e119b5a04fc708541585ae3ae242ec53506f62172231c749213a3ee440294148843118c21054159bf615248824c798a6a06741dd918f18f215247c351ffa59a05928ccd1ff10c9083e3f08fb9020e083c10685152331504e29a93aca823176c341504ba09616629fbc38f27ed139e084865d216504662738118a81b1864a06540f80864e5aa06c6150b7d502e31e8484818b119c06246558caa24aa91ac66d24691bee37d8800a81315c480f54078c9e13ac24f4f85848e3e12a02d14f1451138e09184e32807118c26054018d8e15c49d693ff9f3a1b823e4c7430f914ff61358cc0a7f7118c27084a4a7ef02847d353f5886e4fc603581e0a46b118c91a53ef880e14129e8c2d90db904ae24a848b0979049e093812aa78f49a45f753b58f8a205a8cfc69d216512e68cf851509714ea666c83830c0e485226fc46309be481297dc61108752b6e0838adaa45328cc2698c2ea41f118c2709228a36318747e151a388c6093a8c2c4e9245144460ae8688a1fb10642ab4a638afe298a85ec4cf23624cfa832c5732752164a0ffc573241a07fa7cdc38f278d31d60d490bc914f196418943678ae6483a0b1c209229e058a104d3b506ce31d454a853302c6229c4548209222243f273ec6cf2089397e35587e48ce7031c0fe43678ce606749da91850ce631d49da836722712ef616c8202841331d49da8209152a2ef45484e3b86160ad25dec5330aee16544008fb923762a02104cc75234619cc0ce93b5230a058c35581e9033a213c4008fb90412040c402909d0fa6200c8169065084a15f429d93b527a240bc26a817b0a160fd43a28f9b00d602540e1843d177a0ddc72f8e3b1cfa4bec16b83a303653e6e26a884f10061f6c2b993b502c205a406384e91f364fdc8a28c16a0cb06749da906523094b267b780fea0cb06744278803205a4ed40b192c927e919ce63a8163276a19cc9f7838317c614ec0f483b520c94fbe355857d02f6141c28e916a8ce7058c9da9139076a19ca964c57303d2435c7f35185a30a2f8a8d1d3b507264fc473546738d9e25445f18955260e44e41d386729b9b468c4024c7582c637349da93ef15fa31d49348b0098eb2bf427788d3119e4b248fd8e7915f6187463a4dcda76a))))) (q (q (q (ReplayFast.packedGroup 6 0x470a828c57d20a2140c1f785bea5c7057407e526d8ae614cc2658593234f52044014ff38c9a3fca8cdc7fb0f1145267a5847f1be5448e18083e2a1cb189467150df826a38827b5c34d1ed60bc2824c1351a8107060cf83830382427c9845001871a325e0ca90de97b715cc5ebc6cd0df241249844bd1a24643925e5c69924d92ede3089164967b0efc032c58f023e4a9c9528b3d03f2147c29580650b5a18041628314967b047c953830f062e07e48cd4ae5850e3b2a53ec3b715b1283e50780070c9e2304461857f229213bc327857f0aca1b4424f86890d0a176c3174a0f95c62b9c56c8adf0ade14cc36683b724e2132c26a8ae121fa2b724a5c19f29060ec44a3883e92932eec5b74947a6da1ee24a2c12d23d9152e13a8efe83ff159c24f400783fe29f45eb8007167a2edc1da94de80e3438c402400795ca07fc53e800700e208a40d9837b128a2f5a038cae5000e07fc53e854b17ae213c400880b208e1efc03881b306f653a22a5cbd703fe29f42a581b306f62b944a2c84f10161efca74454b95ca07fc53e8bd7109e20040cb81ff14fa15cc42788050fde42742a58bcb0a7a100c97185088a9707fc53e85350b060e0c4038461066e0e2c64b4461833e33648d38cd480e3252c4a3930117b5001e0ff8a7d17ae14d42c18a0f033e25244a2838325ea2f2c80a853d17a215bc7b884d920022004401926b0b2249b40bd87db00e201b434c850907ea2b9406a81bd02fa120c2a58461000e1fb28e2c3f5037941aea47880a8f4718e48e241ff97ae07fc5078ae5176e07bc3d18bd11d3f3a7ca1847a397ae15cc8358bcb25aa05ec3d1882117ad496606a94311f3e07f2835c1ff141e2f5ca0f8803205a2b9492c8b3d29c20cdc83594e7036553a68608bb6a0d7069c5eb85730a7e089c1c88bb720d6077aa61c1950a112f6e5db8b6f17b5496692c880083ff2b94a778b3d03422f5ca788bcb0a6253a40d994ed2846356c40281030fde449419b839123c607fca6154f1a9d2514c0d954efa9d2511c0d954ed845653a40d954eb86fa1afaa74cae517ae2084a73c80b0f7e52345db54e1900a1fbc89254dfa2722b92a6ac1a7023e086a919c6cd2851436e1d690daa037147c9524ed1a5d2145c2a792169d8f03546ee4ea9a466282426a8a06841707a4817901b04153a7e7cf92969d133a2477e8ed104e63aa2744cec71d3e09ec7444ec784ea0a1c7634d6b9afa35d41398d6aa94308a41f3542d8c360cdaa13c02b284d506e355942ca4631864a0d51c99da60a2c76151a584560f9a898c5351f77067c8984e5187864464056856923913936110821f0a5615a494f4e4b8a7e163c0d3929d1a6e4d548f741fb803a007c0fd92309c8f1aac2be8fe70a164fe490394a106c52cd62bb8b349c8b427c8364e3f891e4692718c5db23a11c4e2029084810306e40138080867f17c430993751f750ba617482cd1cc10ba672494e71c620cfc72585cd05d210943894e27806a0fe2389c71306a600d4713433f9c7e391ca738e31067e39441aa8e489c7f539c71883471c910cfea738e31058e3f0c71f94e71c620da4722833f1c91355e7ef88328e270d4c71383f9067e0d1c72287131c8d0ba6a708d5729ce38c431c82c729ae390ca6a8e4929be0ba47e18e4d1c960d4c1a38431052e389c72381db037229a2a6fd4e71c6239241aa8e51067e0d1c7228e4706d238fe71f829f29bd5386a738e311c920b1c1aa8e5118ba39341a394e0a9cf0b5c1688e42839701740e580a2a6ef09e42f8805526ed318e0b78c62a9cb00fc90354e39fbe2022a70c6b51c8d3a067408e7b0d6a39aa6d9d4e11b660b246d854e185aa0b2c7184e539b7e39841658e52a9bf1ad472654dd858e03f2a6dc425014953660b7868b0de5535ea6b82d905a6390aa6bce4f05963972a6acdb51b7a0b346d954d39042201484e853b20d953461e894cf8f72427483654cda3de2142a12cb1306fa30cc410880b284a2fdaa65cfc30a1153267d8937aa05714cc8158820a98f067c87153818ae607bc0699380a417482c11c467382f619ca955c3a1255553168d6852ca987026c0b0528da4364c2280ec5792519052e2b980d3063a052a104c23104111bee37d884e822b047c08a8041203a05829cad3c90aaa4e52a60c569215152fe2aa8202837f065c0df52a98cea46f695491bca97b0e741f054bb802603e2a5cc06b0a7a114a21ec4d1178906fe0c791ee837b15dc06a9390836f10f40bd81bd037e1ad40db54b783de4a5aa5ac57d0ad507fe0bd80c703fd52ce04b81e0a2034404410414b8296165a59ac1e901aa133459a54b18332143c1bb81de9f27026c0f044df89be0c347c954af891e4bf2a13c5c7284d51762f9862728b952b67ef8fcb1f76167c40854ab8af60ff424f54a9878a04b438385650ad2131429482229027204c2ca4f83818618b47c1504da09a213aa53cdb502663562a52cfc701c911b6236856aa25344a4719528585a63a3a894ce43059e36d2833c243048a0c4a63ac1a518e93ade09a912910bd3a4683391b299bb3a449428cdd1dc93a4674c8eb7059a3a42a51c1f9043552860068faaa93f3d7435a8f56a4c3192493046658cca48120ebc2a3185907260eb81c90a594d7e2e782db26bd52761df83e49f3b14c426a90571f3a4c0aa4dc6112933133c935522b8ae6) (ReplayFast.packedGroup 6 0x83e23e886d109610ec10783b510ed083e269853315b615cc2c98801041e21da56dc9790a66465445d48778fa223ea21dc43b10ed25861c694bc90ef0f341138e51003e16f4669855f1c95212e23e87d1111511f6436847d109614cc4b0484b91be2cd4447447d88fa15041e68adb109621da56dc47d0a820f3456d884b12092b6e23e854110da0f342999237100640b4a5b88bb1097163c425855f196d212e87183c319a5156636686c711d24bc4472447d88de0f34436801d002e13cc2ac822712f204bc23e88bb10ee23dc48284cd0a6e510c425890888fb004400e846f01f2117c1f78c9f099a041c56d8dad1c4a200423e80d511aa20a446f455988de13cc2ac886d003a005c103812f1796327e43a888f0ae614cc2659226979713346ff455990da0f342ac884b90da0fbc29f857d0a0a05ec5e58877099a212a5e5c3cd0b1e069c9789354909725e445d890501aa212a2acccb70a7e156443b88f7121224142668537288622ea2acc5592542438a435c55d0e0d10ee1df83cd887621ac436853d079a12a429985b90b7a16c42d5837d0752327c44b9489202a239446c90510ade132c5e54c9f993e321445f887509a6412c9cd43cd91be4b840f788b506fa0ea464f8c85123e223c18f83cd0f6e40b494b93678fa2267a970c53d07de4b82977c31f22014b8646d948d02f61ee491c8508a25708940d3912aa1a708940d390d2a58b53241eb52a38fde4dea8fac3a9227947063db948c90b307bc1f7853d25aa142434c91a111264a5c4d1475d8af242ac3ae885920b146663558502a2570f1495150eb844a4a8a39ec19f0e79438e0d39354a1af01dc6cb4fb58d9e07ea21dc86b0876235425489948fcf0fbc44990fb0d324b7a21dc86d10d61f9c21d4df79dea3c3c1668f588fcf133c298906b0b3112a68358820887710ec4cf87e709de32544d788df09520fbc2bc83f31bee3a6e063857b094112a62bc86c707de0fcc3708639095137de0f793a299530f1408f831490df13bc079946e8fcf267c435888f0fa222d403b87e724c61ee23f3d45911691f462bd8cb6887721b4435886f10da11bc279843b0c0e223c3f384c908be47d432c88df03de15dc06a8683252e18e48e0443b911e132422f8537081e32a46fb843b0fa21f8482391f5096a4b146688659020624144db83c51b42179418b4df78992103c447845f08de004400e88df01f207bc06a92970ea61f849708dd89953223c2378011003a237c07c80d51bed21be437891f291a3ec4892486f91be21bc837890490df237c1388ca9044a22d43f384c908be21bc20783eb23ea12d41c3857703de0ea4a46819f11b61ed43db817d02fe416c81683730406015469e80cd26cd32a6264845f081e1f9c25a8ca90206147c0cc81a7116a0df4a4190c1136e1ee487183c50abe087a654c4c908be103c25a810304420f1491989b68fcf523c3f3497189d6194ca55486b930221b4654888709a621ac48b912b12e2484445449719952221c435891710da260429984d32256164c40287d300f225c43f7880307de0fc42a09121225a181c22884eb12ee234c34c902d07de07bc7da90ea995326044368ca921ae44ac74d50d7899e132c4b88977192a262487d869920f13a6e4d3898c9ac70edc9384ca990d621b41f785b10b563a6c47a8ca90c3e358c86b89891dce43ea86bc533192a25844bb4d63922e25c43088011002e22a4054823100f6358a654ce9b11ea32a41044e9b922e3a6c4b88ca909e222a41c4916912e214cc1f783f1131215c429e845300d643ec7fc88129d37245c267916913125384975486b90da3a6c443886b115226041f785ef12e2133c86b88f5034e026c3ff50d78a66105c2cc486b9d36221c436919913020fbc2f78971099e4bbc4bb856f07de17bc4b884cf10d615f446981ef22ce200c81686ab21ae142a435c86b07d6262446984cf25d6200c402909d0fb62004363860d0c1214ec0f790fb28f21ad434d851309014bbe1f783f3192a13bc469898922ce200c2bd902d0942031c6d251999d36221c1f785ef12e221b41c1919912ee325446989890af252644c05199a33215bc4c0519989920e0c9358980a2c71b7c81b91629d373a6c4c688d32282260274dc98110da134c299912b1d36327c4b891991312164c4008fb9237645a447a5199a5d6200c81b88d307de3b9c8d04e9ba2560fbc1f888a91d3601ac03b89710c3a14f422b512b8ae6234a74dc8a910da134c8c58e93a4c620126e3c1ef0ae6459c6b7c0d3225526ae0f99290859f0b3c74d8e930596371a4d4c3b5076e242a4d3d19916dd266e8f291d692f307cc0f788ba8dd315a43744961882e48da070c6c70af2369485586e1005a02cc0708fcd0a45252636686c7137923f60cf894891b714eca67948c90db269c436897911b6208440587bf291a2582456c5330d7521b64b089ab135221b447e9055134d21b643688ad13230e340d38227192d21b64d589a912c2236c3638383033e21b45bc89a690db14ec43683ef07d605ec4d38d6f109e1a6434e869b1002200c402850b0a121f6c3f7909d0af614f435f899b25de26424d5c9a712c233144d588390ae6236a8acc39d25b13b9e34c8dd18a7e530a3b7d1590ea518fe31085cf0c7e1dbc9b442cf9ba20b541678ee69ba3375c1648dd09927157c649530183ce)) (q (ReplayFast.packedGroup 6 0x1ce0da896500e221b4039822b119622940f485730336255c26791671002200c7dc902d220a0e9c403891319c224ac10193c9018e14644af419b833a14cc1f785ef09e2244c1c4819b0996257c64a89691a7605ec96a419b8ae60fbc1f894b90b2101ce0da896510da01cc4ab84f110b24fb44af4073836a2594299807110da133c10385850b3232ac73c8cad100213bc4af845f0ade232c0f487b30d8244640fd896d0afa32ca038c071036a2592038c8ab0b1e06d42dc85b100e601c40d3819b12ae150468986b3289601c20cdc0710a6606d44369447253a0efc441810319a6232c2af81e70ae6165440088030fc240b4663934712be1544101820f018e034c4b48655094d01c60da886d033622944ab84cf033e4bd444192a7254a232c2af851f00e2459a1f5c19f0fd9066e0da88a50a660fbc29e88cb109e20143f7909d11e501ce29981b510da0fbc1f88955129222941c38073033601ac1f58595100a14f422b8607222d0fae2b988ca8337232c1c3853307de15cc4108813100a05ec3f7909d0eee14f49f0850e80e7255c4aa88a512f2133c99e88050fde14cc9bd88cb099e229499e853312e2201484e83ef0d3201cc285817b086901ce2b984cf267a200c218806f00e618343048805213a40dc3ed88010fc20e1c43483eb0afa15ec4b4895f0d3644cc22f8cc70906120431d80b1033642ca4bcc4cf1b9a4cf24b8c4cf1d264cf24a6c1a721d525260da89551196208440287ef0a664dec491c69907de374248cd2a31009242e28f90a891e73de47fc8434917314ac85448ab836a23ca44ac37d07624f9a177c3bb05de45ca431c37b221641b2425c17b1fd91e8e04e8fa68ed301ac85e475d8ade117c431447d82f64fc2228c32d06e110ee299922a879b05ec34c875c841f15e41f783f3205a40dc10187a30dc106d610781b511be0f34008801d087611444cf847d01ee194c3b489af07421f9e35586ea8ed311f4063888f116a0fcc6d2875712e242748d9899488fb223c45a83ef00220fcc00b857b0942129c2758653014a26544a1807701a6352a228c1b50876223c46f820f116a21b4008801d08de035426680f908a21da423e89ae8ed3133406a857708be07bc2c286c71b4a41a43a987570c7214443d9909d0cb2144c3408ced0c3a247a228c88f116a004400b80a509e6265403b8d48887706d446f81ef041e22d41e6886d0b0a10ec4d786c70af211444828841136e0ed462f8761205a36940638519133e117c9e487cf12860f041ce8d008a330fbc1f9876888a307bc4d785790d8e16141f782290a3211444db919710be40b481b87e71b4a1b844cf847f08be32843e7445184520fbc1e184508a3308a41f783a7076e26dc228c3e72542422428183510a0910ee1e681b50876241480d8450887706d41e6820f116a212c4db90f711bd06d610783cd10da10ec28c81b5112a212e2c6884a912b32542999141134a48dc4008fb9073e46ec4858559845252720dac1b50ab222da42cd2d520f20d441ab83e88ab315cc0f7853307de43ec9858699100640b42ac8201115605ec96f41b5836a213a3b4c57b197d06d640185730fce1da40da47e7a05a07bc1f783f309de3a6c10141b58ae6200c8169037100214cc2c283ef0b6a00744d186c721f6369485586990dc2031c0bd85090c7214f44c7840f100e24641c59159058a24ec16c8c8b05a6330c0da87ec8ed315cc401902d03de080c40081ef0ed250bc360911912911da640183ef0a66156406d8007073a34522acd037205a15cc0f786c71b4a51e4370847f1a59146621d857303de14cc1e6886d07de14642ac88930d8e4c2c401902d206e369485586e102f61f9c42c888b09e6326423f8d2328f115662b98cc51072225228cc43b041e0f3443685590ae614cc2698593100640b44008fb907de1da46e389ab0a3222e487d944321561a640bd85090a1614742ae857b134a4a7c47d45198afa146245cc9bd1212001c1e18ce12422248a28cc4510a3222e4978894d11ef1aac64348b99f6a242a3b4c8b90b1a1da445b884b8afa4bc47da47698ae614cc2c98803206e40b41f783f30d8e510c6d288ab0dc2031c2bd91e08ab3450421d447d8a7a11462be83ef233110ee10783cd07de00441f98017112e10ec2b6856f0ae2212c46c88e510ea3234a038ca511aa02941d090d68877083c44b83cd10da10ec43a84d3231620044028fb9135622ec1df883911d248b488c851d0aba531a21dc89707de10ec46a85ef117e0e242288979117645544748cc511ca5144853445189e214cc1f783f10ab24a9423e851f11d20edc228860722c911f611484f107de0fcc1f883c325424224726845308a2053430384a124d6132c46c443b887623a499f88011f7244642b492a712f222eca2891048877133c4d3420f879a21b41078c8508fa14cc21d88d5099e1da4474884b1ace511c45d484b8ade15c446c8c9511c91da664288d50a6608aca2580170b6222eca288769020619bc1e08cb9062e0e4413747698342103c2c294450ed21d8c97f9346887711f410783cd10da212c21d85730a66321447b890b133246ec26791e491ef15cc29986cd228a23dc26789a924e121de3668d62909708ac425447d879a083c11588df08fa26dc425c38d197111f6a23914f120a0fbc4d78ee72065083e107847d26cd) (q (ReplayFast.packedGroup 6 0x9148cc80a90c2e1a8430751998d4250328cac2c50f020f74009800b017e02a40b051778b7e445c18b85fd0d0d459e1cf87e68d7b164c35e8804a2cb02ec1625129848a445a88ec3a10ca21f9a35ec7ef0d79446e34285f70d1144460ae91110bee1a12350c57d0da21a843764ec19d820b2476250f787e243dc038510ba08a13bc8fd864f2215445e338807118e1313600d8c4ca21718bc342510589aa1d6a779c165060a1a126e7c2cb1be5331e6638dcf1de60b2c6f84ef39de6373e16c82cd1b9d440600c800d01fd38f671e8e60a1ef13a425f50eb89e2447272ec0bb18c9116e8f7845a9c733f7c2e04dbd85d238e46de8e5c9c9f00e407f4e3985d2393a6dec2c91c711ace87586b31c720b546de50eb9c6645dc6da50e38072244ca3350d98afa142a6e5c5731661370e6e182db2509370e6e182d11b953c6600c800d01ed376e78c82db1bb537e62a28752966349941014b2983e643648dd4a558ce248ea4b0c14502723842487cdc905ae0b546fc48ed833a14d43ad48eb83be0694682485b871a0e2c055477b8456024c0ed47158b961dea210c421165a2c8c55981ef0ae21b1c38a8a5509524c2c87d8b251002200c34c853f032a1eac816903720fe41ec6d286e11652031c06d8639199e0cda3cec3b720a51c56a448b25033e15c441c838316622de40bd88ed11d60f0496d442190b62e0c56481e9261620047dc918d074e201484e87ef100640b482d9099170e41bc5bd81a1263e14cc2b8890f122240bc101802d01621c44532838d0e2a2dfc2108337129246944fb4421871a1634081839d12c24d144fb9217262e04cc5c08d7f0cea10840e381d526ae0c5a38ac0db252e0cdc4fb822b12c11c46814838319b205f466a80510e221c543ce877d2193318c404837090b7415442d8ad292370654864485ba0de2e342bc83b51236216c535819512ae1a648dd907f0ec2317e19687ad03c9246e48e891b20de2e342bc83b503e61b1c0d0817b12ae1a6434d869d18be20ec3a48753109a1b848dd87610ec61eb43d381e507320cb4197862520fe29ac1c18cd519b205fc6d283730166014c86bc5f12165317e7dc87ab18be079453590c9865a41fe1c6853f20fd429e1ce9002a0ff0d7c1b0839d10d11d1e32088270e8d1b161159448829715cc9dc93bd0296079c83f46238d8a188c370507f820646a2834c80328611b962bc86e4933742744cd904b82f610d23e0c7c12771406e1c7835e9ff30df488d4fed871e52ca7f0c3df1cc1396e2e6803107ed36ee72d8d61027e36ea533c38306fa299a7e9c5c905223db27e7c57f0949181601286049f6b0b3409c84791f9e0c927d3d3431b2d3e4e26d8fd29f1b39841ed8f0e9d433a847394f0b83de15e49d191a09dff3d149908f1c9dcb090c12283109d9342ac76487569da7031ca454ec9a13a10d2755c03722d93a4e28e8e929a6734cc8d04ea19e5e0f7c7a24e9b83e64f6a749c5df0d02176c2ec85029d173e7c4144e838a4e1c12414c573105139de29a837b07524ce2726d0d103b9392e1858eda9c8315e4360855d205a40dc10090c90dbd389e18f89e29c4b173ca3686408f5f1b1c0f787af073137fe09f80e69bcb3f841924de1826a31a26e6c26100164caa6e0c62108fe19026d9c27f10cd36c602a823b1fbe1c242d08c3e9b5b04d467a4d898562152c19b4d838b3e0afa644cc89004135f61bd807c9aef00f415394209aeb1f2c412881b269e184a6b5d3b50c25359e2e482790be2184a6b1c15b05e935262f6882a993310c464c4d3b827e0c92691c051027201fa689c5f31a7a4fa43304cd38efa1cd40874cc79e1637541698ee4997f0b3416b8dc099675094608475f8fde1d7a656cde31bca11d46f04ca1804a050403f4c9f8856216264ecdb3225126ae4d5941c993300aca1f40838056020a64ac4d92885323e29991da90b300dc42c4341804a0d0221ac53b086932362b7923c99170f0c7264c89811a4ff2642c5cd28e9319e16a943492e317544b84479859a11e2332c151295d11a6234866483b30ab40ec4bcb8ba2389a59ac03d28652b6e2b9944e857b0bb415e49ab991201c24d4cc8f00e1269664e807089cf196c273499b833e46ba288c5850a2126662ba940a931f03cc9e94979813e4b724b8c03707f525b615881d30565255e92791ba90ab39ac730829310aa17946b248559cc239ac13d8e408eb715cc4cd45518aee21542a985510eb64a5a42ac57701aa121483487df0aaa2154370494983d24ee2489c039175922ae53180c329ad21b601c80bb18cd21a61aa94ca90b3175495c82389027011424d92d3240d1dde2e78f6c8d670b5c16c8db08cff09f413d8d6a8cab15ec9f74281850219547c68295052635da32ac2811aea3b0c14b8ed285030a0432a827d04fe362232ac2811afa0a1477f428184f60a0c1408d828a9719542a58eab04f60a0c75046558caa4724143828f1d9119567428e83052a3a2a2a5c27304f2152a304c00b058916c62e793688b230e2c1f345199ff64d7a211c4250845129e33a94a889070f1433a812d2379120633a81a7078a04b4a5482230a4e39da22bc255071e0aba107c319220107ee1c78f92836b05f4386419ba34e48da039c4f10c3d01c60da8965036a01cc4aa807120fe232a039c071036a21b44b280731106232c08384d30cfd) (ReplayFast.packedGroup 6 0x4c40ac815b029a0f943438e0506123a1c9948280850f10948e88eb1085610c4759815b1ad909e605482e5007606bc1ca8cdd0c924ccc8fd827905920a1c21291d11dda10ac2188eef02b635ea143c2e5007606bc1ca8279059202a49998cdd050e13c434386a71d8220dc18483e502b21b4e40984548d4f0a2c2e481311ace20547ef88671c1205346bd802907b90a1e17280a9007606bc1ca933304f20a2c16485c919ba19248fd813123a23bb401b82870d0e1a9c76083dd1ace35ec40a814d1fbe219c70446a7861246240328eeb0c132e6c1dd8b26850f0574724427985ca02a401d81af072a4ccc2e48cdd0c9218e406391fb026209e41438d7f0052182426384f109d205748e883e907ca0ddc1d38f0508620f74321cb97172a29a45c9845f0ade067c24287d920b60dca304c0a905ca00ec0d78395050e35fc014933304f2172466e864923f604c4343860907ba3b04300c60104de18de004801301fd182621284330862474478943dd80a617c4959428781524ccc13c8cdd0c9247ec0ac815b029a0f9434383091d82390c2e48e0d0da60cfc212842b23a23c1213cc27905220a1c7604395866e0e541ee8f1704f20a447658287850e36121eec28b051209cc6d182871db90e5675e8ea3052e09fc6b88e8d050f05640ad83e506121a1a140cfeb10cd06be172838b07d20e541f1403b85ca02a41409281050e0e2c172828101524a0414386a10c120cdc930803b101a38f41ee8153061d00ee19b82430c6e017c01d826f09e206ba31bd39d07ba445c18a81570d0d0a1e1f483e31b120e5418483370d0e13c48bd82871d7a35c414b8ea28c131f9c17291fb0c110e5615882b706120e52304c6a11c8d0a06355860905ca47ec37582810096481c278809f25820e2c71d816485031bac324860904820b9486c834d07d218dc14086a1222d18de375860926461924120863704da4234866463787e20fcc03884e924e9183e1f990f68c13498413080471f860b948fd87f1069e4362172c60905ca183c120924501521a9c6208043029e329430b829f211a411407f80bd0c6e1bac33b83128c6f090484686a90d46190c88b86368d4f1a9c05488ef8dda3c3a425c29f0ddd1bb66e78ef48d4f1824172860f0452090492286a10d4e0f8c1d388ef22161a9c1209245219a1fc40cb908d0c2e0982353c57d05520d347e1834f0a15183e62e83e90c6205aa172c0a905ca4a0437683370d4e1bb430780a907ba1aac375867706220c54377c5fd10911bb61c5860f81520b94940813107d20f8c11483a711de15f43508275066e183c0a985e507923e34195878b1f96388477a900b08f252b477086771dbd09d637682870bca09d478082731da909d613a8ae48ddb3ab4751829304f635c42f28e8c851b0a1c7568ea3052635c2143c28d1b160a1c6c2428d851a484a307d2450c2e0abc121860f259d1b4e77782c91e0d0b9605482e50d7b3bd49c18f0e85cb1a8417246a79c7a17949ce42e58fce193c30486430cee1a9c6268337097a491405485bf0bfa0b9471e46a7897a491430b86a1189a16fa25ec3f107e612f4038463185523102304c67d0fcd180e1f883f300e213a48e6452f81761e0431986ee815314bc1cf8cc501521aac86686eb0ad2212c95383dd1e8a158698e8b49076e2daa297c57d223a0e7c350824501861af41f183e906020c0c17d90f724c21aac8668931265a42340cb82610c2e0a06343815f056902a61cf857d01521aac37641af8cd6185434340a9a23a091436886d30c66004c0058019003a02ec304860f035e19f4a068617015247fa0d7c6091096447412286330da21924894801d0c1e1b9c2b492a7002600640d78fab0176002c36986cf0ac218c41408687098e057c29783dd05f60ad45e8452f8ae64384136860304c214bc2c988011f721a9c8dd917315191a9e99a8a568c13447431980bb003a15a495386d30da21b3c14086eb0c121a0435391288c1318246e28a7f24d2295a318c6311c9e0e7c4254e4f85023314529822924d228fa318d11d0d7a18c414084f1149214c42638cc514a6292c2b788771489298e05d8e4e8c630e7c31846bd89de193c06186852632298a140c28122ee08a435e864f198a459c2b78281073e45dc11486bd198a193c3508e4702f6421c55b88391589421e934908715e9459e55e926916251af68bb839f050214d488e86eb0d3218c426384ef09d205748b380711b8a466434086070d46182436986ef0ada1af2304c6eb0bce09142df86170c1209828ccc6eb0bce1a848944631a23a09143428689223618c418292452632059462e8dc51186465635085bea2ef0e7c140911d07ca212c8bb83030d0945de8bb80bb058a1b4c813517789de131c375869907d2459c1a78dc4a2cf14d456f921b2605212e1f283e9223a190c3c082c5017e059c278838b23290a061cf911d22ce190c32482450f024cac00e80bf0502212c0b383dd0d4245da425c281223a459c995800b002613c4425838b0151212e8b386790502447499580bf00161e0432186490c9e05841ee90e110960a6c130484b87ba4c8c995801304de16bc8cc83371096391a8ccc78126690a068b3911d2656002c3c0864907c60fa417d91990cfa057c14082b5066e098499a5199a2ce44741f183032656004c05f801d00161e040b286870c86)))) (q (q (ReplayFast.packedGroup 6 0x12f46655109901e442289ec2252279370e2e184d6997f370c16c8cbea487053c5d6486986a621a262cc28518b133c61808cf0901f0fc4407477b871a1dea7e9c0291fa5396e23f8e5a922705344894c8580563212633c5c918cd064e29f81929c7f011471f446989ca11a291ec19f26d9118629d8460836f14dc0db44e78216139a479c53b11e53dae1a48f6a98eb149463a43eb8a760faa824c5c926ed25262bc89489a9b3534a538139209148ee85f834b192d0d5e96a835720f1355609a8d54a46341bc5a152279efa2d2a8b0c6af22c148761e28cc8837f0f1433792db037e1c0a08ac11f239204520c6c4eb031a52aa7fec225034e413c365853f032a42fc453833d22fd39360639250831b119c96a83fd09d606347fe4bc588be2f12453c1a7044a413c72646fd8d9a416c3d5904706e60e6445386fc901f16ac2dc880ea4370f14337811f0e0532a63378ca8a4270084026840916ea482e84287069f431b642bc86c7215636940f283a5073205ec063832d04aa0ae47d04e4f83de15e43638da50732393c370520787e20fcc26251fd834e047c112821b192e39c42af834b217d242e2ae85691216141a8fdc51d0a56476c85448a784c60ae445351f585ee0d5417a50938d32424a5e2c4c9178919565e18bfe8327064c32a4e7794be39dc5a551e5a9a639dc0bd907b1689478e2b491f0a3c350c492c8e9f1ee6200c0bd855507ea40dc9f086de9ee703547b994308fb31a6483d46fb880614222e0c84f100a4274400904720b614d41d8837b033e1f64a69837320861bec1b781c302fa17028edc55f03ce4f8a8ecc22529a947360258454897f12fc0384401880214221e6d2d5079a41e28e4c243048a0c3a23ec4c702c9051e23e8146a34b342c0c5838f01363e6c8d2892f02d2470603892cca27b0e3c04d91d8a1ff0b34a0b4cdd8b0a47f2385c55f0ad21c2a407d11707e6490c038441583de1eb49c78cdc87a70b0c17a40f5876244f407a83d286f30de487f41a38e1a203c0d184150a2d196e32d865d1fb542b618a831705820baa07ac7b50aaa42b2076c0ed01ea46b48f851bd825a500a8d7c2371ce146a67be8b4ca34f40fc52c51a58486090415751998b0e45cc0d08fb6a30f2e6c25247e3a05a1eb43f151778a3a14ac0fd516782ba0be28a1c2cb04050f2e7a283cb1e493fb60c88feca23f0f1425392bb00e2116a253c3c5094e04b42958220a23b0a7c888c3c5062d1c0e38287030a56516a331c67500e2198a3f1d0370fc5442e2108ba6a1ef108459749c19efa270286bc3a90fc532c60908cb0a19f0e6c85bc2d301c1427e1bd94d09f430bd47d083608fc707943f190aaa12f161429d91b309a2103c3a487e125ce0faa843d25d205a4702771c46f268534760c58d1d1dc531860f791f48ba7148c63085d29eef0cc42e290868fcf07a43f34d579aae1a7a3f3c37b033e3ddc1d787e6a10f1a7ca718832a08b067c2bc838703de1b1c86083a911b61e943da87b70f7205fc0be833120b61eac81690370fde42741b983991b4a46843708cd919aa014c059869d0c4a435a5e5c7cb1795408e09f8cd4a0430a5c890500984aa456497b82f29f1b06a40f1477b83221dea7c4cdf91b493c5e00494ba9e2742748d94eeba44a3692770c3d927bd3b7e09180c306293b7684e8fba9dab40dc81693949da7193494d4ed183de4f22172c66d05c93b061df83e29d7b034c6df4ead86be447c17b476f8ede381274ec3b5230d3a3e1df83e09d0f0ae490e4e4f8c723b4a724c4eb1355390e9858e3d9f3e38123a3c399072e18943a385d29c7715742b284a09c670ba484b4e0583de4ee2701c19f19d909669e5883e812f0e3c12c80969b9f1914a3e4097812e0aba6d1c31d27493626299937a9ad308cc73844c5898a01c266ed02d206e080c37080c724393296275938498e30c6c1c08ef898d713ac91841b582fe06d25e8c11f24a12e6e0759142972f37cca3181c4972b0e0c7bd4b93891e0be2593c229201124c63cd87b08fb30ec41bd85350fb11e661bd89308b831b2413e87990b8124c61d8853507a224c4a434ae589b6371a534c4d31b8d1f663ec83d51263151c8674867a13e44c2416c107033a162429c84d1081e3b447c447f18762525a3f3d023276d1f66821837b20411a9e0f786c70ec9190e90589708c13135499e46018c1e4b2c0b4439588f632b2172c12109d2130441685672855010602092c8807700ec11590b68593312418740a984560e448f1403b80760e84054927f0482194417b82c922221bac2f3814f0c1e42342be92aa859300ec1d080a924fe1944375834f194d00ee1cf803a80cb2ed4538925315b100ee172803b00ca010c930826107160fa40ae81590d0e0e2c13ccc6b264506be1c582bc80cb09e403282e5007606bc8fd83950c121a1c1648601101918260ae8e32872b02a413c80651d1e0b9401d81af072a337432486392666031c8fd82c91ad2182426384f109d205740a891d107d20f947018e9d06ee0e9c2e38431067e190a304c2e5007606bc1ca80a919ba19248fd8687194a31343508c7085930564719428784fe0a02032c0a905ca47ec01d81af072a4ccc66e864904f20a1c1e48131059235b414b86a71d0e01940ae8e3480cb20dc3438309102646240328eaf08aa1822353c2971fd62022164d3330792) (ReplayFast.packedGroup 6 0x7bc2bc809d16b64494308883b107a34cc3d590370d320e64370907b1ba20ae431c87452622358c341434781ea00dc1be819507521b1c2bc90c10f6a1edc3dc87ab205a40dc20a87ef1c9e44941a387a316b50de601b837d16d215e40a389ef16d6240c47f80f5169207bc36383a9079e1ed43db853f032a416c3d5903703ca0e648d086e10662189434c869d20f642fc5af855b0cde44dc5b28cdd0a2633ac1b985f310550db604e91aa829703cc277819323fd051e8378037169200dc07a8147229e2da20a3c3a906fa07bc2bc948d0f82421c3da87b701aa1eac81690370e2500de01b836d006e03d41be83b1212a40f4361914f17fd00de07a803706f2051c8b4814b2256208440287ef100614cc254937b143a1a6476a890b142d052e410880b0f7e368a0a3c821100640b41078573028e052c4b6822523b2440c685414b940225342548f98828f2084405873b0f7e200c8168573034e052c18e93b9277a134c26d83d703ce0e9c1bb8223020604b40a3854118490de601b80f5096e1ce48b4912b090228d403883c514720de450d473981ea00dc25b916901a60b1c39c83c9074a0e3c1be883e8e7319bc163837d063a034c1e281a70b1e14fc39c856904460494094863326ae0c4239cc3c9074a14fc1e284812256163c8308de907ae0ea439c483f832a14fc2408071078a44ac0d3858f1bba07847c28f1920c200e48f14747a3b207dc08f8225034e413c89e8f9b0a36322225bc4b7147626cc8ec855f136e3ff225bd14f063a034c61e857918c2300201bc0f5006e1d1c8b48747078a12048958821100a1fbc40190370fb640b440087e10ae614cc0d3837d09524dec35f86990b8a20fc50c888110fa2874773869b07ea14fc0ca91db20f6088c50b8103099644cc25b863b1a9120fe2408821100a1fbc299937b0d3212a42b981a70a7e06546e8907b07ea4bbc7b98bf116fe1ffc9fb806b217a2fa23a3c83f0d3214fc0ca91fd0e8e25b241fc821100a1fbc6c44747a0f61424a12840387ea3dca01bd0d101ea120403883c5225600dc50d8a3506f245a451c4379875252340ca853f0af222340d387b50f6e1eac3f0903703ca416419686991dce45fc85f907b0abe28c411191f10206100c5e28a2c806f45a407a83c5079200dc5da83a506fa0ea4a468f1f0f6a1edc3dc838f0f5640b481b87ef0e8d00de07a8037291a0de231fd1c51ba10de61e284812256069c4b18bf906fa0de45c1866f0c7e2fcc06a84cd071e01c40d3853f032a1ffc7f693f7011a13cc42893431bc518fe3298ca517d6134420785370a7e06543ff857b20f601ac282869907ea4dec7d78436806f03d41e2848122561ed43db87b90f5640b481b87ef0fa61ce40f7929706fa1d1c1c7825504e20ea486b8ea7186e30c433786531e5a3294795863f184e188429b84d1081e389401b84368f77194c8a8474783de4a5c07a8747075207bc94b87128e8f2e9c3a38c308e731ee43e987ef034e2fe41be81950e722e0c3ff93f700d62fac29b84d1081e1aec21b869907ea374239cc7bb0e721ee43f787b7205a0c7c8928beb25aa2fcc41f9301252d434607a8c01136e26cc5ec81a7222a28ec112904f23b2047c0fb90d102c2031c07994250aee421a88ac0f5229e07bca4687b7205a4a5c81b87b50f560ea43898c3c828f034c0a381fca0c303f42bd930e9a070ce48bf49c189522ee24b6c4a9143d242e2bd90be914309544b6483f94362fe488a8bf28e8f14fc0ca92d520f6309c34c91ea8e2707bc2bc86c70e8d12c6277864f0d0503d607a83c9096208c4389816325411c4e1e484b1046203d40b18a5c896312c41b68a89246612c648584b124ba0f1407a811f1efe208440287ef100640b410785730a6620fc1e484a926f6229453288a10d3245a43378ca9151644440618ed504d609b454291fb09de2e6c2bd87070e261282258c0f5107e0f245578a890752047c1e291690cde32a455683a51e860ae406185791a06340470d913709621eba485c83f14f612a453840f592160db441f8a7b1396034c18e837d211e151c07a490b92164184410880110163ee43df89c1107e0df47be8d2914ad418641f8a7b1396418452e490b879208dc48585330ae620844018805205a1fbc92e83c52539242e41f8aaf14f6272c8b4831d01a62ab42bc8c61151120fe932882110161efc41f890aa4cb242c54481ef0d9a33441d6909510be0e1481687ad206e29ac1cc82550572393c55683a324fd242e837890b24ca4a7c950c4a914b14a7e8b4925ca4cb242c557916914b9431607993ce896312c4553490ba4ba499494f882110161efc95090c5104220143f78803205a15cc29989a9074e0f241d4937b11421a6408f866f19523dfc48582c123f646b48f18706a53f499452e8aad151207bc363948d07521ed43d58399057232a2932c2c724ca208440587bf253e4a86a468a58a53f15cc41083c5100a1fbc401902d0a660f2411b929d8cde3b94485911ea50b065c93ac57b27e5242e1e283c926f61a640cb91fb12161c1a932c9cb155a2a242bc81ef0d8e52341d487b50f6e1eac8169037252e1d1e8558da523421b84016869d0e8d497654684a9155d418618e90608f830c743e0524fa78a05a2922c37d2589251e1d8883f033e251a7d8c3d11f6250da3aec4cb0eb919862f986609997)) (q (ReplayFast.packedGroup 6 0x23c44f089011c4204e409a8e711b2e37cc01c80f90026006405d894b15fa08dc18f81d3039a341c569494b844e0efc05183e305420c3a4a3ccf51db525061828680927b24f41d483b115e924f657483b716012476a2b8f56920b520c58e4901958224043d48afc90a7050c09e814510a5240648088fe92073d5c1458eb892032bc474e8ac091ff2c745608bc315e123c65718b0f13c203f406b8df291b72bc4435cbc316390eae4358c1107562fda435c3b307722f7a429ce211f4e37ca41fc3011e8920ae7e68ccc8fcf0d541a993f88f83034c7c447bb82c62d023d1d28b1d7e128a3cfc03713da03545a847979cae36dc16a8e348e7300e45df4713a07e2d52372c3831bcd1abe13e8e8c8c1b0eec28945c1806e034c06d8a228acb03ac36581a503522e6a0c6c193031914361da850c85930b0416483148a534a5c5e745139e4a143695e8f44896f0eec28644a98c2234ca132c2651db5105620a89f900f6288220ac07700ea2e221e7c0c71d0d0cc69008d8a83db0efc949812d25c903d62bc903081b30ebc8484037a0de00dc0f680f501b2240401b81ed041f1aac036c6cf22d64c1c28e86b10d5e414201bc20f006e0e1c41088050fde200c0d883c901b208c4036853b066239dc1d28ed519362b1c01b80d91042201484e87ef1002160c25491e508c214f49184331841e036403684a91665083e06c8b69120623fc01b9045169107b60f68037070e413406c8d2a83db00dc06c894b16d5036606c916903da208440587bf100a42743f78803205a20042b9858301b201b401b83870952534c2e08cd5177205ec0358fe707ae2fbc18e8461143e153c08f93c904063934a1241ed81b245a436c8037070e067c1e794830752523446d8fb10f6a1ee40bd905b0fde42747f3836f06e6348466a8c29066220243068d5681b303640f680d902e2105401b8387104201b41e483a51a2a201484e87ef100640b482683a7100215cc2c181b1095240a43cc846107d61a645f7840d041e47ec7fa441580da00dc4e094830b81096e6ee8ef905aa3a9206cc41501b219bc01b838703620f2425b83a911b63ec40bd869904b512de1e48037036219bc28984b717fd144e1e2851d0a3e530438344b78af225944b1866f079200dc0d883c506f20e1c25b90a90a5606b4383855d0d821594a6387b90eae214c69493950dc2286c5f9863909de461a25bc579078a00dc1c381b10792157c0f38569298e1c1c3dc875710a647ec1eb82030d324f4220ac06d006e2ed449e8941208a001a06cc03701b20f3e4a38c00868f181c66c420f806e0e1c410880b0f7e0f5c18e820f100a42743f78803205a20042c185290a3e1e64a63857b284a3b549e48a3d1756153c4bc8461185509961398eb880db01b4254834704c90de60d581f721510996132806c868f1b6403680370a760e1c0cf948d07523ec43da87b920b61fbc84e836f06e653ac7bb8cd484cb00dc29d8387033e52341d487b50f72416c3f7909d06e608fca758cd504c60a14303806b031e00dc48e9045174d063e12a82b281b300dca418c3d136226d4822406d81b201b401b818f10422014893923c831f00dc3f380d900da45a45a4406d81b20b1c01b853b070e067c3f3818f1042534c8148801100a202c0be817f20b61fbc84e87bf047e53ac66a860700d607b447883d7204201b487b41ed806e06c4814869929a605ec1e4866f04b5063e01b87e7033e2ffc4b1896516920f140f6803703620f141e4866f04b605ec0cb818f0dca47bc0f3831504460b048d6425b878a096c854851f0a5621ac283425b8abe15a4941850683db00dc2bc853b070e1a6435286ad26f64ad4331883d0c7240b481b86df0aaa1b041018707018e2dd416191f481b3036401b81b1079207b441090290b82200440286991f7248f42be83a7298e147c8d490a907461c2a0f6c03718020ec491e83a310c2410c3608651204d036616380370a760e1c0cf80d91042534c81485c110022014405817d02fe416c3f7909d0f7e08fc6908cd50c0e01ac4b583d720422e1c036c2550566098c1b88c630f3e1e5c0368fd081b300dc5ff9491180101b64108803205a15cc01b813f00da07b4101403781b212a401b825b01b203d6410880b0f7e0df489383d0806f036441088011f7200dc9138f7d04ca03d406c8821100a1fbc4019037205a14cc01b8b3326f64e5418cc69912162d12132c0f5063203642998821100a1fbc132838f04aa47cc30394ea8633036441088011f723df4132825b01b2208440287ef10061f6c2b9803701ea2c8c1078b330a6644948908b430c0e19bc87e87bb09e2027422a8b47168a1a0c1fa84cb2301099606c84a901b220844008fb91efa00dc1e4823301ea27ac13293cd1645099697780d884b70df401b80d91042202c3df8d2b07a107ee0a7860e8297198c18a40d9a0de036401b92331691051e12d861b0bd5036607a914f20de051c01b80f507922dac4f78b6906fa0de45a481ef0d8e0ea429f819501b22cb41c781fb03321e94860832d0f6a1edc3d5902d206e3e8486591a081b300dc4828901120623fc07a8319167619bc1e78347033206940a58b5f0d8e0df41d481ef0f4a0cbc1988579210e430406680d90f6a1edc82d87ab206e0dcc1cc91a10dc2099c1328625233d0f3e07a803706fa065429f83a90d8e) (q (ReplayFast.packedGroup 6 0xa249af84bb8ee61cbc4b58e21067f055c738423d9e1e06046f98f59047a3d4c429847b13b908f611e8d971e1e06046f98f59067e0be49ad8f4b1c4a344a19fc23d1b2e06046f98f591e1e0b644ea8adf026a11fc4da8e211e9613cc98884ba847b06046f98f591e1e0b64012813f129627744ea8f5308fe270417b8f4b084a110c7ab85c3052e0f7476d82ff0d0106060c08a3503024d0c01c8f0f1eb223c407e80f9017602f4179833f0cc23d4c42989dd099642d44ef41819eb23c3c4788d970b3e20bc77a8df7008638c45168131047a403413e82931db63c941a7833b069a3d743758f1d1c5e05bc01390311c42014423c80b50f0a3f2c3cd87410e1a1e2c631818111c65224193503186161a12806cf591e1e365c2cf882f1dea37dc0218e31145a3d4c0988fb51c421a141858edb00a63e6c19284250f1e1e2c3918fcb00fe000c2914e3181f202bc05b8e210272014423c87871f961cd43c5810d040e0c9c1e48d688b3f365c7878f591d7200a414482d70b621dcc3e587251c6228b4787859f084a2cb66918b2c9c63365c7ac8f0f1d720b5c14485b10eea1fe43b987250f9600a407e82f3017603e40228f4b190a3d4c7188f5b0cf63d5ca2b8d671a4636da805c30b1c4138c66cb82d7051216c43b6878d0ed63f7c7184be997d23b6a7b6c5c90be2359c40a88171fbe1db413480011ed93fd666680031ed92dfe1738ef5058e4c447a58b7f1fa319dc7ad4b7f9fa210947fa827316fd3fd693988590eda13648064fd180723f341388273014e017c76d4fcda4e61dac7ef8fcb28ba402c76d8e21054a34327e3ceb91e1e00e40ad8fcd243e3f1a7e6c15b05ce3f1e77a8e771f5f19f47ab85c905163ebc212844518de3d2c40b876d24e53ebe33e8f57051613cca7284ab1e963e049d592729e5b365c7a594570056171c69192b118dd3a1e75c85c91b2e0144787828900523d2ca2b8d2318a61c7c39386bd1fbe1fe46d98c6f1aef3b6c17f8f5a9ac7109414480290cee18747ad833705ce3bd49ac8325000a4de2683c76b000a0b9c7e58d62973b17241448e8692073ae42e48d971e1e0a2401486791eb62d947a5945718de205440b881b1fbe1db439282391a461af47968e20806b0fdc01a8e2e8cc309c401c8d1902b64e5c77a86611eae09fc14a8edb1e4a017c225c1cb014e112c9ab46618c4a056c2268c4509e6343402f867b0956388476d8f5b08f2466c330433f81f61a247a98f5926220aac7a584750d0a27ec2698671173903ee78780391eb2056c9ad8f4b0b9a4e5c77a8df71206109422680fb1eae388423c833f0f0a3f2c76d88190f16017c7388c6f064635dc7ad83090795240e0ad8f5909e612ac6838e2127420aac622867b00be240a622c03902b631127d3c47510b13e6e3a28b471e9600ac9a68c8481f73d647ab85c3008602dc0a880fb05be3bd43128f9b1db63e8618586809f3717c430987f928bd3e660a892f29efb010c7da93971de93dde8da93e90cc1311e6238f529e5b46d478cc2fd1db538c68da8edb17d204e4192459f9eb23d4c6428f4b1c621a222cec3250f1e1e2c40c8fcb057e16742cf86129913009439787251912037275fc02512d64e1c6914ea58e4a0374002807e9c973bd405986791eb633343c28fc507f12efe7878df31ea6050c72582c711de31747ab8687177e0c140588e209c9711dc0a180311c9e039c2ce85c70e523d5c7e5946526923bd2712c425136a173472d82d91b161f2c7278e4b026a20947a980b31c42389477a4e4d8162393274ecf5b12da3bd2746cc6705163a1e3ba87f918de39de33c8f5a9c9f00c40a184772432039a726c137177d392e01894a507ed389622683051eae370c7ad4de9852e20643918c6f00fe348c7ad8dc180a636de7258e209b4710946cb813f1b163d642f1824100620fd47a9845508ee039c39687291f8a3f2c1fb859d0ba23d749a48ef50c5a0b8432b861512761aa26c5c03105b211fc72d8fc701cd013e6f98f0f027e00c475c9335051208e46298773000a013a6c4c3051eb5358e6668ef499a702c46d9805519a5060e0aa80a682db08ec1f68531084e1fb402b816d030534860188ac71a421cb43948fc51f96358c7ab85c708560fda6b1c67728ca3d6c6abcef5016633325c4ceb90472319c5c44d49999a3d6a690c143158e039a689cf590b9a3c3c16c803109e6341c7108ff70e62209c6e086711eb5341e01e805b09760aac0534ceb82be39c266ecf53004a04fc16c85cd08fe039c39687311f8a209ca138dc11eae326e33d8f5a991300146504c6187663d12612c297027e314477a80250862171c63783dd10363b6c392944117d30bf47104bbf885611dc2e3936a971309cc7ab8b7f8bca3b6a5b2c5e123a12d1e219842d1eae38c47a54b2d9c42053c7384ac788f611dc7ac94e51e9528d60ac8e70945b057473849c1818e3d6417c847f120926d623d847f1ea626c62228f4a929711ec4a5496d860a38824b5c0b1026603724a5c14113b924163a28f4a92073d6c76d86211a2517d621284f280b317d402c826892030f14337870291e323c457889011ce208a41128afd149e486c48248f195e224044f08f0f10a63d4c4788e7104323d14094812d09e6240c1d48afc92072784787822707c6293c481932315a5240e03a8d97089a35dc48148f19e1e) (ReplayFast.packedGroup 6 0x277426586870ce2277a06ec119039a05b40c08257084a37cc78781551eae3d4c42982c705c23bd4059859d052a3c941a6833b1c5e3c74016816f01ba3fa40c34257839a37cc0b68f5302aa3d5c08c804f0e8a2b1c7a5842b160507360b681550232013c0c082ed057a095c04f80fc82db05547ab804f023200f40c085e326b63d2c2e3833f1be600c40b68425039a19e41308f5b04e217b430988170f8a0fe20e6c16d084a013c08c935b1e96060419f8df3006205547ab85c7058e0b84725416d809e33ac0c081190bc611a433c8f5b1e1e013c01e8261053a3b6c0aa8f57054e09c419f8df309e612ac0b68c5119a63bd4710912306020f2c4ec416d91e2013c08c803d0302178c2348261053a3b6c153833f1be64d6c7a581551eae3c3c68a8d17026a39c471091bf03620734717816d0dda035c18e912315f105b60188add15be507c065816d100111a60c0804f02320cfc6f982e11dea02cc163935b1e9600c40aa8f570cf23d6c66687870f121cbc3fd80dd1f0204c425584f2867f0bb40ad80fc82ab0464787804f0302317498882c705da3d2c6f9859f1ea62efc2128d2082333c3c02781811d7205547a981191be64cd4017833f1e964c44a728f57084a319c14593650ee61dd47ad872f0ff23fdc6b38db6867f3ae40178853009e11dc07382518e5a18d45c441199e1e05547a988531d72013c0c088f1268600e471082511eae17241458257084a0cfc07e80ff013e0464386433f858e0b9c77a80b5064a1e3c3c588191f96360c30942579ea63d5c027818111e253947a5842b160648fc5824251809e05547a98eb91e1e06044788a3516fe03f20aaceb91e1e013c0c08fc71be60554212844d1eae172474641559d72013c0c08fc71be600bc99a8f0f29ca3d2c5c487730eda19f433c872f0f1a3d5c7ad8ff7051638840aa8faf1dea39c4180832307920f2c11ac1d3046d048601482351fa5013e6cb818111e23c3c02781211be6095c7a9833f08d23d5c22a829707de14f481c84590836094431b84bb0c5a1bb2128c33f084a04fc163825088d3365c02781211be6095c0c08f0f08d2059423587410dda02fc995474184ae3d4c787846b1b2e013c0908df3067e368c8d88f4a88d7365c02781211be63c3c09f802503020b1c17080dd1dea1ca40598fcb199a3f42234cf53067e3c3c09f81810bc6090447889dd10ea11dc2658f4b13be012c22384690c3a19dca0689d304c24814352829305c2156c2358f251ed6141a19fc7451e9611dc2168b0284af095c2788d971e1e013c0908df3027e095c2cf8f57052e06042f1887513a60cfc4ea86ed0c5a195c7f38637069a506219fc13f004a060416382e101ba3bd439480b31f9619e46a442579b2e3c3c0908df30302013c3a28f4b0b3e3d5c33c8c251eb5037616382e101ba02cc77a4121809e3c3c6cb8181105e0bb402182bd1dea4c9c4968e210242095c7a9833f08aa204c20d86370c5318a434346378bc609048ca865689772b7c2658ae0867f19dc14f8f5b1db6189c2578f7684af013c0c082ed145a03f2090c04f03020bb402180ff017a03f46cb88f1145a3d4c5a38b03226e2c12027cf0f1b2e3ae4144825702620484212804f1ea60cfc6f9933519121dcc9b7433f9b2e095c090804f084a3ae478784bb1eae1154022833f058e460c35e433f851200a419f8fd28977013c7a98f0f1d720a240c088f109760b1c35e8c4d220218dc99380bb004201142f790fd0e1b2b3c2658ad0897704c46b18eb8867f1dcc3928b2c809f10940988f0f1d720a240148181067e37cc99a804f1e96110c7ab85c918ce37a43b9872d1d490cfe7878eb9051200a40a88e211a461c7c39087271fbe1db43fc867d1eae17247e98db318de35dc35e412184ae04c46cb8f0f1d720a2419f8f53097637cc99a816502423d5c2198c6719121dca090d3351be604c47878eb905120484128cc890f260c92090c1810bae04c4144802911e21354267842d11ae236456780e715be2c347a5872d0e5e191c32881210c2e444c31a879324422c4455e8e2f04a20cac81d8b1289770cfc7a98d9711e22d1c5818b05247e0cfc7a98d97168e3c3c75c82570262060433b8f5b09761b4e3c086bc897706045b28f4b05122b7411c8d0718a50cfe12b8d971e1e3ae40148181067e37cc99a859f1eae12ec633459f8cfa060219fc13116ca0544710867d1d0e3d5a12bcd971e1e3ae4144818104ae37cc99a813f13aa274c2cf8425009e3d2c19f8f5319121dcc633861d1ead0cfe2128443067d167e47889dd0ade060431c89db09aa14c47a98593100619f432887db206e3d5c4f184312265095e75c8f0f1b2e060447880fd058e095c212859f1ea6214c4ee84cb13be10646b186d28b3f3ae4787867d067f3d5c5ce8fd284af3c3c6cb818104ae3d4c4298b4713b5095e33e89031ead08f62218744830306046f98f5911e23c3c16c833f1ea611ec3428689047a4c447a585cd1c9e133c3388b0c847b06046f98f591e1e0b6419f8f5308f62b7c17c86890bba1a1411e81311b2e0594012830b01ce3b6c396827d1f8a2b3c64282570c3a102c7a5433f847a0cfc6758d96867f131c11e8131030237cc7ac8f0f05b2167c38684251b163d2c2218f57052e0cfc75f8e208e1b06046f98f5919ba24122cfcdf3004a3d6478782d91d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc02b8edb04fe17c40c08ef505be028c153833681470b7c181818680af017c14e8c48806b3d2c7ac8f571e1e345468b8f5b006a3b6c0e8827f047617b431083ed0b8646e46e1842f084e207c4138fdf0fee168c3ca82690cbe1b2419183b100ae2eec37c403582b600f47ac8f0f00be0a7405380a3084a00d40e8c2c710da37da01ac5c32372370c14a88231e4a3f140e8803487f30554041804f05560fe41fd85f70cf651ac25143fb9eb61a147ac8f0f07f237cc041815518ba0b1c155803d009e11bc22683fb1db617cc0c18e21016204d463480e304f61cc47928827069e135c2e58f5c8307016c0c143fb889a017c27780a687f3020c0aa8c5d1e1e013c07985e51db60fe413d8f25069e0d340ec907a87f3020c0aa83f90cf63d4c62e82ab009e03cc4e9867115a2134c56943f982aa020c62e82df05561a140418ba518890d660a1802f2146319a19fcef50303189492f945e82ab3d6478781551ea6013c75c82d70b9e11bc0c08edb04e607c47ad82571c420c1477a86250c82207c4118fcb0c6a148c001877684af04f463483251fc64d3a0f8c27305ae173c26b881f10463f7c31a8b9f00021dda0c0cf591e1e3ae416b85cf009e11bc0c0830b05fe388477a86251f7e11e20c0c68502ab3d647878eb9009e11bc0aa8df303023b6c0e68f57051633e431086251eb60bfc77a4181805e3c3c16b85cf009e11bc13987770ed61dcc3ba8fcb0e5e209c8728180839b179404141819fee135c74e41559eb23c3c75c82d70106013c237848f1e9605547ab828b0c85055675c8f591e1e0b5c06c8edb04e6190a06ec3031e89036602f82a51889020e787804f08de365c06e80d903020b1c0aa8f53028a020c6f986ed039a3d5c14b843303e2388417e86051db507c601280b128824e1c06f41cd9b2e013c78780dd01b2060416381551ea6020c6f980250dda05142378d151a2e181c0e68edb00a609f40f88f5b060a388405880df0e5a1c3c39180590e7a01f20f8c27d00a6013c0418df3004a051423791b50ef21df47ef872b0e4a1e2c06f8ca1065202c42168e211e960c047e182a9079507362f1829f1b99020e0a2846f09360af47a58271005610b40e68f570b8e020c1ee8edb05363c94a4f81b906b238ba0e6c02b04e218c414f8f251db6014c03f87210f8a0fdc2e88f5d06d20d1478e41559cee013c24a8df3091a3d2c61281548303036406e8d971e1e013c23781811ea605140e68df3004a039c39687290e1e1c8c7e581f104ae3d5c14b843319423afc6e0425781b2013c06e8f0f1b2e06040e68df3004a11bc7a9814501ce1cb438787291f9619dc0f8cdf31b2e3c3c7ad91b51db6355c7ad8f0f1b2e3d4c0a282e105fa38840b29403095e282a0e6cd9703023d4c0a2804f08de126c17682bd1e9610b40e6845515b907360158271053e3b6c029807f0e3e1c847ef87c507ee166c1344181809e11bc24684951e9637cc015813f01ce1cb47e2942702ab19f47ab40d981ba365c787804f08de3d640aa8df3004a0b6409f80e70e5a1ca4398872f0e1e1c8c7e588270f26439477a80d90d0a37cc16c8025009e11bc09f80e70e62209c394872d0e1e3f2c8728ef5269e0bfc76d827d187e25b206cc46f05b205b47ad8733027e00941828e2100a202c417f8edb04fa36c403e8321021a067c0f8837b01b105b626b91b51b86173476d8f571e9617f414f8443262505567ac80dd1b2e3c3c0aa82c71bee07347a9816d05fe0c0c76d81811eae20249ba8c5883033d140c08eda82db365c0e68f53028a013c2378f5b0c4205b47e1827104ae3d5c2e1843318de205440d8fdf0fd246d4a398be884af09c40a28631053e3b6c8da8f771fbe12bc3c58e2106520c041e541cd9b2e013c237848f1e9605b47ad82ff06063b6c7a28c991eae0606318836b1e4905b67a585cd1b2e013c237816d1eae0a5ca2b9427276a31ba0b6c02b0b9a013c2378c41053e3b6c8da87790f8a0fea0aacf5902da0554342868901ba365c7878c410c6209c40c393191dea3ed41868e2082ab3c3c6cb816d1ea605147ac80dd009e03cc16f8ef50d0a1a240aa8e2100a211e405a8fb50f0e3f2c13e87350f1619bc76d810d064e27941848c6082ab03746cb8f0f06163b6c13e89d305520c340aa416d9eb203746cb8f0f009e11bc2478f4b0b9a05b40c08f57052e515c6ba942683033c3c7ac81191eb6123c7a5802b008631043188271053e3c9476d805326323bd43128181030e0c347109373295a1c7c6be41879e1e0f2c1f181b2830304c409c8bad1c4105b6027848f1e96173406e8d9708de0b7c77a862502da3d5c3e3942682db03740278f0f1b2e046464d41559e1e0f2c1f189d88233123c7a585cd08de135c40f88231fbe3f2c7e291b5284e3b6c7ab829f18820b7c77a84791096388206ecd971e1e013c2378eb900520a2406e81191be64cd409f80e70e5e1e4c69d41199e1e3ae4144802908de125424d8f531e9605142ea842d10b20fdc35e87cd0e4e348c03f8e2100a63c6206ecd971e1e3ae41448029009e11bc7ac82d70eee1dcc39780dd1bfe37ca06ecf0f1eb23ae416b8d9700520a243bb876d0f1a311c027846f1e1e3d6475c82d71b2e00a414487770ee61f2c24789711e95013e027818111e23c3c08c85e3007a05540b68f5310a6095c06e8261013e) (ReplayFast.packedGroup 6 0x9c411c8eb905560aa46cb8f251f6a04e477a83290f1e1c3c8da8f5b06d6037211cc001006e0b5c2e783230f1e1e3431a870f0ffa4da411c8c3f1b2e3d2c9a7846f26210f761539122867f387c1668e0886573fac8da425781760b7c92541d58a6244120e5c0771ab90636237934e83070754783400380063b6a041c13926e500ae02e900680073c3c7ac80031eae1a2434085f104fe00ac04180fb1be60b6419b82f7060a378471040fb806a03ea041cf0f04fe3d6400080371d720b5c19b82f3060a388402bcfd51b6500ae78780031eae09fc7ac85c30be21a246cb8057010604c49cf84ef0e8a3d2ca2b802a8107000c7ab86890be23c3c13f80571b2e014c2638f590b86345468b8001006e020c6f9813f004a0b644fe83dd065615cc29984290f1e164c391880107d601f2041cf0f1eae09fc7ac85c30be21a24041842509d6184c41787f91dea37dc234408380863c3c7ab827f1eb2170c2f880831c422eb47cc82c705be11bc19f408384fe020c7be40579b2e3d642e18f0f000200dc75c82d700523f4c19b916d0eea0be409c87f91c42184c332945680073c3c7ac8001006e072c0ec80031b2e015c2fb867b28d63d4c7a5847504ae38841f68f591e1e076433d8f530bee51ac7a5818307ee00f4120833700024b0c0c6838d07d20f8c891859d05ed063633d8f531eb217dca358f4b08ea00dc48b818d1715060e19b8f591d720be47d384251a19015e7ac8f0f03b20cdc00080370d0a3d6c22694771c42060c686803d05f1000e0ec833700a609447ad867b1ea60514195878f0f1618d43918fcb0b623ae41fb842500ae01fc6f9800305be148c77a41d9858e0b6416b8df318823ae20e5cf0f04e609f413d8eb91b2e3c941a6803d0bba0d3c0e5911b28d6187c227850883973464226861f19d607640e59276805700ac1ee459f9faa20222cec0b700b634349a1821909be04ba2cdc2c701ed07fe2af81fe89af157441a44c58abe47da255c1a7044508d611a8e7088d712247ff40e78b720fcc33180e688d31894a2f444b88963d242198d8e889710ac2168d9284f30a7414d827883ab04ec70641c783aa071c296442f86761a5a1fcce2715fd0c961fc8324884f163ca62440ba35a088a1fdc38315310fe60a2813f1bd90fde2fb85dd0c3d037e06f8d91027a35421e5c739056d0d662108ad4864b35140a18da084a33f548da41d183a2364c1498f2283a30a5c14a8d86839b0b5c7aa418780be00e40ad844a82ab05546b682971d69055614582891b25039e1f884c481c7109420540df828a04e470e40af829e0fa2041c46f091e32647a54057884a3f143918e5b19423d2c2218f52809f17b46cb846f09363d2ca2b85c71ad6509a017c5e51b2d0006027846f1e1e020c02b80af1ea600bc06f803d0bc6039c7ab80e3058e0984138829d054e3b6c0008f4b093637cc3768143060a38846d98fdf0f160ca418183ca800317c42e3842b0001038e78780af1ea6039c7ab80df005e015c041804f08de05546f98143030e3bd405980e30e5e1e4c192827104fe3b6c02f8c48830f178c01e82e1060a0984710829d128d0556237849b057a3d2c138829d0b8e10ac76d85f10003184c40a88171fbe1f14134800107ed037e01780af1ea6015c0278eb901ce3d5c06f93350d7a0bfc182849b1db638847a5842b2091037e75c8f0f01ce3d5c14580af1ea6015c027846f01bd039e02b8677005f02bc02b8083005e0b1c0728c5d0d0d03963699334805f02bc7ad802f0d0e02bc7a9805701063c3c027846f28ca317477a82ed0c4e37cc9a48143016607443c3402f815e3d4c02b8f0f009e11bc75c802f1eae0a2c06fc3591be6126c64f8f4a805f3ae40578f531e1e3d6c0178e21027a0734a348eda805f02bc7a98f0f1eb6015c041804f08de073476d8273005e37cc24d80df1e963bd442c84251f9900be01781431bca039a06fc2e7066e0c041568186815f015c0418f0f009e11bc24684951e9637cc0188155007a178c05782c70dda31741308f57053a3b6c0728f5b060a3884058813501be36ca072c08302aa015c2f1803d015e0b1c130829d1db609c402784951be612347a580311e1e11bc0728e21016204d469e80dfa726037a072c08302aa015c2f1803d015e0b1c13082a71e4a0a7476d804f092a3c3c376830106d63d12057c0571cee015c0aa85e3010600f402784951be612347a580311e1e11bc0728ef50c5a0b841308271054e061c1628301015e388409a935281cb02cc41580e482ab015c02784951be612347a580831e1e4cd412883f91eb6015c0278495266a37cc2468f4b00623c3c2378ff701ca3884059815487f3015c0278495266a3ae46f9848d1e9600c40418f0f08de2e243b587731fbe1cbc7fb80e51c4200140598ef505fa3b6c1398b9e87db054c73841d18e5e038a0aac3051de9015e1fc80570d11028e4898e2080af3d641fc8f570b863c3c0aa8083009e11bc01a8df305b2028c7ad80571db609fc2f881811dea0c146d68e2081473d64027808302aa0fe401a8df301463c3c16c8f5708de18842f68dc3103e20944138fdf1f961fdc397879503a23b6c13f8db328ba197c1918e211dea0ec441f41d1807a013c237805f053a060c0538e21026202c407140a381063c3c71289b0806b3d647ab846f091e00d40e885c31e1e)) (q (ReplayFast.packedGroup 6 0x2d61388f0f009e365c00080370006388409c81811eae04047ad86871e5a123419480b50f1e18d439181bb1d7200a46338d231be607462128b64837718b42f0848d05360b843a283e907c6195c8a784f1077e08ba080ce211e1e04e4080818184e2000c33b81811eb506ae0ce85351ab5036678780031dea036462882bd1be506367878297000200dc17e830706520f8c3c7829b0c6a3ae435e8fd2816b3c3c00080371dea036405a8b2b05360b1c37692e307d104067878f57052e000401b82ff04f21af475c81011fa5061e02782a3060e0f8a0c0c29f05460f8c17d80d99e1e000401b8ef50d7a279a027cedb1b2e000401b80031e1e09f40c08f5701b23d6c34391b504a23f7c163878b065204fc6f98e71009e4b8a06ccedb1b2e3c3c0c08f570be209f40298001006e000c33c8f53028a0a0471080d9030d060613e8001006e000c33b867d1eb606047a941879fde09a206cc3050d7a0364376407f8006328403f8df300520af475c4183858e365c6f9933528823f0ca2b4181828a0caa0b9c12d09e505b618383e482a3112c0a8406780ce204a08cc11911b905561c18a9482a33d346c884311e8d05361658dec823300dc4be410d835641f207dc3f107e612fa06fc0132499036691782bc810709ec13f8f22806b0c946bf8dd502823c1a017d1712321000e001803505fe00bc0018083053e1a02041c003006a0bfc001802f006a3d647878f5b000200dc340868505fa07642f28e211b2e04e4193878f0f1a1c3c3fe816d08de20bc11e9148805f00d400182ff1eb23c3c01782711d720b5c000803700061a041528d971ff616c2017ceb91eb23c3c16b8035000600bc19b82f91eb23c3c2e782d705fe000401b8082805f00bc75c40af889a45ea041c6810d0a0bf471f80d91c423d2c6cb81391d5500be0178f0e806b000c057803504e201cc14e829b1b2e0f8c04183071c4101ce01a8271015e3d6477a8001006e000c75c82d10b9e3c3c06e80731eb50376191878f0f1618d47e58ff480e701cc150830907c501ce1388d970106402a01acdf71e1e03740578ef5000200dc7ac800301be0bdc01a82f71e1e1a04342807301b23c941f18d97060e0a4c0418e2081bf3c3c7ac8625000200dc7e18f4b0b9a037c1858e2108f216043c48fcb1be6209c3c58641064e11bc09880fc81bf3f0c7a58f590d0231042c08df281bb3d6477a80031d720b4478782f3066e00be144828b005d02be00180dd04e202bc14f829d1b2e020c7d08e2081bb3bd400080371eb2000c0578f0f1bee06cc17b80dd006b0c2c71084791f961e2c1918327027204f46cb8f530cf600d433040dd815e000401b8df703660bdc77a800301ba3c94039cf5b05ee37dc7878f591a321a0434285fd0bba061c6cb8c2d023201cc78b402f805e3d5a06ecf5b00863c3c7ac80030d021a1406c8d97052604647da8a2d25f23882057c001006e3bd47ac8eb905a20bcc0d940a383a23c2477c82991afd01f60aa8e991afe0a44784405781be060c6bf40558012004c07b4003800609c40008f591db600dc03e8f0f014602bc6f982d900aa3d5c02b8e2101ba0f740f840559eb23c3c6f9827100aa388406e82a9224503767ac8f0f1be60b6400080370a323ae202ac2d90476000401b8d151a2e09c402a813501623fc43c7878b0c6a1c3c391873326be30fc02c810d1d7216840f481a105560aa46cb8f25004a0d041b48709037606e40b98718815f3c3c00080371db609c40578f5701ba388407d815104ae05340c641519eae3b6c1388eb905660ac40a6803907223db421291be81f709c476d8f0f1eae037471082c7122648ba06ec001006e0a0402b8139027a0b1c6cb886d1ea502be7ac8f0f04e2037471080af1d720fac6cb82ad224502be12b82a9015d028e7878001006e3d6400182711dea37dc31280a31be63f6467140a39bee3bd47878001006e3b6c7ac800304e2028c7ab85f10b86054402b81811b2e3b8c71040a381460bcc76d8f0f1bee01f40008037000609c415582a91b2e0f8c04182511c420c347ad40a39bee3c3c00080371db6000c13880fb1eae054402b80a31b2d03ee6fb8ef51e1e3b6c7ac80030c4a000401b8271064603743c7878b0f1a388431a870f1f961ff448980b7057e365c00285b104d23ae49a7804308de03fa03ec001006e3b6c7ac807d1eae3c3c07d8df305b236b40d98e2112820bda0f8cdad1c42000401b818d8472365a07dc07d000609c40c681f101f61a220f8c18d00fa3d5c7ac8f0f000200dc76d800304e23ae415882d700ae38840a68234831b01f47ab8f0f000200dc76d800304e2365c159815104ae04c414089411c4105467878001006e37dc2cf40839e1e000401b8f591dea37dc312808280fb000401b8f59000609c478781511be60b640d982f90556365c09f807d0f1e0c8203ec001006e3c3c76d8f5902a237cc16c800304e206cc17c82ab1b2e09447ad8025027e014c17b872300fa06c433d8e711de608da0a8c0031db607c41558d971eb23c3c06e8e2104e218740c68257060a0544342418d80a63c3c00080371eb237dc12883231eb61e3c3c6867b0e1e1ff47a98269028a06347cd41f19eb23b6c78780dd1c42000401b82711d720b5c0d982f307d6365c9a1846f060a07c47ad43eb85ae000401b823984a2362206ec001006e) (q (ReplayFast.packedGroup 6 0xf720d1c0db08de18f435381a309b215420d1c39d01fa36fc4b1896507b9051e7cf8ed0819f0e740a380070af2033c53d8a7714e2270c44d889d10421b1c87d880110061a64816903706ae15ec6d290ab0dc229d4063817b0c72136c83d850b27f614742028a79097233241e18a56819f0e740a380070af2033c5068a09140621ec43c884f21f61b1c4018699205a40dc83c857b1b4a42ac3708a07018e05ec31c88070a164fec19b83f5080a282c1c590bd199206e41ed8e6a819f0e740a38007019e068c770839d089601c41fb8247048a398c49341a3873a068c4278803205a0d5c1ed832b25ea2eba195d0fb21561a640bd83ec83470e7449f8943089e0e744a1893f07b9033e1ce8147000e15e449c8935179e2ec429d930b0b0607bc87d86c71002200c40286990d3a1a6c81690371b4a42ac37080c9019e05ec0be8639065632ac31186410346208a195cbcf126e24ec1ed8cc906562f1c812880728590cae29e8400828f051c19589c9139a272c43989c510e21b1c0f78579261643ec40088030d3215ec3d5902d206e369485586e102f60b4c2858399080a0e9c664432b828e052419585730a660dfc22d8a8b1c0a40b440185931052134c54e91a31551116e2b9930b100640b470289491ca229621bfc32b0ae60f6c117844b06ae0dfc5458a9d1d1638121bfc5732616200440187e1205a38149dc8a83150e154c21e84b302060dfa195caad06562a240698da50eae1f4c1e088b1116a112c6648aa718d62a6c03c8a6b07d70e2c65c432b955a22c445a8a8901a60f6c6d28357089633243ab8a9b154e192c3e9807914d6186c94d414995b62a845428e431545051e0a4832b07d6116c1ab8ee1028d116e1f5888d111e113e1e083f78af60e742c68cc90c961ab420285030a1614741a487a30e0a19ec74043eb87b60d5c1f581478ae6112c03883f710fe2854664864b100e27dc3568405028d0fde29a8573089601c40f783f7112228dc5178cc9099e164c401902d040205ec226c57b27810fde2b9844b00e24c2c87d86c710061a6481690370af6369485586e102f60b6c169850b1d2a101466443eb87b6112c038839d0b1a2234664864b0af61ab420285030a1614741a987a30e0a19ec2f5432b95b628cc4458889142e28c498581ef0d8e200440187ab205a40dc6d290ab0dc205ec16993050731052619583eb089e15cc069835707ee136c41480771b8e200c402880b205a1f4c84e873b040605242aa81e90206322c2bd8b4b036e41da1fbc3f7089a265c27089aa87ef15cc9858803205a25247028b4307860fda227c3db06ae112c1fb844d10523c4c402444d97da29a4611444b8cda3a0c90743f78ae6034c9858803205a4ee40fe855502f641dc34c83eda1ba41ea1f5c39d01fa3af4195822f07d62fd44d089a31b8e134c61784db2176307a1f5c5732616200c8168e0512b6257c0df432b87d60cac1f689ad135e112c61383f70af64d043568405186e140c416908916d1112e4d68e4887db0d5c1f6844b12ca258c1fb857b26821ab42028bf90a0620b48448b488897034c1ab83ed1d2236921f6c0d3132a264c5f581ef1b4a1d4c7dc83ed07ef0f0466443ed8af64d0435684051842140c948908916b50cae117832b135a26bc0df432b845e15e41ab83ed065625944b181be87db26544c981be87d7034c1ce80fd1b7e267c4ce83dd837e08ba1c8c8210ae638f21bfc6590e050cae7488e04864b379c78082d91e790c8e8dd8be086431b1c0f787b2861b0dfc9b1430b9aaa352a164c6c30d9a2bca15dc58903423edc8dd42b183e62ba2154c7ef29d50a9601b832085332c5c01b8c1485272d5c01b8ac2852334ac15d428ba44a252205ac037016909ee5b78c1084f31b341cc405f80be0c5a134c18b02f109462a384b6847b4724164802084774b349274239806e2ada11aca13006e275a0f8c9ed006e27420eccb4f006e2aea0e8ca21006e276a0ddc58711f9058e0b18a5a831b07a45a04187876e2a020c1ca8b0772297a0c0d2251c0905b66fc8e04821f2a441ab8a8e82034aec22d40dd832a480a06cc037079232cc84a8aec816b2c2c84a8aea80a300dc4f2909513ad013e3d6903721fe0e6201ac13d028634fa014c1411b4d000e1c08a668003013c6cb8001006e000c78780b500520a2414b8eb91eae0af42fe86770cfa37cc7ad8f53006a014471082fd1dea1bb43138783269101462f1803700a202c4257810f0e6e1ccc3f5878b064e036c26e807f884a187a014c0b51e1e013c6cb8001006e000c0148e2106163d6c03f8131027e05146f98f53092a0af407e867d1d720b1c1738f570b92037477a407f82da0c2c7ad86ef0d0e055c17e800113fa15cc263859710061f6c8168f0f00063bd46288df30406125415e80fd0aa645344fd4029816a3c3c6cb8001006e000c09c81011eb60364194878f0f1618d4391873300fe3d5c79690a103023ae40148fd31a4607440c1418185c23f0a03fc0510006175c33e8f53095e01fc0878425085a02c47a58df309364742080c13900a2000401b80030cf219dc7a98f57086601fc3928793065102d67878d97000200dc0018271016a04047ad8181026204fc0a28df31ea6125433280fd0cfa3d2c16382e705da3d5c2e38ef501ba3ae20c0c04f016a365c0c3818d1ead040605a830b009d) (ReplayFast.packedGroup 6 0xfd40de8bde819714cc9d68803206e1f6c40087e10f560f14026894d0902069c2b880cf0a5206cc3639059089e1a6434d869d0c72087c46889d9119a2bec29f8195217e3744269907b0aba157c1fa8af90e02088c9c8863b08e6040c97e80d1019612d40d68411082607d4859421f8ae240dc82c86990d8e40b41e281ef215636940bd80c70a7e374472091db0e0206b6129848100e2069c1e28ccf02f247c412e840905ea0b0c986414b878a06b2026c0cf0a5206cc2b88533275a087c4008803100a047c82d87ab205a40dc3f7909d057e1b1c82c844f0d3218e4067852903660f1408f91c906f2052c523819f19aa336421a806b0c0e05ec11e8af70e9e2b2c12a82b719520ce417190830099052e36391c903de42ac6d2817b018e333c841814b05ea0d84160837707261afc303804d00d64b2c66a88a8809b0134191414ba392097c16e814a8647095415982f504d60bfc160920700410136008825d009a0bd41b0840905860e4c2df826d05650afe10386f515023de41c1819f19aa336421a869900d6181c0bd823d17ba1d3c5bd818f04c60dcc1b883bd1262318a10fd30b100a1fbc11b821f150225445098f79223e4bd434c819708ea2f7210fd30b100640dc2b890590d32087c4678a4713b2447c97a819708ea2bda10fc5710d8e113c31c930b100640dc82c8699100a42743f7902d10021eac29981ef0402080c0bd80c704a6447c10f89c7192a49d4548421f99b23354303821e84a7090412282f4843f01ac2538071223e097423a804d082a10241598ccf05ea09b48419012835b087c11085690a561c02066c0cf0a5206cc5f18afd0af200b454a898112fa0f141bc81850d32033408f8ec902f606b412a866f1952444417182c3058209ac13692cb242508f61e2853d0a0e15742af866f244506b654a819f13020de45c6874f180e14f423a8507047a157c0d690a8819b2a5457e897d078a289c11b911f094e065c0668c12830b47e48d040cd88ea301c8d990970e96040c816821f0442147c8ed402d830a00b401b8ab727b203320c2c02d2732033601b87a9158100b62d881b10b4615c42c18529019e06cc191813126162004401902d06da2ae45a090fb1b4a42ac363869d097e00b42278b510c760334239832109ee061439f87431f961dc43c882bf04a60c9c66182dd195d0db606783230b4616c482a8ae903d24c2c4008fb9231a0e9c401902d0ae208040bd88050fde14cc29f8e410e02149c8bb8421224a44841b68bdc8b63168c29480cf03660c8c10482311572296c5a0930b1002200c40287e1205a42746d280c719aa01ac0b581610206048c5a990c509e22d445e28b4e8b470c8c0988529019e2d545f18afd04121b1c2bc81b123760ed43b08b29205a1eb481b80e11b4a42ac0f286e1019a00b42e94323819e168c985880110063ee481685b10b722d045098ae9034207a498f9217252e040c191923517bd16e69858803206e40b44008fb90ae241648dd8ab9097e1e7c6d245b1819e168c9858805213a200c81688011f7215c42d88a811682284c574919319aa07a487c45b1a616201484e8803205a415455c89ed14b636948d9879f06ae07622d1c0cf16aa2f8c57e8a2703d2168c4ab91bb0d321d8481681950a7e4a5c83d8c0c8b47033c2948afd0af22f8c36381e9144e25ec4bf8a9502aa255c1da91bb16521a6c3b08763205a40dc3f787a7252e1b8466c91790c4a17c438a43978a92151c1cb45a1806e4e645614397870e0f5c3dc909d0f6a1eac01b83a910c63fe49228cd5072e009c2e294d88b3f1b1c8dd83b516521d8415c8e328b3b13c49694597a616200c3ed85710c7a035c26c8d27089d160676a90688a53033c9f2436d8c0e0db2226c1950899082610382088a3341dc25f8b388a1739ac7308855052a39ea281c95723761a643b0902d217e15ec29444f3943a034c59844dd8a824adc04e8fa51a362e6a25fc699121512e62bc8d6f2615033e06784b3a23210042ae8cb687d71a6494240cf87d6033c259446980ee11a2259c66f07821004772880f117511e60cb84758a7a1bea234c4db036d0fae06783eb08b7225c2004405919610021f5c405019e0fac472840087d7081c117819d019e116c57889d72616201484e8ced07d62b2222dc0cf1d36237c200444fa7fe4c2a225c2e91cfd033e06784059352100633783c11dca0dfa1eec12325510b6e063839d0c720b6416d8dc906aa0f721fbd30b100640dc81688010f5615e41ce81ef21f61b1c6d290ab0d321b841f6c2d302f60b641cd8fe1065a0d841eecfe11e023c6c0dc8c5d1b090dfe3379119078248b4664832b8aba3a4a0d1c3c1135619bc77240cf873a033c23780fd0346001c1958a7b14e2270c2998c94865715dc19585830a6a213c4008803205a40dc1bf8a0310f621e40f790fb0d8e3694370847f08e61ecc6558d2d07be0f6c67e8cc90d6a176c69c437f81aa496464a8dbf02f624ac49383db25b50cae50680d51b7e0f7c37241a38346033c2bb832b155a2734545853309b21c6c768432b86561a9c54441a3819e15dc29d81a306fe28e44498a1d112207bc768819b205a28dc401918b09aa42ec517437f8d4e286c195d30b1daa200a0d1c1a3065613647b88dc7100625a44b3902d252e07a40df8b4a8657068c06d839d08de03f46df89af135a)))) (q (q (ReplayFast.packedGroup 6 0xfb40f58ad9148a275c9859077089e18f44028aed0fa642741ab857b08d22baa0f5c1eb0ae2213c4019037282e094e31c88050fde200482391b70cb20d1c34041eb821e0e741f686c30ae2271453885972616034c25c81490a6641dc227869d1002200c40281eb06ae251431c9047205a1f4c5418a87236e07f426d840f0cb21f2489f8680837b2ba40198a12821f4f640874187a0d64eb20b7c1a7044a061a087c02702de4a2415f816f004e4a2458081ef131a262c08786c70a7e06540378a2b1d3e41dc3ec8c10830f441c91d410f804e043c0de810f004e061c0b78a99160228ac29a8c9518220d5c97a8c0a830f043c0138187037b00dca448a52830f043c0b786c70ae2009c54c8b0103de213c2278801100a18e43f78cd90c0e1a2434084c709de13a432c8cb30a22305a087c57122be05bc25386c70ae2291c0f7818720323f5c82989a70406505c298847b021d05be0b78027073a094c0de822b05ba2b9c50881ef1d3e0cba16ec22704560e74363857122aa2ad44f481ef1d3e1462129c16f073a009c0de825305ba0e341ce857108ea14cc0ca81db16de217c432903720e250242c98699097e3aa464b8dd119f63e9422481a51f860cdc83f8fab0b5e09bc2a54475871a0e7436385710ef614cc0ca80a921860cdc23a861122c61a6425f907f192e37440d2932e88eb2b741248b3684a7094c0dec16f073a009c0de847514fe3a6c59f44758ae2455452b915b156906f60b7839d004e4a245738a7f03de14d442781bd05c620140bd87d3213a0fb45088e9f17a60d5c2bd8f9317990fb61ce821e86a71a6c38a416f858e0e941f68027251205bc115822720aa11d20b7d2890ae2009c0b783530a510f9e1638c9d26561aca1a9c25307d905be1f6838d07ce167c68586c5013646941a982fb056e19f40b7459f87da167c1c6850b0841167ea2383ec8a53167c23acac508ea27ca27bc90f1bb637221fbc1a721c644bc0ed43ed858e0e94944802707da13dc1fb8e9b158913de013928907da415453044f58ed2305a1f6d3e52512009c163821f0ae213d429a93ad100640b481b905707da381458992f506ae2c2a1f6c5710d8e14d49d68803206e1b8440087ab03121a6416389e503de49041f682e289eb1b1c52989cf03de1d949c08aa509a6251455544b5875a061a17acb6f10be40b43d6903704f20bd4a0b44a78a6a1e7223ac1ef097110f63388edf226d10de8dd8b6a882b00dc58e441396aa00dc5604411949e2104560440994f6210459d43d38abe43a21b6caf1006e2f8a1b0cc1d069700dc58f43498f32294219cd0c318550cce1ce8be6865f2f4c25f90fa864700dc1998ac485eb0b4c6d242e3a89a4eb210fc21f16790b7682a8b3e857f41545ac40338a66062434c803284a7069c800424b834e325a10fc38b077e52820fac037156e217452241bd9f0e001a0d6c3b5165106262b88754822b157c28f811482df0f6c6de40cf833e1fbc84e87a719b233541b9860700d6098c0c740cd96220d5c58440cba2ea0d24869402d909e201484e843502f61fbc8d98bdd0a7a4b5401688f280df08940d3853f032a325c68188a68067065429f8dd120f600b61fa8f7317bd009e0678027005a00cc026cc19006e2c6a019c027005a033c14993990a66009c01680cf05262bfc9158be4804f013401b80271636013401b802715e2013401b8027078a14a4571806f129a27842408b1511be23741d4837d21821edc3dc90370fa606540198ad3063e01e458392d5161e439c34c8475047a3bec68191ee806706c41388255071e3a9c715803303124014125406f806e293c1c3853b075243043da87b920b61fbc84e917929d6335413182850c0e01ac0c78ad2804f013401b80cf00de2bcc01b83c5004e12044a6829913c6134c8359438804f14cc01b8a51070e0ea40cf909f1f620f443da87b920b61fbc84e836f29d63354345832f0b8a009c379406f809a033c9858801100a202c3f087ef0f7e01bc0658481078a253401b8aef046a065429f81a70a6600dc9bd837d0d320f5c85f907b063e157c5768ac90446117c9fb8103087a2baa037d30b10161efc02680370a5201bc56c930b10161efc0378805213a1fbc400905b009a14cc01b8a4506f633647bc906d033e33541eb860700d6009c8108ac904aa0acc131837118c605bc7f240cba616202c3df806fa91a0136067804d078a3064066894d144e120460981a717c61b1c57e81ef0af201bc606929701aa1d6478587df0d3218fa037c1950a7e15ec96a907b0a0a301c34c834b07ea14dc268840f0dbe078442b806b0fae10da026c0cf078a14cc0268aff17ca15cc0f7806f034e12044a682991452134c2c98803100a40b43e98201252e05ec607853f0af64b5483d850518120d2c1fa840f27e901be067804d15fe261454b8383033e01bc8148b79046e28a434c817b223e4bd423a8c0880df033c08f804d152e067c1c18aff17ca07bc2b98983130e160c427902916f2200440188050d3205ec0be817f205a1fbc84e823d0406336466a8c09018e1714035806f08c2059427a869f09de20cc40e8c0e809b01342408071078a25342b88533019e14a40d993ad100640b43ed9037019608d45f080cf12a22ba4068869906aa1ab436e86df0c72155436082030e02031c1e98b7481a3065429f8dd120f6) (ReplayFast.packedGroup 6 0xf41f3428b9002200c823902d297e1be20fac1f5006e013c1a441f5809e07d4108caff0ae620e45f241f5809e07d41088af3033e0edc87a838315860efc750421183ea013c108914124b62d2a108c573009e0e7410f915b143a4c2497a880517da1fbc84e853d06ae23cc2018bf4840b32349088bf509a625145fd41f5809e2a2c8a08a5083072a2c0c18bdb14a1043e5288391139901be299920d1c09013e013810f009e1054027810f004e306c1ce8c0117b22c7436381ef00de1d94619406f821e009c0278c1b073a2f6458e806f147630040fa80d3097e3c2a037c04f004e043c60d81f5071a2c741ce8bd90456015461c806f186643ac06d845f185214dc20784c91332021490487dd175201ac3e992fa80df009c087804f18360e740fa822b00aa30e40378b6b03424c741c68589163a15e460081ef0d8e2f644d989b7097e13bc26e91a518522ea429b840f23d60e0441d883d0f561fb481b839919ae0b3437141f5809e009c087806f16d6306c58e8c01073a2f640fa828b147507d60278027021e2abc60d8c010d8e01bc5b5839d17b22c740f7931d070646ec59487610ec640b484e8da52792335406382cb186601ac277816b07be0f6c77d41b78a760c32037c04f004e043c60d8991009e009c0878c1b021e009c027839d17b22c742bc8c0107da28ec5578e050eae42743e980d303de1b1c785876518660d5c2bd8945185230e403b84d1036d013e361810f009e07b4037804f021e00dc389406f809e043c1b6810f009e1b0c03781eda8522bf2037c04f006e043c0378a27074a0b1c0be406f821e013c1d2811902de01bc08f803712f625fc0f78579058e1b0c54a815524ce31dc0cf83b716de1a6c34e86070dfa217c430884d0f5a1e9c370827906e618e431285f1273e3f6c603861128bd015649791370aae048c338809b018620dc189404f873a043c0fa8055009e2ed45068b3b15c610247c483b901aa03d425f8bce809f0154087821100aa07d4087804f03da2b040f983b9201e217c3d6903704f2415c58784bf0a7e065436e907b059a0b441aa8ea283db07bc361876503da034c7c48f0b097e2d7a0f6ca3113de12fc819404f821e07d402a841103da34bc02741ed93961f0452e4055821e07d44c8839d00aa2ed4506817d15c501561ce82db15122bc41028a1b070607b41ef8de701fa01541ab82dd014a0cc20f6c3bf15e225944b181ed02022fe416e8bf30c7a13342a842dd86ae0fac9c48bea85b70b6c52789e1077e0e0c1db8f1106362b4c1c582dc85b715e41df90b107be0b6c16ec383076e3cba16dc76f13950afe1c183b71bbd07b633881ec84a71f9c1f341f5873a043c0fa83ed04a62ed459d900f032a218486180a90fde2f24892833684a7043c0fa83ed0d86009c1298af116924c748cb80f510be12fc81b901d17e5094e08781f507da08ac1c6839d04a6237446f8ac103e60ee4807885f0f5a40dc13c905705722c3c25f853f010a159436e8869197d094e1db8195232e03d4054885f0d32317c83f41f5873a043c1f681f508122ed20fac3ed021e07d4108caf1207e2d220fac13107920edc0fa8a4f1582403c0ce81f318ee0e0c43088651e221e9c3b38373050e08420facbc3009f07bc2bc83b70d8629748cb838310be013c788417d83de15e41db86c316de217c81687ad206e4a5c6d282791eea1b840648fbc82df237c01b8980821f009c0b7817d0646009c087817d06662f9c013810f02de05f45a681f517722bd40f4930b097206544028a1f0fde430c0548bef224a2e1a0fac17d02de043c0138a8d169a3f240be802702de043c5a6930b100640b4400819d0a6a15c41998be717722bd40f4931f1daa40bc101810317ee0d5c5f782db089e15345bb91ed17f905f60b7810f02fa00dc55b83b3292d05f60b7810f02fa07d481f82be83eb2ccc1ce8b4082fb05f40b7810f03ea1b0c2b8903f089e41dc31e84bf15d907d636181bd8ae2113c83b863d063105f6087816f03ea05f40b7810f004e06f41298b411502284c0ce853515d2356c0f491390206041c74f83ab23da2f82129c39d04a6280c5998a7103d2067429a8e9f1ab62ec4081810723da2eca0dec10f02de05f40de86c305ba14d442781891006201476a87d3213a31e44f58b4506ae15ec2348b4285bb271452c81e9097105f6087817d057e043c0be86c30ae229146fd844f100218e431e904705ba2bb20bec16f021e0cbc0be834784621eea0bec6c30ae20e745998a7112522494a4b930b089e41dc34d869d033a0e9c4008803263e10f4823902d176646dc817810b02121974310817d02fe42ca197c10f02de1b0c2b882c7234e14d442781891002200c7dc9047205a40dc76a94170b960cbc5a2895d12b244e48c9902f0d3646dc1d3817d02fe139c21e8bf0865f213c4018571206e505c31c8801208e0b7627791b70cb21a1215fcae904a70e7456c41bd956e31e4522416f82de043c01381eb02de009c08781bd151a26445f341bd821e009c0b781bd143e07ac087802706662ee457a930b0b2e12e44028bf70aaa1f4c84e857b06ae41dc2348bee837b05bc0878027037a07ae01b8af4837b05bc013810f0666087c5f3416fa9261b0c08781eb04a605bc0de4253821e07ac540810f03d61b0c2b88ae9109e094c22741eb93220e74361810f0ae2)) (q (ReplayFast.packedGroup 6 0x1bc0b8803707460e7c8a3916b04621474355857d00da1f94020801b04820f9c460405180de00dc013839f127a014412c8af480a3009c8a78027073e01bc01b893d0db202d48358050816b14cc01b90db292a0e5c52940518a6601bc01b8027074616642ca85470ade03341c3948501b22b9c1ab831d016a014426784e31631033629985950ade1664013806f006e0e8c5218a4b063a0d5c4df8a4909c6133c526406f804e453c0378027073e233c46980cd021345ac8b8941a819b009c1cf806f15d22c0452380cd13b20e8c41c92f50ade2bdc5398af8819b009c8a78027073e01bc5748a470a6a042457c80cd22ae2bec91b88011f72058c8dd8ab882c7009c8b480cc828f33540358383033e33647bd860728790336013839f00de2ba4580810915f215bc0664109804e4954013839f00de2c0457484e315f60d5c57b84cf267a2004823893d21e1033649e8bd680df009c1cf83a3036615cc066806f168207a4084823501a6080c3a9902d1f72200c0a3914f1501051e4148bdd03d23dc4948919317be41cc5f04109804e453c0a3806f804e453c0668027073e04240f78573074606cc0b180271cbe04240f780cd0ae6009c1cf83a3036601bc0b1c5c104061d4c8168fb9100646ec5a889ed1ee2296a037c0cd004e0e7c08483a30366058c539914500de28ac5728c0a82c706cc4f68a5b1b8e136c53981d8821749b45494109804e453c08580cd004e0e7c1d181b304122d440848a5a8217009c8a780270c9e07bc0668573073e0e8c0d982310216200c8168203018e22aa0a3c0cd004e0e7c1a3410b909e058a084c147109d0336013914f004e0e7c066810922d22f9a084c027073e0334540884f100640b42b983a30366042411b823501a6080c0fe828b03ce05ec1d3810b04390426013839f019a2a044278803205a15cc1d181b302122f7c06d93c903fa0a2c0f3817b074e42a4085c6ab0afa147c2834109804e0e7c0668a81109e201484e87ef100640b44008573074606cc2c1864f09de138c5f0835717ba133c230854f19ca2ef469840cd8ae6009c1cf83a3036607bc0668109109e200c8168e051da2080c10080c702f61aac08585c10fca28aa085c0270d5643641fa857d0a0e146c7f3839f22d2047c2ab8c11181613d49284109819a009c1cf9169153101be2b9806f138d0336013839f22b6032e2b984b517ad01560bd8c8317bd013e2639108809b48dc5254027809e032c026804f004e032c61e839d17fe001c58d86cd00aa28e406683db0212089c5b483b902da2ca4177856d15b60ae432c8315217e064c5d68355059d042606683db07be013c065839d00aa2c6c0038a3901a62ffc0138c3d155a0afc07e8357184e032c0278aad00aa14e40138c3d019a08bc5ff8945186e103c084854303750426065804f155a015451c8077073a2c6c5ff80071c0a498c3ab40cd809e032c1ce8055004e30f45ff8007135e26b40668aad02122f0c5b44109871a0efc0d38101202e06441fb82ca819b013c065839d00aa2c6c0038a3917fe009c61e80cd16d2474c3b08763205a42747688c3106ae46cc61340cd809e032c1ce80551636001c51c80d317fe26bc4d68027187a0efc080800b076e39646dc831b225e07145d38e291abe0e2c0dc8e6680ab032c0278b1b17fe07bc1ce8007004e30f410f8b69077201541ed822b087a2ab461b91d30ec240b43d68ed104f230c41ab8c270a72103c8cc85432286337a02ac0cb009e2ffc0138c3d073a087c5b483b9163607bc36680070b0e26bc4d6810b155a0e340668c270a6e01540d09173165230dc3b08763081e40b408485168217032c0278bff004e30f41ce821f16d20ee458d81ef000e474c3b0902d0f5a3b4413c8c3109c60d5c61b8c27081e14e48cc81098a86450c64840cd89ba43aa065c04f004e032c1a580270196013c0668b6d183a0e746018007163e15cc08481811479042601380cb009e03345b68c1d163e300c1ce853302122ac4115805503420ed461d820b0eb605ec26783388213013c01380cb183a14cc09880cd16da2c7c2b98c0303de0e7400389bb1372067410882d107b610f461d819b186a0d5c61584cf2316419498a88050212042c84e81b5036e0b6e3c7832885a315cc60181ef23760ed43b0876311da40b484e84c70406335406393c28423009c065804f163e14cc60181ef073a001c10883db087a30ec0cd8c3509de0d5c61584cf1e29084601380cb009e03345b68c0307060ed472a83d91cb10336065804f004e03341b041f59f2230ea066c0cb009e009c1ce8c03000e2c7c2b983ed147a381481688030a66164c7c584d3186a251461d40cb842200dc1e4804f05922bcc065829303e612da065c211006e013c57981f519a2218443287ef20e2032c4f1941f28620332065c04f11ca238406587471612449456a4211809e0844168926916ad0b46108804f073a001c16882db15e6278c56183b922aa0834418856f162e040c8f68b1085b715cc16d81e9228a13ca16dc573169601bc4f842d1809e0e7410881f504560b445798ac30a66403c43088650fde41c43b38055162e511491b8103162244d42778b09234a44941ac42d1842215cc93481f504560e341ce804f120e24245a586cd0a6601545b383b724e2133c2658b5d09ba2d82108c04f042226440fa42cb83b6) (q (ReplayFast.packedGroup 6 0x1940d980270ae607bc7028ed104060804355857d018e05ec283851f04f6193c10e905d09ae42a427783a717ae28aa076c0cb109e200c81b8801208e00dc03281b3004e15cc7388237023e03b45f38be5236e3b54a0b865917be18e48f440ed9e1e3884098884f100640b42b9803703de080c10080c705b205ec47793351eb218b499585e30cae002c92892d504c2317459a82711eae0a0476d40cb806e019454080cb15310156816803720f201547f34079a2b63072032c02700ca0e2c7604065804e01941df81b501c201e476082110ca2321c64986a306a20d3c19e928724fe45fc12282c301da445c8ce86a90d0a17f4a068173062d01e603280e1036a0efc03c80270ae6042410283e306ee087c0cf927d03462eac4908b99243a07d630c8ed28347484464684c709a607d424181a3245107d60fa8c2a843f100451e420581c215cc1a54109836a01e4084810f88022ac2084c07922822a2a070c0270ab1019603c83bf043e01940708007066e46245088a7f191a45745e940e1843e009c07082111e1e0a1400082d518b63ae2070c21f00f2009c2b980e106660812070ca6d01c22732032c079004e15cc08780071d820ddc355915d0d421bac084817b10720192087c347043e01e4013810f0d561bac32780fd266a0d347e190d8821f15cc087834ba2b6081650e820517090d1e1df8339804e0f8a199c84f100640b4402857303de3814768820113fe28cc0bd875f25aa28ba087c10f15150c9ea4f8f2485a70f0c1f14285972e000211fc69d0d36196a0fed07706a60bba0f3c79b0e1e4322070c31b1e1d02be66a8cd9068e0a147654079804e0efc0da80791ca24464991866f015a240436a86d71dca1ac4424831121c23fcc94d8685015e000203cc1b500f203849858803100a1f6c08a81e7143e07f41918b8683fb42743f783890ebe33b492b8bef0a1e05ec7c8853d25aa1a645fe8509238a2fda0f3c1b5022a15cc191930b100a1fbc0f38f792616200482391b7100a42743f7905b0d3a1a6c0cf838319b244c497a823f0bda24445be86131f22205438b8b8083cf4c2c4009047236e201484e87ef20b614d44fb81e7251a336421a87a118c63e5a0f3c7ef13ee21f444083890ebe1aec50a869d0d363e4432d8a1881c3009c4279241100a427408a80b307163c3c811884f100a42743f7853522b60d1c50040b3804e15cc363884f100640dc370902d10021eac29a82e302f6062434c924103de160c01b80c9038a0cb41cd82d30166038429184731f960c343c5832719b501e61a580791519065e0a486990db61adc31c860722b20ce41e5414984aa06ec0df8177032e01448564079836a0efc98588050fde04544e286c31002411c37b86590fa6200c81b902d0fc21b6417790770c72172c31086990d3601e4532838b066629c40698581019a05240fe81e70aa62514652817b150e2a0c83d93470a3e470a03cc6990a66227c4519125224201e42f68a850fea3dcc5e5925880f3251483c8a8700f22a0a1a5c1b5004e15cc0f786c706960e2c787930b05de200c402902d0fde369416c811506aa3a7c0be8a6f154a44941e68a9e86ab20e44e7411584520efc9528115254d0d2e36381ef0a664c2c87d82ef05c62004401869902f61eac823902d206e07146d2832f065a0e6c1699248868f408466a4339804e095417991590176329430e92ad18fd0cce12a85732812505c34c8639037e19cc8ac40c98a6a15cc0f786c7192a3e1c42782e324821a64400880302f6034c06481c50f5640dc19686e11f7a0e6a020c6c70df2217c81687ad206e0102197c533004e15cc87d82e3065e1a640bd832d03890cc613682ff24150cbe0f78da50d8e1b841e7839a86470e2c427853520521a640364321833e2e5218cc69902f606fa036c8050fde01b2186c57906410bbe2b8844e82ab0df40aa42dd804e4cb2168c0271a090b3e1c19178804b00944b542cb8b8631ba15fc02726a10a2e0138b2684b3009c80d4253804e4c8a10ec027204d084601392608417009ca3041ed804e43320f2c02706c50716013835e837f009c1b241bb804e0d720dcc02706b506de24d8b64836b16f4407419b804e3e120c0c02718ad05c6388843482db009c90a4163804e40220a3c02721e50466013899a8213009c72340df901e06fa06cc19520fd03362bc93b8816b098c33f406d804e4ea2028c12d00e247ba020c6c3004e07bc0f2901f282e0e6419686990c720ae4756402780a20104013839f023205bc0844051804e01040288af1163a1b341cf81ec80a3009c8a78027073e010408c816f02120144013839f008200dc5f18a95074606cc0368c0d1da21d5c84e806fa0963f9a036c35700a300dc013839f0082306c54a8be3180e0144513806f00da34bc5aa406f8082009c1cf8037152a301c5138077074606cc069823701fa350406f857d04a501b60208027073e00dc54a80770a72161c5f183a303662514609840f033e33543a4874b0fda40b42a18e0480a300dc013839f0082306c028820916a901460208027073e00dc54a8be303de0e8c0d9811f00a230347688753076e067c0aa86fc80a3047c013839f008200dc5f186cd152a07bc08c816f02aa0edc0cf86fd0f4a20ec3a4832d19aa10d40db806b02f62e34928917f173609ac0a34041804e453c01380510d9e) (ReplayFast.packedGroup 6 0x14cc0c4408589de0e340ca819b010901ee299802d021e01ec5a5896901cf33cc2008c0280f7039c087807b227205b4441840118d905b641088011f72464c081860f080200b42b9816d100e0c8c210416da4d240545f7407b9042201484e87ef0a6600b480a8f790706335466c8b430d3201ec3038b23071605b2073c02d021e14cc4528a590802039a087c10f109e20047dc91bb0306043c4278805213a1fbc400802d0b0627c4277901519aa33645ae84331a6a11820c1d0550a66043c171817b21f61a644278805213a1fbc237802d03460cb401381c519aa33641c58f0f052e43da087c02d037a060c45b810e837b4154299802d0ae62264486840114c1068e0f785731042200c8168203206e20043d586c7219e0bba0c9c027197906267c3909305c5021611581930a7e009c226838d032a325c04288eb034a08ec130417385b23c1a085c2f905ee097c80940e799e62a32066c02d019a15540de40d18b56039a019c0271ce100b60858037021200b48a7803301a212045f040d18216042401b802d229e2f942b9803302e64c2c40287ef10061f6c40087e10a66065429f81a701a21a648968b7b0ffe4fdc0358bdd217a0fd4282855f0af62f7c5e28103126505ce4aa89510a7e069c0b98a1317ba089482782e50d9644f45f0837729362dea019c189021200dc4c5803282e725440b98a128313042c084803712a21bd4019914f005900ce0c48109021600b401b8be526fa00ca0c4c10b021200b401b8955046a47642af8ffc829715cc8f0410b831200b40ca92d5034e4fdc8a7802703de04242b9810b1042200c8168e0502963a7c41088050fde200c81b88010a6607bc2b98583006e303c4b9897517161b1c17791210c1607f431186210cde34420a5c8211002411c299803703ce325413d410b831200b40ca92d5034e4fdc8a780270a66052c0f781090ae600dc5148a2313f21b1c0d186991dce42fc2ad810b049e2894a3c84cb246e342440284450fde336c8108c4e821728a436385831456042c68a83b710be4afc81b84710f9d06260a58109005a00dc0c4888512de20a440287ef03a206540cd41d1871e449448a418983de04240168037229e06240e882051d3e303a102c037021207442b9802d032a2084401902d1c0a06cc40287ef031214cc64a90fb180a1a6489282bf171507460c4802d0212052c0ca85330ae600dc0e88a23280a068c26a8f9d0d32164c0d98805057e1fbc89289f8831300b40c48109029614fc8a781950a66009c2b98037089a15ec83d85050d321a9433181a3104243ec4018805181240b43f78e050d6e44940d98607171e194c100c25517261a0a0d1c109005a00dc87d9404831304240a5802d0a7e453c0ca85330ae600dc10286991ba241ec3a28201037e068c0f384db0f3a0622102c10921f6079a100c573006e07445158a2309aa21da0f3c037228230720d1c0372282302a0c4c377071e49ac3088b90829700b48b7814a82e713c4884414b805a069c112933b0a7e04240ca814b220e39a20a5c22504960ddc0ca914f010a14fc01b857b0fa241ec7fe869912de2454254898482172dbc5154109932200b2076cd651cc204fc6df40cf8642032e13182ce80cb1af4297933480ab471c242402d805a019401b8055150214d4427819f070640a4400880524a61a6482d87ef213a05ec66c8cd50c0e01ac03c832d06e23e5c131818f16f501e60f2938b03890156016807900aa4044814405580f2213c402909d0fde200482d802d00ca015411b819f086a0e0c8148cd919aa05ec34c860700d6033c01390ec80ab019403c884f100a42743f7880120b6015401680370196067c21a83832052336466a817b0d32181c035811f047a30243af8b8f019f063c12a826308a20792065c84f100640dc40087ab0a6a07bc2b986c724820b8c8d080c70dc205ec34c863901960e4c66781c48197009c96c407980f245a402a407980ca00dc54b86c7005a009c98582ef1002200c31c87ab205a40dc6d2832f018e4b641c9405580ca00dc02a8079109e2014065857d22b628aca6392f50a7a302a065c02d00aa00dc0328079109e2014013811f0d5615f4385915b07f6531c28f853d0446302c1d3875f019e2e4202ac065004e15cc2c1803700f2213c02a880110061b1c9209047206e031c68a8e710dc20c3411b863908e6117413d857b13e901e60328573006e20e454c4055806e01e2016c02d00aa030e36781ec80ab01544278805213a200c816803700ca06cc2b980c317ca07bc7028ed119aa080c5148c0f00d6031c5e840c3805a0f140328037036601544278803206e40b429a8573019608dc061814b03121b8434c82e923f633c2065c065005a19bc02a884f10021eac29a86f5040e047c65491110572098c06581ef05c63e1c363839b016605ec34c832d07260a6c0f240cb909e201484e87ef1002416c01b819f070640a466c843519aa0b3c0f387b10779030e2aa86c7019a08d202ac02d22d200dc03281b3150207bc299802d0ae62a5c36384b9138e0f14654843d0186042c2ca82ef1522200c31c84ef205a15ec8578202805b032c076810900ca00dc355884f100a42743f788031002416c0d980270ae6160c02a8bdd100e067c1c18cd5086a4a34230802d19b2336c0f382da821303b4065884f100640b44009047006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc5b58b6916920edc02040af8702068498e8f0f015e475a02ac1a300aa079c02a81a3037a05b45288c8d25ea2c4480a8b0882db066c2b8883902d906f60de89e28337279458f8571033501560d180d9044e01545608ac5158615c441c8ab680ab03640d1822711b601540ea4205963e415457a4203809a0b4a0d1c04d2005036602681a301b2009c1f041f5823249ec61e41f3955e010455641e7949e2bc44f081e71639068e026850a81cf01341e094bc81b30efc066d10b01660d62057c7630fde1e9c1b78373065a09fc35c869901b101062bc804080ab105c066404d8716015401d8055009a02bc07080b3221502be057804d00aa039c07080b317fe30f45b4838d1a5e2ab2073c0af009a015416380e10166009c1c680cb06ee039c0cf811516d60edc63b8b6f10c2068c7874115a63a144a073c1ef0af222bc4598a5d155e4c740d090330a8a403c34e869b109a217c4308865282e1eb43d3876704f20dcca22862504ce3f7440840cb969240fc60040af809a02cc02a80af174e247c08a8420815f015401383c107ca00041ee8f0f02a601c48e48cc90b4a097c2c58264809b0154070838d03ea01541ac80af009a294458d8b1f18f22b0a026c38d0d8e013458e8a4f15820edc2c38c77208207cc308885f10c22c1c3d393dd21fa0b3c5878b1504fe15d422f8cef0f9d0136026853b1d362b1463b83b721e218444328abb20e243f49ee8abf246e2af2026c6c7071a0ddc5298a3f01ce151429990fd100229349ee804c815f0d641c681f50406294458d8ac30a7646ec1da876308c61fbc3d380cb015d080e01380550406237c46e83c10cde332432683e504be459c3424203871a116c74d88bb080107d602a8af1071a29142028af518f2038455b405580aa07d41c583771706080401385128403247c1db8401175107d60fa8211016507d602a81f507162b4a0fac38b040201544e98ac903ea0e8432886eb0d32080c978926715ad080e5028ab283eb2b2445e88bf033e0ddc56a83590ae249f456681f5094e2b5a0fac3c303ea3322100c055040a0804108838b040508461d086510dd61a641bb902a84030154100420580aa0e2c10080b304070e34535420187160e34520405591ee0152073ca3f14920ee407341fd90d62b020eacaf515e249a455b41d18036003c1208245264a03e432982f2834709fc89d405583a207540d1838d00aa07a65ff8c3d14722ab40f3cb6f0a763b744304055871a009c138837700aa0674289800110b6518c9ee92ad1be603541db8c32833b009c0ce8a3a80ab15e41c68c011512286c29d8075033e33a43a78fbb207e339c34c8beb0e921d2c5a4860720f23e4482387db17e62fe48db80d5099a117c32c805483ab074457889e103462c745b78861213a0e347018a4e83a302cc1c6816d0346074458f89e314a22dbc38e913083a302cc0d1838d02da07442b892890335074605981bd82da4a244f241a3871a0f040138271223219bc1f2922d0ad21b54772822f0a561ac411181b5243a04a44248ff304be06248be82f8833b0edc289419b94a614d4937913082db29144eb816d15e506661a693f8831306640c482770d5d06660c48d7104e635e20c4cd8504ee3a8a0c1c48d172505b6433930a829706841dd90a52171039e29b8bb6819b14cc2ca930b0a92151c25b8b1e819314fc284931103b502ce059807b005a032448389090ae620e41bf8b6c819310ec059c07b005a2d2c4b3896924d20dfc601407b819202cc03d80272616200c8168da50b06200436382ef019a11cc68a830c819b00b42b988fb11f220e41bf8b62819300b4059807b168a15cc9858803100a3b543f78b330192296429f8195019a052c4f540cda18602a45a19125084103269858805213a1fbc299819f19b23354303806b18fe10844038ced015e2d0c4f588370b3902ce82a80b3096602cc0f4807b0ae614cc06480cd1d3e220c0c440cd871a0654013822b2186325c1f093c703320332064d09917ed02ce82a80b303460674013802d104244e440283a7213a4c8c2108ced080226a444140b3804e039c28680e704921b1c0f4807b01921d940598a7f2616200440187ab205a40dc19740c984921b1c0f48aa50a6a490487d884f05de0b8c34c8801100605ec0e287ab205a40dc196839b019242da073c821100a42740b6819d0a66009c0738377038601ac00040e7a2720e9c19c40cd874e075203dc1830fa2033403d819b0a66039a0cdc43b00f703340c181950af614fc28292d5217e1a9434c844d005a01ec0138b4b16ba208426d8805270241d400386070c22194c5978255037903360c1838d032a066c96a857b217e1a9434c853f0a0a00b403d87d1089a03340f48957104212e440284010fde009c63e8653222e4f1c8f590750842181c10040cd832a15ec29f850525aa42fc3528699089a00b401390fb16862084401880520ea40b43038611019a2c8c59982550ca606f617c82f3091e44a434141a3914a10020c1c07b005a04c4117803282db40fc546408589de009c4c7865310de0954344911b07fa4c4a03dc533010a05b403d87d10ae6060c0c4d18f0802287a0c1c22b0a66508c40287ef10023ee429f84bf032a52c48eb83a7032502160b6807b0fa200b404289ea82db14cc915807b0fa200b40b6808513e105b603d853f021f) (ReplayFast.packedGroup 6 0x39e27084a081c3331c17b800681ab19c425e40a985ce460a03dc12302c101b629989192615001e01380d5006e06cc03d80a914f60e0c003806d167633143068bd880db001c054807b14f6035401b81b3033e24fc4a186ab00da038419b874f17920efc23c8100800f02a403d8a7b07060354003806d033e00dc0d980e7066e2cf43a78a0d179240548638bce81cf009c01b81b307163992036c0d5006e06cc114806c81c3035401b81b3077e1644145806c800f02a406a8007128600dc0d98b3b207e10045ec40a980f6035401b81b3016600b406180a914ae2cfc8ad8b328153030c41088011f7214cc67991bb177101ee03d80d501c2035401b81b301ce07bc8a78195000e02a450689910a062cea073d14f0165038619b8381006e06cc1c680d9804e3c9203dc07b229e001a03dc0d50db200dc0d9807b1769035606c81b301aa0ea456c40d981c22b9c53e80d581b22b8c06a803b000e230ca4b840115cd03665718ad901b2131c0d980d51182009c9cc8ab501ce52248848a4281cf03540038a0f01aa455c73e84ba81b3036429a859910161efc83181b281b306cc06c8ae71486039c9cc8ab481cf44ac06a40d981aa1bd484d8a0e81ab2b8c06c8ab524d22b9c06a823301c3230c20040d980da035606c8ae701aa03842418ab481c32b644ea8ae319560364573853301aa46ec15d8fb9081a20049078f8b15bd0366571853301aa275456c8b6f076e21948388f8b1ce6507c56f84df15b9035657180d515c227542698ae311862b6406c8ae716de2194838943881b310040d940d595c2275457184d301aa2b9c9df943881ab27545708ae301aa2ad456c9169000e41ac99b40d5875e083203bce2104323d12036c07715c627540368237229e001c985880b0f7e06cca468ad880db14cc11380d514862b7c7b88c8d066e0e2c03640d5844e290c97a80d480ef01dc013802d006e06cc1138a7b141a405406c407781c200b401b81b3044e29ec5068bc900ee009c073885b1b2d039e01680e7128a2f52073c02d1792009c01b81b3044e29ec506853b033e46cc1c1874919ee2dda070c02d141a009c06ccbcf01fa417a06ad01515b903366068037161d032e48a80371179032607584671f9d02ae0558135027a378a055ce17028636a203ac80328fe2bd2026c6c30eb9010629a85311491008e011803b0156010403a8c3d01c219545b4404181aa02ac0138023009a038403a8561008204245b5838302290106011803b0156035403a80e10ac2013406c80c90082032a064c02328a608ac05580750076009c06a80e1009a300461481951a1603341c086111a663c8c34c84bf0191035601180e100ea23fc055c02301c202ac011803b01662b0c579804d076a039c06a8a5081cf008c01d80ab01662b0c57983b511ca2384026822b28a6039c5848b1f21e2218443287ef0ece4494a22835902060954054809b18e6062c9f540ab8292008c01d80b3004e01341f183a7261620044028fb9023202aa0a4c1490d86008c1158193074e00eca2980b30ae214cc8cb927110c2131c3f791a506b2449455d919710c21fbc1c0912d02961a6448d4149804608ac073803b28a61dec0598571009a23a44738b0b0a6605242c988050fde44941ac82550152026c6398d1c8293135420f40ab81562912091c123238104268cb804110ca2d243b3929881b307cc54440d58a6604643b18805275e4632055d1bb147d008e05580d500460e840268ec1045d03568a7802281570134653802280ab384c1858139027e36ba011c0d500aa02ac02680231976338411783a701662ffc1e181f51559008e06a805504aa008c055804d1976338411383a701662ffc4d68a39135e2da40d091bb0ec61e9c29f8195057e06e416886a5065a00340d2837527ee098c61388a10a6e4ba493b8c371fe629540b140d581562c6c4f18055009a036406a8a5081b302ac013804d1976089c8018c4a81ab14ec97a806d16123dc480a8b10819f02347c640ab815602cc0bb80d500aa033c0848255009a0b1c06c819a819f05dc05580b301aa01540268a1b12c630040848a89019e0e9c0be8cd519d21d2434c904727ae05220bec06b00ee31fc30e8bea82ef0354013820281b33b2418c818481ab02ac059805504aa013403a856101961f8c0208761086d033e8cb88610fde42743d380ce815701d402a8255009a03540558b1d15e2293c1db8b6f033e0e0c93388610d321e9c5b881ba8157035403a8055009a02ac06c83bf009a02ac3618571004e074412a8533261220044018805208e40dc3f791b70cb2065a06cd28903a9035603a810903aa07f403a81090ae2036406a4109804e01341138e8e81b320e40ea40d580ea009c02680d91d1e035206cc22701a902ae0558a5281ab081456240af837e05dc0dd40ab8a764c2c036c805247201b202ac05501562b540598ba68157036402a80af00ea013406a80ab02122ea4361816d04022e0a0b6c6f90232218206ac055019902be02a807515ae2b4c2b88839159102ae113810914d501d602690a680ab009c02a80af02120364113816d03d205b4057804d00aa042406c8227058e066c1c4819d00ea361c055946303460f349568ddd01aa05f461941a3a02a2fcc9568ec6833b067450d419b93962a240be8aae82db080c057c05501b208bc05981a3009a)) (q (ReplayFast.packedGroup 6 0x18e05b80630041065e6df8e7f05b2398201ac961006905be1d493b08277289c01689d881e3046438340c98856171c727404d96022bfc57c8afd009a2bea062c13d026e350a03ac13b00e900a6708814500510216337831480eb258470881331bb101760f483e8808305f410d401d810a13bc020864f003a135c10e401d80820904277864f023e0bdc02e801d0bd201d436881490c2e445c2584075a296010200ec4ef0082193c08f82f700ba0904064817d02de05642bf849f003a119403a80270de101d6120834f030a185c17684b080bb15fc12a8219004e00746b94041823e13bc1208041045204340b3816900ba05ba020c075006e00b460c80410ce201d4016803709de047c9f280f10af2031415c830318362f8c60983b70b0e386c79f8d01095a1eba062c0750af213bc120802d006e047c17b80f1018a306c5f181ef032e06f41d382f4832f0904277811f05ee03140be816f0abe159c2b4821705d2065c187416f89de047c17b824102de086c12a82ef03fd01d612080f100ea13bc57f910906162c6a03ac075008213bc08f82f704820bfc062817d061206f4084855f0ace065e135825505de127a062c0eb03f2031203ac11f27ca0104078807501d607e40628303127a3d1203ac4ef048244240208667023e03c4101830f074e01d457e8ae91602129c5234075832e01d45274197a92e294ca448af480bb01740d1404189de047c17b824105e605bc114804082df13bc0b380eb02dd01062778241023e0bdc17980f1032e09cc075816f044a0c3434286390f02126c2f78315074e0102139c4ef023e0bdc179819701e20594130829d013e026c34186390c8a0be42338fa304e60e9c020830d95fa293c58d8075963a4a3ca434041808201d4580905315fd01d61858571275a500403a430b86922c7a17cc29d04f60c4a17bc043007a0592179c2ef043217743414197805a00dc277811f004e500c6098e211ea612bc7ad416f821a1802078c4ef023e0bcc078866f0d06447412f40f181e203ac08f84ef0482163c2f1849d05de122c0b78669032e0464174856b002a085c300416f84820bbc0be84ef05ee0be40b7868685f3047c277824105d20054044806923be180217bc4ef053e1a1a179c11f09de059401e82610cde4444341829d05dd0bc601b802d18310bbe2f1821904190bb630b936085d3163c95782410042068c02584a085cf0d3419d917e85cb177c10242e182ce31540b242c7858e45920e8c2c71cb9001e0e88006810b021400341838306001a16fc457000d008e011800680f301e400342db858e472a032c2c700c90b561638a6285a70b1c62d42c5858e2e82161c2c7225d063e0c7800685831c2c00342bf857e001a15dc2c718990a6e1638630852f0b1c297428b858e492a142c2c71f050a06163924284f70b1c9954279858e21b20c9c193000d09de163863284e70b1c8704267858e487a132cc87000d09861638c5c84bf0b1c620425d858e2eb212ac2c71f85093e176800684930974003423d85be001a11dc2e7000d08ae1708006844f0b0c00342238582001a10fc255000d086616382608423191c003420d8ca6001a102c2c70cad03fe16380fe84070b1c162420185f2001a0fec64d000d07ee12f800683eb0bc400340e981d2001a077c0ef000d03ce07980068023004400340cf834e0e3c7f681df019e062c02881f3a94600820f4c2a70001011e0138023008e179c62d8000808f008c7e181e70bc6098402390d883cf009c37541d59e9e3acc16b8f06821739bc71a82d71cad0046008810a824f004409341d1802251ea0e6c011066104060088100805f004401741cb8022109a0dec011081506d6008921c83670044a6641a380222e6a0cec0111b9d066e00891f0832f0044664419380223fca0c2c0110d5105f600891ac82ef004463a416f8022347a0b1c0110c5d052e00892da829300448464147802243ba095c011028d048e0088b748233004484241098022214207ec0110b7d0086008802081f73ad40e68f0881f3008c99a800681ef352c16c8d8481cf0bf40b040dba2fe014206ac651000d034693f8006816700dc4634071848a09049929281000d007e035847c803b1574945401780220914923401187e201c42ab80270022007400f80170166319401181b51ad102ce008801d0166269407c80d10ca20382068c011003a02cc4d280f911de001a059c0b301a2262401b88e481a3180c059807100220fcc00b810902de14cc2b8802701a200dc465915f1f0e23a4491824f023208dc07e40d1816605bc2998603021203444bb88d3192a2552068c0e701a202cc0b787d1023214ec03883f1092a04ac07d86590206035447293ad1002411c8db867511d1035601b802d035623d2068c57b00e20fbc7c740b381a202cc01180070b6a16ac32b9327135e237c4cf863d01b6009c6f840d18046004400e80e701ee07ec01940b38022007c2de801d002e02cc472802d19fe49a40d089bd01a24c7a059c0230166048c07388d90ae214cc011800700e2035426384e509d2164c46a887510064bd47ca8923112d039e03883ef07e6039a091c07100220fcc1f8801d264e03dc3e88cb1112e22ec63c918511d1039e2bd80e681ab035403840d18206034208cc8a9006e225a08ac42b1b39042643a8037110d03f605281cb11a9) (q (ReplayFast.packedGroup 6 0x411b828722d20762143c28f27320a1a11bc237066e0a3a11bc237051d105618f80ca875b087c1ab438b843e0b42147c00115ee25bc143828f03b214cc0d09269181600bc604905517b900be3379189005e0e9c1b184c70eb508de11b8037161200dc57586cd075a453ca428a48846f00dc11b4337806e2c2a143c001180e00dc58342378fe22c1a0d1c037160e4c2c40587bf291a2baa0b7c001046d032e00081a3006e032c56b833702de1e64520416f834600dc8a78ad5000205bc0d1420f87520a1a065c0010196083c00081a3006e2b540b7c33706fa14cc0b7838a834700045bd80011596068c19b882110023ee48dd8b2488230df406c43af8cfa0f8a1c8c3ab068e10b41ef4331807200f40fa42f180020bc457f428f80020e42051c3b50502028c141828f07620cc41d7440b80020f1445c8706849b0004126440986de04fc19e43e387c60dcc216835c880b0bfc1ab438780020e1a1eec1a5031607820c7c263031d0f367988f3708fe32b2199c0e5014b0dbc05283cc806b00d41ee4027804e0cca12dc02704b50536013814c81f3009c07c4403804e1e5a17bc02705ed015e013805684e7009c13940ab804e02aa008c02700210a5e01382968803009c48e41d5804e0752068c02701a103ee01380fa80e3009c0384077804e01da0c1c02703050c9e01383268107009c04140a3804e028a03ec02700f90b0601382c087f7009c47743f7804e31c21f9c0271dfd038601380e087e3009c5d143ef804e4cc209bc027026d0fb60138d0887d7009c6f743e9804e3b621f3c0271e810f960138dea87c7009c7a543e1804e3bb21efc0271e090f760138f4e87b7009c7a843d9804e3c321e7c0271e850f360138eb88797009c75843c9804e3aba1e1c0271e050f060138f3e877f009c71643bd804e336a1ddc0271a290ee60138ef6876f009c6c643b5804e3c221d9c0271e450ec60138ec4875f009c74c43ab804e3c1a1d2c0271dad0e8e0138dec8743009c6a2439f804e3b321cec0271cad0e660138f20872f009c6ea4347804e35fa162c0271ddd0ad60138ef0853f009c6bd4281804e3be2129c0271b0d08be0138f1e83d3009c7ab4173804e3882052c2d7067101760138ee9059a3be201ac02702e637b2011c2c5058d000601a8001004e008ca0a83388003009c01a80231bee0d1c16385a704ae08bc1f48159000100d6013803500460a7c02e878104f64cd4009800b0bc607a410c825306060bec8508687056a13ac2778491196a029209ec0271e1e437c6f9405d804e0a7c01a802311de1af415e8043092a017414080011e1e38847ab8f53053a04f214fc027004619dc1cc88ef0d7a0af4021805d053e0e5a1ccc02700461e0499a8261000104f601383c902790e5e1408312872b009c7a64391980e00b457b438d804e39b2123c24703c90e261c28389148d0e2e5bd803715910e1e01391ae850f009c7a240e5804e039209ecedb027a0a1a1bfc6d522c10dd61b7802706e609f476d4373804e365a1b7c0271e1d0d960138eda86c719bc3424319804e0c62039c02700860c1403942db891e011416d42a5808a0972012c7210e4a1cac3c982a500490cc601e8331053a169410c435f804e4c6a0a8c02702a10d760138f5286b7009c35e433f804e0cfc7064359804e37da1abc02700e507d601381f48217009c0854289804e0d1a05ac289016a3a121aac231003a08da133c48f008a099a1a3c3471e1d0d4e2c2938d08be1fca1a8c291127a00dc0168c1b076e0db208ac55f0dd1044e0898d9b1ebe10c47b24113822636642198f60822710b408a4111854e0b4a002c111000a044a162c5a705890d2e6568477072a3cca128cc7b0a920942170c30505c10ac6523802d1529063615881ef03190ac61588ab8868f0b6419ec0271be50b6616c8339804e3d62060c0c11f650cde5c6803715a50cce120824500e50cc614e858a865f1b641974047944e28ac09d8046865f284c5148a27027641544f64323807a4732093c12719950c8602182da86330e4c0018f24861f14742938453221d0b5609186fe8347068c5c6422f808607a20d7ce97221a3b0a07ccf051afe3c2464c8ec480cb238401b8984808f49a40f8403b853e097a01ac027004606bc47781af004618b401d8205004e00d4011403b873e00ec1df83e3004615f40238064807718b40d7802300760e7c10285e305d900ee07c862d0046178c10282d50076453c117403b8c5a00ec2f181af061d00ee011803b04090c3e01182ed804e4cd216ac02705aa18b401182ed040a178c0d7879685db0b5431682ed061e009c005864903d203e60d780f8861f009c1f442d58046009c0d788ee829b3bbc0a68f0683d3008c1c58218808f07a402341af80460c3ca6e815905aa009c1f481af0d790c3e0138000861b15dc2ba8b1a82eb05d424340698a36147c034430b8c5a178c10242f9892a537217bc67d03e90bd61d883d50f6a1ef4823907124f2410a179c5351c8a504a031c24300c50bb6101802285d3091c34880fc8403449c49e41f59b8a0802008c193002104de94081f4818b095417784a281570384145807280eb02ac6e98e0b026e3bf202dc05b002d00d62f19334805300a46d080c5006a353a014c075005109ce6ca8d7f05ae35b2114c19301fa186c34141ff9f5607920d1c02d1595) (ReplayFast.packedGroup 6 0x2c6a00fc0df06c2007c03280fb05262c844008b1b0466094407f81a321fa13b49a540ff8c12133c58884e3053103ee06f8361003e08940178b1b15e62dbc43290712862507c58893d50345037e2288b1b01be168207cd39908a1007e528819f08a20dec57983a9003e00ec035845116360f4429a874c803f114457983a914a2067c1bd8b1b046205bc29a811f24360d8416486f9121a2184432856f213a41c458881c30b3203cc00f40ab844e02aa07bc6170c3606e4057408384fe0a0c04183b481cb15040d140d7854e0af2069c1fb03fa0d5a05ec07d03ae062205ac3c71b3d02ae1ab85ad0b6e16cc1ad8192814b06141324081816a06ba039c1130841017600e8e3a80870bec0e6403b81a600ec0218045093606dc2f0853d057603fc05c80bd00ba01cc290841b087e035ca5a80f680e7034c01d8043093653740db853d00ba25e4409825f01c90176069803b008606dc24d84f10641014e23d80371629010e021803b01a607cc0d184f105ca0392021c03b01a600bc0218057016e0a2c072404380760be4069403b80ba014c06980a5086e010c01d832f00e6068a029c053040a034c24794dc80bb034c0528437008600ec0298205005e03ec16d848f04ce0cfc09c82b48087034c052804300a60814a6e828b04ae09742498f6f0672034c029848f053e0814017833f027202942378081053601741d885dd004e02ac2138163062502ae1a183688103034c07d80f880e7034c029820509d65372029c205005e0ce40698057016e014c145825d015609cc0228073028a0f7c1ec8c8505fa1f0c0c48e390761014e152842501a608140178057016e0ce41d58da103aa0c6c16682c3058a0efc18283db05fa0e9402991b50efa1dfc39287f901020b2c1cc829b07290a960698205005e015c05b81a3054a0a2c0ea42a5840a0a9401780d300ae02dc0a2828b04e50a96017805701a60a941c842b1856210f2102c2d701a6081400e83e306660b940d1429f868e0b3414f42e582a217bc12f42d789de08160698333105e0d62069c0d30511052630a81a281a7034c1fd40f78c52081206bc55d0c56052417240d381ae034c07b84f105ae068c199874503e503de7e0816481af0dcc06b81a301a619f40b282fd0c3a0dbc1b2827d0195035e0f98425003a1d1407240d3805e10241cb8347074203dc18e80d301ae0ce422d82d7891a19f41d142b5867209cc166940f053d03ee098815129ba0be4275833903460b5c16682b501f50ece27581a2864300bc1b78373066604e41908172874713ac20081a2865f0d1c19783b4856b0ad412b829e856b095c15a843107c10e5e1d983a3075605041cb43a3828a04fc1d143b3868e36840a183a083330d3c0cc41339b02375c0998e0e86d30da41dc43af860204da0b0c161075d039e07382fd075f3534017439f87260b7214ac51f28e107261c98837039e082c0e440fb84e603ec21883ca8107020c1f44283852a0a0c1d8427f87660a0413f839e865f10c41ef423587560ed421583de83e70ebc20041f189e2068a0c3c10d03e504ee10f8392812302440d140478832068a017c02f008e00dc4f2889513c100be0c384810a66115c245813b03e20cbc23f81a1005d061e01b89e102764e640f8413b827600dc4f08235018614cc09d8037030e278a1a5c34b07991286156839287131a0c18280e0800300041c4435180020d4218cc00106310d560008354831b00040c6449f8002328a158c001056104ee000813a808f0004023432f80020cba032c00100c90d860008360809b000402640038002000a1b6c00106d9104e0008412819b00040664079800201e2100c00104010a66000829884130004104429380020a4a148c001052108d6000823483e300040f84155800205521fcc00107f10de60008378893b00046594233800208ca24cc00112fd125e000897a891700044424487800225f2118c001046108b6000822c890b000460644818002289a23fc001145111f60008afa88f7000460944798002306223ac001152911ce0008ae888e300044a944698002253a231c00117bd11860008a8088bf00044a8445d80022bf222dc00115f1115e00089d888ab0004523445180022bfa227c001160111360008b40887b000452d439380020e4a216c0011835105e0008be687e300045f243c79ec610b47b341b985d206e21c3c24304820b8640682b301950b1e20b81a2833b0074106911b0d4a03f200ec19d093600742b485630abe0a141fd419d833a0a2212ac001078d067624786850cce0b1c1ac4181804e126c038401d87e200740008181090d00761f880e507e2123412a843d033a007417090a105560fec0b280bf04ed0b8600082e107f506761f88497091a095412083870d4a4bb40ce4387a17e0e1a1f8c43d0511095621e825507e212340fa43f1887a095422683f1090e13da226c255087a039426b443d887a126c1ac80bb04ed10f624484990ad610de0008180886b0004580802d1835027604e81a2884f1a3c34a81c482a30544210c4550345107e0008aef006e2f8220bce7b1cf210ac73a40a18142068a205c54b01950cde10f82b6855300041be82a8845f0ea411742a987060ac2117c37d045d0a3e42394ea850f09240fa4237855220120ecc66f0815037e33783c51dca037a0d1c28f006e07640d18b0883b3)))) (q (q (ReplayFast.packedGroup 6 0x30c00f85790d8e46ec77581ad0ec2031c15c90371f520382016c53f0ae600b401b85331042200440187ab205a453c00f8025031a3e1c17186c71b4a500434c817b018e18e4020850923b6084c07081f50572012c2f4839b01c60cb412c81c502f208640198223045a074c01081f1023a00a2020c10f004900160d88005005a05a2002c13d006e05fc1b783bb02e2104c08f817304e214ec020801f092e12644808329086a1e3c3c587950d861c3c3998005030a1be407a8861047e1e9c8e78059059d061608f890106a105fe0d8816d82de00ca09ec1b1063102f605e828c80df178c169404182e2104c8b48041006e05c42098025086a1b340d88351072605b2020c03702e2104c01284350016087c020835116de21843d38c77027a0b3a020c0410016087c037815901a9010601b81710826009421a8b6f10c2427494a8171082600dc037811f0016121c0b080ef01d201042b481ec80df00dc0b88413004a45a421a8b6f10c2427403741718362081c0b4c2310065014e26d80528237065c0d140d7891a038a017c38d0236035c0a2802e82cb19c4093416388b6132423e414386ae126c09b4133817608ca08dcd411ab200bc0a18d6081af035c01741078176310a082c18b034a077a036ce630049017626b805d041900960368473004a0db4016818502ca05c40d881048087048c021402586da063c0368473005a11340d0818d004a4c7c0818107083e47b474f8192816700ac29680a703a9021e0f88420804b00cc0a980250166040c0c2945506d900960198153030a021c01d836d00da11cc0c680250a6620846e58367100a031c0bd87ef01f207c4892853f01960f741c54025810e00cc0a9837700da0634239818503420db42c185331042372c4008805018e1fbc07c86bf004a0d1c1de87ed085207c2012c36d00da11cc0a98185031a021c01d81b106e6068429988211b964c7c40287ef204200941a040b380da11ca043c09d0136032c036847306da14c4a70942280f3039404e81dc80db00dc1b6837d00da007c061820127ce05fa036c36d010e0df42998079275a01b440586990f7e065469483d7057e1052043c25700f2069c0a980870442007c1b68351292e05fa043c07904ae054c1b685330166069c2be8d37043607dc0fc822b00421a6408d808726f605a442284c7044a41c4981819280f3063c1b6837b033e14d43cc817f0186007ca0982f302c6091c0368801100a05ec035869920b61fbc84e807929d60cb4303813284af0db49cc81848437069c08f821a84430f1408f8220808f011c261425182fa00840d591e6849703e4017811f0461091e01d806b02c504c609894da814f04c40534239826217d2119c1310b3504be098812e845b04c4119416f826205ba0b5c131045900be0b5802e82cf059c017416982d200ba0f8c1f1005d027e04f802e8117022c017409d813a00ba079c0f3005d0896277802e82af055c017415d82ba00ba0a7c14f005d057e0af802e812b0254017411f823e00ba044c089005d046e08d802e823b047401740e981d200ba077c0ef005d03ae075802e82b305640174087810e00ba0a9c225005d024e049802e822f045c017413f82a600ba012c13f0049029600580a48457002c160421d861608aa011c023047908562b7830c81a3002c06842138482091a053c425014d068e22c81a28413114c0d142058886068a101c445034507ae1fe81a283d30ffc0d141e7888e068a0eac4410345073630e81a2813f027c0d141c38c32068a0e0c4490345022e04581a2811f023c0d140998132068a0d7c53d034506ae20e81a2832f106c0d1419388c600dc576418f88c200dc5224185847211320bfc1eb082d05c62348037118902ce059845e82cb11c401b88c88087090c0214163a82614d40cf837b0ea104164278805213a1fbc400905b035606842b981c1041205fc017810502e1056e1ee80208283064c341409b813600ba037c06f2366068a09ec60704c60b82099cf9706e2063c06541118266044409c813f1b5504466a381351aa503ee00586ab04c900a601480f982ca00ba06ac1f5017f002c06a40198bfe1a0a005c00b0afa006414b835880330a24005c00b005e006407c862d040602fc09e40f987f60066327801881af35646dd81411b690066a6e800b8226002c07d801905d9013e17e82e08033013c2f180d7003200ea06bc1a3009e178c038800b07f607a43168611019600ec0af811125da0614193407b8426070a027c07b03ea079c2f3804f01ae13c41c4832302ca027c10c40d780f602a607f81f4809f01ec0fa80a90016068c3a281af009e03fc0b1404f8856013a054c07b003a4eca03dc0fb001701ec225807b001602a4417810a815301ec00580eb089609dc10e407b8c9e002c01d815b007202a41ad85e3057a027c13080d726ba0b1a005c00b032d006604f82d2801710dc72984030bc601c42be828504f61b9c005801901f201ea0e1c215042e04220dbc45b09b211720d7c3e505b20f7a0b1c3b505b20faa089c33301ff098401d40fb82b200ea07cc26102220c9a032c03716263344576404f806a057c16b401f803e00dc23c93bb003e00dc178829323760fc200fc01f01be0d8200fcb1b003e0d24228401f88a203e4149801f00ca2bcc29f824b019e0ddc0658d252876013c1fc40f981f2) (ReplayFast.packedGroup 6 0x90c027807d000202ac065826d04d6017c031822304761a0c151814700a9018e03e824301fa050c18a80b700c6310c0a7833500d9017e00080ab048609b4135804f026e088c17e802905420154175812a80ab06e40df4047813e03e201bc0830486013c03e80010156032c136826b01fa017c17d81370286011404780e9006e1a3c04c4037860e0bec09b804500fa050c07180470b1e01e401b80548133090c13680fd0d2a06ec01bc2a1006d023e02280010156090c07e8021028e0cd48bf405f809e01f400080ab048609b407e80db00be1a440478045007e039a047c26b04860084280917e80bf036c136804f00fa0004055824301fa026405c805f007e0a8417581be80bf0004027807d0156090c13680fd013202e406d826b011e017c060804501cf04dc17e811101f10306121810100f6030206dc12504460c52060c243037a047c17e8c43026d017e1218001028607a411182fd00bd023e027807d0002023c15181bf00920bac07182230285023e00082b7009e1a0c03e838f041a038c022808f02de092a05cc26b0b1e090c03e86970a3a14ac293820b0376075c02482a10d0606cc0d1817501c5026602780010d2a1a3c0dd82a305420f0c1e783b707ce0f241e084331901020e121804f00fa000405583a7019609b41a8812301e101f62f0941080f3011462180b908d9015627e84ff037d013e02a82050406000404c804f00020264113808300aa0814101807d056601e40608043848a010a03cc09900aa080c102800100fa0acc17d808300f20d4411d811081af39646af81391bf901f603e80ca813301f40418055040a080c06b80cb258e02640b740d78002199409b407d80020154101820500f9023e0738136810707c402ac001006601540ae815f02ae04dc03881f5011e012417b82e105f6052c1a88082818307f403c405581ae00cc11680c1008a101c11c812d00a9035e01f80c1811e01e6000818300f102f600081f4811f178406b40839d7637d47118f691b3e02c4090407983ea0d5c022810680970bfc170402d817a092a011c02900ae03ca00cc9a70049004e1c2831f050100060008023048200642f4804b01c606540168153043e032c0d381af086e01e40f0833b01b60154621837306de004c13e813926ae381a03cc0cb0bd2012c07181af26224d6c0e9808f010500b60d3802d00f1008e0198019000206542f4804b01c606bc07d8241004608b4060860703e2046c0d1852723ba06642ae8193222e0502060c01f043e032c05983850182104c5b98024818314cc11b930a816705cc29991532615000610f813b000101660b48025078a08ba000c0cb0002036200cc01906aa00ca00cc0c1020607041018019049e1a2200cc0c10206070404e82030af617a4025853f043e10dc12082ef094a1314232846700b209a40d283350166006407e41038af6012c85f8699043e14fc0c68195229e03040358025086e0fd4065801f0c22040c079815b02ee041423382ef044a12920bbc6110a6e01ac0e3840d08721f5442183810d71056e29b8d0f0d6e054c41d8843108a3ee43ea907108724c2c28a8173206a104a081c0cb0c2214dc29f818d0d6e2114838941f0321030629f80c1030a06540c681db03c2069c11640c1843e012c177857b0a7e009421b824101821a1408180e101e605dc235818f045a085c1f9833b26fd040e11e81028183012c177853f086e090424780e1018206340c5815a83270d3c217419182e60e1406c41058a7e0414025853f048200840d4818d192d063e0ee834d03c506361a7834d20f5062e29f81a9217e06541a781e0830b03cc112805c82c70df40c240e581ca08c2002c00502c5037e00280de830f00140db4001800a00020c2c005093d032600280c8809b00140264121800a04820bfc0051c9905ee0028d8a82f3001423e4173800a11720b8c00508b505860028454827b0014227410f800a2c72081c305005103d6029822d0719014e2688052819f08b401940c7884614b205ec16f01d902661c780bc80b3026402c408fa6ae20dc04781a2817b028419b409181de0a1a046c2ff0311021614882550169017e0be8f7f021202441284059811e0082020c2231885006e2d285a90021003e00d800f188601c201bc057072e0494621402d834e2f04072802d1a3607740c88c4300a20582016c1a71782039404c808f188604040c38021075e0b9c0824023845a0272004c30306ad00160048037000a11d4158843b0049002601680090046104c01b914f003e40fc020842c8047069c3ff809b006e453c29f8487019e031c8a7801f004a1b1c0f78579034e1ffc050808d013600dc29f8fed071e065424383c5090606cc084847b22fe040c20784d100460fb41e0839906a60dac24283a50af60bf414e81431969008e0ca82390af6435465a8345003a060a004c02d00b2104c0198037090e03d40a980cb001200ec0e983f6801319bc1e28153034e032c02f81d3021e02f400480130252066c02a808500ae157c0118c43030632d205ec1b3049202f2087c01505ce02f202fc195034e163c29f81e100be0054006917f26ae029c0418311038249dc0e1822705d2142202fc2d10492014402f81b281eb453c0198153018f00dc21a801f0af200941a881ef16de0dbc75b807680b300dc016802500822f0c2164041804a)) (q (ReplayFast.packedGroup 6 0x9ba002c027000600ec00680e901de053c0108017000a09ac03f85a903f6176416e801b073d0016001800d029e00ec07780e9004e005c0ae8165000a007403f821f06ae0d8c3428351060602d200ec03b0b5207ec30d85d9073d0016009803b05be032c03f85a903f6176400d8e8900460e14002401b839e07fa00bc66b0bf617f42fc801d06250036001803b00e2006c00680e103ea087c03f85fb0bfa17e400b8223012200760098041004201a466081cb0461005e001803b03ea087c21b801702a60c6200bc231034a14fc93b400d83e6000e09f815902be0034001802d02c6005c0158f391bce007479a402b802600040039311026e0bfc205401d9c3202c478080c9006211dc79d93530cee179413a94650625000e006815902c6000c192801783a60e4a001c00d02c6056409f802b003a19ac00180e105fe0c0c0fa815f005e0d4400b402f83a604ea001c01301c20c0c19881f500e24c442ee826100fe088c04e808b00423dfc14884a100063bec7958f2702f6377a00ec01302b200ac09f815f0d06181c98883510bca0c5c12a8153055212841a5849d191e0332006c00d0136057c00e84a10d0d007606c837d07060582006c013013e05640af8671001a0a9c017801d08220012017c21f001b004c04a8089013e00ac0ac8071027e057c0fa81370cee0c0c176822303fa00840718f7f05220032015c025027e05640af802b013619bc0388231078a4444154802f053a0a8412d402b8186037c065802b013a14dc308828f016500ae00980cb0cde030c09f815f00d60e4c0b483c525ae01640b8816102f205cc10a802a805f19bc18a8317044e09b402185a9045100ae265908a803b004c005814d06be087401a40179d9e385477d8f2900ea33d2009c02b002e004c1068688802f00bc015801d00261084019801703a6028406580370145005e01b801702de0e7201bc02b003a004c0178421002e0c6c06580a102d900be00e8013005608d40178017063a05cc26d91d5100640dc012802f002e0c740b98571003a00ac363803b0dc200dc31c82cd094604cc1624037807a00e41af402f805e007a009c013007e0e4c009803703a600ca01bc373002e00ac1ae814506dd004e017801f0c0e005c01f80cb002605cc2b88533006e454c2c9403782e600dc00b84d3128a05e201fc037002e073401f894500a500fe00b804502de073429b80250c0e00fc0e6802f003e181c97588050fde14fc06e4045839a009429b86070056005c1c684db007f0a3c0b94037819e005a017c017229e05b2015c01702da00bc2498cb50056013a017c0330056005c116804f041a03841e983b302de00dc2558129060a1a042048373005e00fa01bc22d074e00da01fc331014d00de1b7833d026a01da017c2ab03e900ae00b802b091a124465a816c80570a240158279007500ae24a8358802f089400b802f007600cc118809b005600ec0658231049a027404980c50c220fba017c017003a002c00f802f023e009401d86c7013e026c04480950a6e00dc251807100ba059c31c807b280207640b9810f02aa423a01bc11f01d6056408681d1004209041ad402f823e00ac00b8689066600bc15e8028805f1a24016c06f0665005e1068016805700ac089820c8057005c015802d00760564085402d81fe005a015c0a9002f03cc05e84a2801b388c7b48df51ece05fc7b14007809e1a1c0038271009e01f400080ab002e4c44006802b048603f4016802f0a4a0a52017c271086e3eb2016c6930d1a07940dd84ff217e0e4a015c0010311008e0408252801b0034027807d002e038c0a44017809e0834342400d800e013c000803f00c60622003c0cb000202ac027807d000e3b94011802d002e00340ce806c802f008c01b80cb000202ac027800706220c5c0158223062e3b94188802f00a2005c0938041023a03d40f5402f808a0e5c04b824a805b00dc06580010156013c00383111dca0c5c011802b055e088c0178049008e079c29f8055008a00b202ac051002e049c1188057023901260248051002e049c08e8055008207ac02bc053071901560e7816a808f088c027907b0082011416f802c8083014400b811d045a310c076402f800202ac027807d006e001c1888ee5062e032c011802b04460034020806d002a15ec28390d50a360de41188e37005e04bc0794041802a051a015c03f055a016c057850101ed008e0278686800f001c01b804f0002032c01580230082050c079830100ad01060158023008a0004170804f00fa01b2015c04f00564c44343402b807e163c027807d000202ac0a18181237a088c0be8041055a00ac93b806101fa072c346869303750106027820d0d05008e027800103ea010409b4007806e013c00080cb000e011c0a183010045011e000800705c2013c03e80550602011c014405585c201f409b8047808a01b2020c23b060200a2003c04f00fa000401f8007026e0c0402080e3008e02840b58e0080830004003820d03e9001e027807d000202ac020814309361224180868309820ab4003802b89f213ec0df400783d6060401f825501e61634091802b000e04c40d29277018d010601f804f00fa038c9a1809f00820c4a01bc001009e018c02a803701960004055826d009e01f4121825502320b52036c0e30399018e022803f00bf04dc17e802880ab) (q (ReplayFast.packedGroup 4 0x19bc1954003819e000601980250002000c01d40018026004400685af0b7616cc00280a50002001c32c866f0cee19c40268009041d00460018017001a0b8400a805f01de03a400882e100be0e1c337840505fe0c241f9833506a200840338072802b013c00a40178006000400a400d800600ec0068387002e445c06981fb0095005e001800d0076001c00ac401010d00460038150801b000c01d8015029e01c4008866b0019005600a80270cee419a00ac0030076005410f86170c3602ac07e4015800600ec0658015222e034c0fd808c802b000c01d800d800e0016001803b000a07c40e6814903860c3c0068017005202440138015007603a401081ab035e082200ac003039a032c00a8c2d06e9005e04880270006045c08e811f029e008411880e5002207d419a83dd04d215a40c9400d8026032c001803b086e02fc1088677001a047c0a78071002221240c4821d06220dfc12a400d8052419c11d824f01fa0c4c0e4828c800b000c0f980030076003407480ef029e181c0138005002a005c00d815305be032c0a7815d000602140099371105e062200dc0130a6e08c40be8109074e0f1415486bf10762114823907121e21274840810e802f00540138003002e08c40be810905f60eb461640178bfa00540d280170ffe01fa00bc5fd0c36) (ReplayFast.packedGroup 3 0x4c0028171000604f400081730ade0062000c013000a061c0004005800a03ec00f4005804a1b1c00280032852043a002c37d00260004001800510762114823907128620192002c53325a2001c299800505ea000418e800a800b004c0008003093a1364a1888030fb640dc002800900170c7c10f80ca8013000c1a88008800f001c45640098026000400183d50f7a4f2c83894310939001e34c85330026000400183512762007c05f811501aa034405d8c4300720b8417d82fd01ae08b4255816e800b000400593a7003d000e0098003228e02b4000800f036a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35197 : (runProg 6 (evenMask 217) (s35197,get4 s35197 0) p35197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h87 h88 h90 h91 h93 h106 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s35197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4798,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u106 Z1771 106),(R (R Z5746 u93 93) u112 112),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2614 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z165,(R Z4007 u93 93),Z165,Z165⟩,⟨Z997,(R Z5002 u93 93),Z997,Z997⟩,⟨Z1964,Z6184,Z1964,Z1964⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4234 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1188 87),(R Z5156 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u106 Z2201 106),(R Z6569 u30 30),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R Z3260 u128 128),(R (R (R Z7651 u64 64) u88 88) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4572 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5366 u93 93),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨Z2382,(R Z6821 u88 88),Z2382,Z2382⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z775,Z4859,Z775,Z775⟩,⟨(R u107 Z1828 107),(R Z5797 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,(R Z4078 u93 93),Z187,Z187⟩,⟨Z1023,(R Z5031 u112 112),Z1023,Z1023⟩,⟨Z1991,(R Z6265 u16 16),Z1991,Z1991⟩,⟨(R u106 Z2978 106),(R Z7429 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z335,Z4306,Z335,Z335⟩,⟨(R Z1222 u23 23),Z5193,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2235 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3352,(R Z7735 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4642,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1560,Z5396,Z1560,Z1560⟩,⟨(R u49 Z2497 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,Z5960,Z1867,Z1867⟩,⟨(R Z2757 u56 56),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4130 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1071 87),(R (R Z5068 u78 78) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2046,Z6388,Z2046,Z2046⟩,⟨Z3105,(R Z7492 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z366,(R Z4351 u112 112),Z366,Z366⟩,⟨(R u90 Z1339 90),(R Z5258 u93 93),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2277 107),(R Z6715 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3415,(R Z7771 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R Z588 u16 16),Z4734,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5468 u112 112),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2522,Z6933,Z2522,Z2522⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z4936,Z932,Z932⟩,⟨(R u45 Z1899 45),(R Z6040 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z270,(R Z4182 u78 78),Z270,Z270⟩,⟨Z1128,(R Z5095 u78 78),Z1128,Z1128⟩,⟨(R u120 Z2078 120),(R Z6464 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7565 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4528 u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1357 90),Z5290,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2320 109),(R Z6773 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,Z7798,Z3462,Z3462⟩⟩,⟨⟨Z615,(R (R Z4763 u78 78) u112 112),Z615,Z615⟩,⟨(R Z1672 u88 88),(R Z5710 u93 93),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2554 113),Z6994,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4805,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u106 Z1777 106),Z5759,(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u60 Z2636 60),(R Z7098 u30 30),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z173,Z4018,Z173,Z173⟩,⟨Z1001,(R (R Z5007 u93 93) u112 112),Z1001,Z1001⟩,⟨Z1976,Z6220,Z1976,Z1976⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7405,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z315,Z4248,Z315,Z315⟩,⟨(R u87 Z1192 87),(R Z5163 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u106 (R Z2205 u105 105) 106),(R Z6577 u30 30),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z3317,(R (R Z7655 u30 30) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4584,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u60 Z1433 60),Z5373,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6843,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4866,Z811,Z811⟩,⟨Z1847,(R Z5810 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z7180 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,Z4084,Z191,Z191⟩,⟨Z1030,Z5040,Z1030,Z1030⟩,⟨Z1995,(R Z6284 u16 16),Z1995,Z1995⟩,⟨(R u90 Z2990 90),Z7447,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4327 u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5200,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2239 107),Z6640,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3372,Z7743,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z547 107),Z4668,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1573 27),(R Z5411 u112 112),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2508 113),Z6891,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,(R Z4912 u78 78),Z883,Z883⟩,⟨Z1879,(R Z5984 u88 88),Z1879,Z1879⟩,⟨(R u120 Z2771 120),(R (R Z7323 u16 16) u30 30),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z249,(R (R Z4147 u78 78) u93 93),Z249,Z249⟩,⟨Z1096,(R (R Z5077 u78 78) u93 93),Z1096,Z1096⟩,⟨Z2050,Z6420,Z2050,Z2050⟩,⟨(R u45 Z3117 45),(R Z7507 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z375 u16 16),Z4363,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1345 90),(R (R Z5263 u93 93) u112 112),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2301 45),Z6725,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,(R Z7777 u30 30),Z3432,Z3432⟩⟩,⟨⟨Z597,Z4743,Z597,Z597⟩,⟨Z1625,(R Z5476 u112 112),Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3637⟩⟩,⟨⟨⟨Z139,(R Z3930 u93 93),Z139,Z139⟩,⟨(R Z959 u23 23),Z4943,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),Z6076,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2818 120),(R Z7356 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z276,(R Z4188 u78 78),Z276,Z276⟩,⟨Z1138,(R (R Z5138 u78 78) u93 93),Z1138,Z1138⟩,⟨(R u120 Z2085 120),(R Z6480 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z3205 u128 128),(R Z7588 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4548 u93 93),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1362 27),(R Z5305 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2327 109),(R Z6781 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3467,(R (R Z7811 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u45 Z622 45),Z4769,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z5717 u93 93),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z7001 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,Z4812,Z750,Z750⟩,⟨(R u43 Z1801 43),Z5767,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u60 Z2648 60),(R Z7112 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z177,Z4042,Z177,Z177⟩,⟨Z1005,Z5013,Z1005,Z1005⟩,⟨Z1983,(R (R Z6245 u16 16) u88 88),Z1983,Z1983⟩,⟨(R u113 Z2928 113),(R Z7414 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4271 u93 93),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5170 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2216 43),(R Z6589 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3323,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u90 Z499 90),Z4596,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1456,Z5381,Z1456,Z1456⟩,⟨(R Z2456 u64 64),(R Z6850 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z4878 u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1853,(R Z5830 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7294 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4102 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z5056,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2012,(R Z6316 u30 30),Z2012,Z2012⟩,⟨(R u107 Z3042 107),(R Z7454 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z353,Z4331,Z353,Z353⟩,⟨(R u27 Z1267 27),Z5207,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2247 43),Z6657,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3380,Z7748,Z3380,Z3380⟩⟩,⟨⟨Z565,(R Z4705 u112 112),Z565,Z565⟩,⟨(R u27 Z1579 27),(R Z5456 u93 93),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2513 113),(R Z6917 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u26 26),(R Z4919 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1884,(R Z5996 u30 30),Z1884,Z1884⟩,⟨(R u120 Z2775 120),(R Z7330 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z260,(R Z4151 u78 78),Z260,Z260⟩,⟨Z1102,(R Z5081 u78 78),Z1102,Z1102⟩,⟨Z2056,Z6436,Z2056,Z2056⟩,⟨(R u109 Z3137 109),Z7525,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z383,(R Z4514 u93 93),Z383,Z383⟩,⟨(R u90 Z1349 90),Z5269,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2309 45),(R Z6739 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R Z7784 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z605,(R Z4751 u78 78),Z605,Z605⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5486,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z6963,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3652⟩⟩,⟨⟨⟨Z152,Z3974,Z152,Z152⟩,⟨Z989,(R Z4955 u93 93),Z989,Z989⟩,⟨Z1946,(R (R Z6100 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z286,(R Z4211 u93 93),Z286,Z286⟩,⟨(R Z1142 u88 88),(R (R (R Z5143 u78 78) u93 93) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2094 120),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3209,(R Z7600 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z420 1),Z4556,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u27 Z1384 27) u59 59),Z5317,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2332 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3493⟩,⟨⟨(R u45 Z631 45),Z4782,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5725 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7005 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R Z4852 u93 93),Z758,Z758⟩,⟨(R u107 Z1815 107),(R Z5781 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2666 120),(R (R Z7136 u64 64) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z182,Z4056,Z182,Z182⟩,⟨Z1009,Z5020,Z1009,Z1009⟩,⟨Z1987,(R Z6256 u16 16),Z1987,Z1987⟩,⟨Z2946,(R (R Z7425 u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z330,Z4284,Z330,Z330⟩,⟨Z1212,(R Z5177 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2227 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3327,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R Z1490 u30 30),Z5388,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6856,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4896 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,(R Z5846 u112 112),Z1861,Z1861⟩,⟨Z2734,(R Z7303 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,(R Z5063 u78 78),Z1042,Z1042⟩,⟨Z2021,(R Z6368 u30 30),Z2021,Z2021⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z359,Z4339,Z359,Z359⟩,⟨(R u90 Z1334 90),Z5214,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2251 43),(R (R Z6685 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3395,(R (R Z7758 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z579,Z4729,Z579,Z579⟩,⟨Z1588,(R Z5463 u93 93),Z1588,Z1588⟩,⟨(R u113 Z2518 113),(R Z6924 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z923 90),(R Z4926 u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1888,Z6024,Z1888,Z1888⟩,⟨Z2787,(R (R Z7335 u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z265,(R Z4160 u78 78),Z265,Z265⟩,⟨Z1111,(R (R Z5091 u78 78) u93 93),Z1111,Z1111⟩,⟨Z2064,(R Z6456 u88 88),Z2064,Z2064⟩,⟨Z3158,(R Z7534 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z390,(R Z4521 u93 93),Z390,Z390⟩,⟨(R u90 Z1353 90),Z5276,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2313 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z611,(R Z4758 u78 78),Z611,Z611⟩,⟨Z1652,(R Z5502 u112 112),Z1652,Z1652⟩,⟨(R u113 Z2550 113),(R Z6976 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩,⟨⟨⟨Z160,Z3990,Z160,Z160⟩,⟨Z993,Z4959,Z993,Z993⟩,⟨Z1957,Z6132,Z1957,Z1957⟩,⟨(R u120 Z2869 120),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4222,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u88 88),(R Z5149 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2195 106),(R Z6536 u30 30),(R u106 Z2195 106),(R u106 Z2195 106)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7643 u30 30) u88 88),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R Z455 u105 105),Z4564,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u27 Z1418 27),Z5326,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2339 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3500⟩,⟨⟨(R u109 Z659 109),Z4789,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1755 u42 42),(R (R Z5733 u93 93) u112 112),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2603 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4802 u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u106 Z1772 106),(R Z5752 u93 93),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2616 113),(R Z7070 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z166,(R Z4008 u93 93),Z166,Z166⟩,⟨Z998,(R Z5003 u93 93),Z998,Z998⟩,⟨Z1965,(R Z6188 u88 88),Z1965,Z1965⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7399 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z300,(R Z4235 u112 112),Z300,Z300⟩,⟨(R u87 Z1189 87),(R Z5157 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R Z6571 u30 30),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R Z3261 u128 128),(R (R Z7652 u30 30) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z481 u42 42),Z4581,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R Z5368 u93 93) u112 112),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6824 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z776,Z4860,Z776,Z776⟩,⟨Z1833,Z5800,Z1833,Z1833⟩,⟨(R u49 Z2687 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z188,(R Z4079 u93 93),Z188,Z188⟩,⟨Z1024,Z5034,Z1024,Z1024⟩,⟨Z1992,(R Z6269 u16 16),Z1992,Z1992⟩,⟨(R u90 Z2979 90),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u87 Z336 87),Z4308,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5197 u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2236 107),Z6629,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3353,(R Z7736 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4644,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u90 Z1563 90),(R Z5398 u112 112),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2505 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,Z5964,Z1875,Z1875⟩,⟨(R u120 Z2762 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4132 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),(R Z5071 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2047,(R Z6401 u88 88),Z2047,Z2047⟩,⟨(R u45 Z3108 45),(R Z7502 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z369,(R Z4352 u112 112),Z369,Z369⟩,⟨(R u90 Z1341 90),(R Z5259 u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2298 45),(R Z6719 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,(R Z7773 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R Z590 u16 16),Z4736,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1608,Z5471,Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R Z6934 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z4937,Z936,Z936⟩,⟨(R u109 Z1918 109),Z6048,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2815 120),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z271,(R Z4183 u78 78),Z271,Z271⟩,⟨Z1129,(R (R Z5097 u78 78) u112 112),Z1129,Z1129⟩,⟨Z2079,(R Z6468 u88 88),Z2079,Z2079⟩,⟨(R Z3183 u30 30),(R Z7568 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z401,(R (R Z4534 u93 93) u112 112),Z401,Z401⟩,⟨(R u90 Z1358 90),Z5291,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2321 109),(R Z6774 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R (R Z7802 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z616,(R Z4766 u78 78),Z616,Z616⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z5712 u93 93) u112 112),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2555 113),Z6995,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4806,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,Z5760,Z1780,Z1780⟩,⟨(R u60 Z2637 60),(R Z7108 u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z174,Z4020,Z174,Z174⟩,⟨Z1002,(R Z5010 u93 93),Z1002,Z1002⟩,⟨Z1979,(R Z6236 u16 16),Z1979,Z1979⟩,⟨(R u49 Z2902 49),Z7406,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z318,Z4252,Z318,Z318⟩,⟨(R u87 Z1193 87),(R Z5164 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z6580 u30 30),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z3318,(R (R Z7656 u30 30) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z488 90),Z4586,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1450 90),Z5374,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z820,Z4867,Z820,Z820⟩,⟨Z1849,Z5816,Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z7249,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z192,Z4092,Z192,Z192⟩,⟨Z1031,Z5041,Z1031,Z1031⟩,⟨Z1996,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1996,Z1996⟩,⟨(R u106 (R u90 Z2991 90) 106),Z7448,(R u106 (R u90 Z2991 90) 106),(R u106 (R u90 Z2991 90) 106)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4328 u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1227 u56 56),Z5201,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2240 107),Z6644,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3373,Z7744,Z3373,Z3373⟩⟩,⟨⟨(R u107 Z551 107),Z4672,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,Z5417,Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z904 u26 26),(R Z4913 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1881,Z5988,Z1881,Z1881⟩,⟨(R u120 Z2772 120),(R Z7325 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z251,(R (R Z4148 u78 78) u93 93),Z251,Z251⟩,⟨Z1098,(R Z5078 u78 78),Z1098,Z1098⟩,⟨Z2051,Z6424,Z2051,Z2051⟩,⟨(R u45 Z3119 45),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z377 u16 16),Z4364,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1346 90),(R Z5266 u93 93),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2306 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3433,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z599,(R Z4746 u112 112),Z599,Z599⟩,⟨Z1630,Z5479,Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z6959 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,⟨(R u87 Z968 87),(R Z4947 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1931 109),Z6084,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z277,Z4190,Z277,Z277⟩,⟨Z1139,(R (R Z5139 u78 78) u93 93),Z1139,Z1139⟩,⟨(R u120 Z2087 120),(R Z6481 u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z3206 u128 128),(R Z7597 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4551 u93 93),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1365 27),(R Z5306 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R Z2328 u105 105) 109),Z6783,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,Z3488⟩,⟨⟨(R u45 Z625 45),(R Z4773 u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1678,(R (R Z5720 u93 93) u112 112),Z1678,Z1678⟩,⟨Z2574,(R Z7002 u30 30),Z2574,Z2574⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,(R Z4849 u93 93),Z751,Z751⟩,⟨(R u43 Z1802 43),(R Z5769 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2651 u56 56),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z178,Z4044,Z178,Z178⟩,⟨Z1006,Z5014,Z1006,Z1006⟩,⟨Z1984,(R (R Z6248 u16 16) u88 88),Z1984,Z1984⟩,⟨(R u113 Z2934 113),Z7415,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4272 u93 93),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5171 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2218 43),(R Z6592 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3324,(R Z7667 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z500 106),(R Z4602 u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5382,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R Z2457 u16 16),(R Z6851 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z827 u78 78) u112 112),Z4881,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1856,(R Z5831 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4103 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1038 u88 88),(R Z5057 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2017,Z6320,Z2017,Z2017⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7455 u30 30),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z354,Z4332,Z354,Z354⟩,⟨(R Z1279 u26 26),(R Z5211 u93 93),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6664,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3382,Z7750,Z3382,Z3382⟩⟩,⟨⟨Z567,(R Z4706 u112 112),Z567,Z567⟩,⟨Z1582,(R Z5457 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z6919 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z908 u26 26),(R Z4920 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u120 Z2776 120),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z261,(R Z4152 u78 78),Z261,Z261⟩,⟨Z1105,(R (R Z5083 u78 78) u112 112),Z1105,Z1105⟩,⟨Z2058,Z6444,Z2058,Z2058⟩,⟨(R u109 Z3139 109),Z7526,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z384,(R Z4515 u93 93),Z384,Z384⟩,⟨(R u90 Z1350 90),Z5270,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2310 45),Z6740,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z608,(R Z4752 u78 78),Z608,Z608⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5487,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6972 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩⟩,⟨⟨⟨Z156,Z3976,Z156,Z156⟩,⟨Z990,Z4956,Z990,Z990⟩,⟨Z1953,(R Z6108 u16 16),Z1953,Z1953⟩,⟨(R u87 Z2828 87),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z289,(R Z4212 u93 93),Z289,Z289⟩,⟨(R Z1143 u88 88),(R (R Z5146 u78 78) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2097 u112 112),Z6504,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z3210 u128 128),(R Z7601 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z429,Z4557,Z429,Z429⟩,⟨(R (R u27 Z1385 27) u59 59),Z5318,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2333 45),(R Z6794 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3495⟩,⟨⟨(R u45 Z634 45),Z4783,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5727 u93 93) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z772,(R (R Z4854 u93 93) u112 112),Z772,Z772⟩,⟨(R u107 Z1818 107),(R Z5782 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2667 120),(R Z7137 u30 30),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z184,Z4062,Z184,Z184⟩,⟨Z1017,(R Z5024 u112 112),Z1017,Z1017⟩,⟨Z1988,(R (R Z6257 u16 16) u30 30),Z1988,Z1988⟩,⟨(R u60 Z2947 60),(R Z7426 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z331,(R Z4293 u112 112),Z331,Z331⟩,⟨Z1213,(R (R Z5185 u78 78) u112 112),Z1213,Z1213⟩,⟨(R u107 Z2228 107),Z6612,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u43 Z516 43),Z4624,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1491 u30 30),Z5389,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4897 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z5852,Z1862,Z1862⟩,⟨Z2742,(R Z7305 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1063 u23 23),(R Z5064 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2032,Z6372,Z2032,Z2032⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7467 u64 64) u128 128),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z360,Z4340,Z360,Z360⟩,⟨(R u90 Z1335 90),(R Z5217 u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6692,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3399,(R (R Z7762 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z585,Z4731,Z585,Z585⟩,⟨(R u27 Z1591 27),Z5464,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2519 113),(R Z6926 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z924 90),Z4927,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1889,(R (R Z6028 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2801,(R (R Z7337 u16 16) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z267,(R Z4164 u78 78),Z267,Z267⟩,⟨Z1114,(R Z5092 u78 78),Z1114,Z1114⟩,⟨Z2067,(R (R Z6457 u30 30) u88 88),Z2067,Z2067⟩,⟨(R Z3179 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z392,(R Z4522 u93 93),Z392,Z392⟩,⟨(R u90 Z1354 90),(R Z5280 u112 112),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2315 109),(R Z6769 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z612,(R Z4759 u78 78),Z612,Z612⟩,⟨Z1654,Z5508,Z1654,Z1654⟩,⟨(R u113 Z2551 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,⟨Z994,(R Z4961 u112 112),Z994,Z994⟩,⟨Z1959,(R Z6136 u30 30),Z1959,Z1959⟩,⟨(R u120 Z2872 120),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z296,Z4224,Z296,Z296⟩,⟨(R u87 Z1185 87),(R Z5150 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u106 Z2196 106),Z6556,(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7644 u88 88),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z459,(R Z4569 u112 112),Z459,Z459⟩,⟨(R u27 Z1419 27),(R Z5363 u93 93),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6809 u30 30),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3501⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4791,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1756 u42 42),(R Z5736 u93 93),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2604 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4803,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u106 Z1774 106),Z5753,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2617 113),(R Z7073 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z167,Z4010,Z167,Z167⟩,⟨Z999,(R Z5004 u93 93),Z999,Z999⟩,⟨Z1967,Z6204,Z1967,Z1967⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7401,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z302,(R Z4236 u112 112),Z302,Z302⟩,⟨(R u87 Z1190 87),(R Z5158 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u106 (R Z2203 u105 105) 106),(R Z6572 u30 30),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R Z3262 u128 128),(R (R Z7653 u30 30) u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4582,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u60 Z1431 60),(R Z5371 u93 93),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,Z4861,Z808,Z808⟩,⟨Z1837,Z5801,Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z7152,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z189,(R Z4080 u93 93),Z189,Z189⟩,⟨Z1025,Z5035,Z1025,Z1025⟩,⟨Z1993,(R Z6272 u16 16),Z1993,Z1993⟩,⟨(R u106 (R u90 Z2982 90) 106),(R Z7444 u30 30),(R u106 (R u90 Z2982 90) 106),(R u106 (R u90 Z2982 90) 106)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4325 u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5198,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2237 107),Z6632,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3357,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z542 107),Z4648,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5402,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2506 113),(R Z6885 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4910 u78 78) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z5968 u16 16),Z1876,Z1876⟩,⟨(R u120 Z2763 120),(R Z7321 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z244,(R (R Z4145 u78 78) u93 93),Z244,Z244⟩,⟨(R Z1093 u93 93),(R Z5072 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2048,(R Z6404 u88 88),Z2048,Z2048⟩,⟨(R u45 Z3113 45),(R (R Z7503 u30 30) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z372,Z4361,Z372,Z372⟩,⟨(R u90 Z1342 90),(R Z5260 u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2299 45),(R Z6722 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3418,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z591 u16 16),(R Z4740 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),Z5472,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),(R Z6937 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z944 27),(R Z4941 u93 93),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u109 Z1924 109),(R Z6056 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2816 120),(R (R Z7353 u16 16) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z272,(R Z4184 u78 78),Z272,Z272⟩,⟨Z1130,(R Z5100 u78 78),Z1130,Z1130⟩,⟨(R u120 Z2081 120),(R Z6469 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7569 u30 30) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4536 u93 93) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1359 90),(R Z5293 u112 112),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2325 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,Z7803,Z3464,Z3464⟩⟩,⟨⟨Z617,(R Z4767 u78 78),Z617,Z617⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5715 u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),Z6997,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R Z4808 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R Z5763 u112 112),Z1784,Z1784⟩,⟨(R u60 Z2642 60),(R (R Z7109 u30 30) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z175,(R Z4030 u112 112),Z175,Z175⟩,⟨Z1003,(R Z5011 u93 93),Z1003,Z1003⟩,⟨Z1981,(R Z6240 u16 16),Z1981,Z1981⟩,⟨(R u113 Z2921 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4254,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),(R Z5165 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2212 43),(R Z6584 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3321,(R (R Z7657 u30 30) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u106 Z489 106),Z4588,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u90 Z1451 90),(R Z5377 u112 112),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6848 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R Z4871 u112 112),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1850,(R Z5818 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7259 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z193,Z4096,Z193,Z193⟩,⟨Z1035,(R Z5049 u112 112),Z1035,Z1035⟩,⟨Z2000,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2000,Z2000⟩,⟨(R u106 (R u90 Z2992 90) 106),(R (R Z7452 u64 64) u128 128),(R u106 (R u90 Z2992 90) 106),(R u106 (R u90 Z2992 90) 106)⟩⟩,⟨⟨(R u87 Z346 87),Z4329,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1254,(R Z5203 u112 112),Z1254,Z1254⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z6649 u64 64) u128 128),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3375,Z7745,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z556 107),(R Z4702 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,(R Z5454 u93 93),Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z6895,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨(R Z905 u26 26),(R Z4914 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1882,Z5992,Z1882,Z1882⟩,⟨(R u120 Z2773 120),(R Z7327 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z256,(R Z4149 u78 78),Z256,Z256⟩,⟨Z1099,(R Z5079 u78 78),Z1099,Z1099⟩,⟨Z2053,Z6428,Z2053,Z2053⟩,⟨(R u45 Z3121 45),(R Z7522 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z380,Z4368,Z380,Z380⟩,⟨(R u90 Z1347 90),(R Z5267 u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2307 45),(R Z6732 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3434,(R Z7782 u30 30),Z3434,Z3434⟩⟩,⟨⟨Z602,Z4749,Z602,Z602⟩,⟨(R (R Z1646 u16 16) u30 30),Z5480,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2528 49),Z6961,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,⟨(R u87 Z969 87),Z4950,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1939,Z6092,Z1939,Z1939⟩,⟨(R u120 Z2821 120),(R (R Z7364 u16 16) u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z283,Z4192,Z283,Z283⟩,⟨Z1140,(R (R Z5140 u78 78) u93 93),Z1140,Z1140⟩,⟨Z2088,(R Z6484 u88 88),Z2088,Z2088⟩,⟨(R Z3207 u128 128),(R Z7598 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4552 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u27 Z1382 27) u59 59),Z5312,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨Z2329,(R Z6784 u30 30),Z2329,Z2329⟩,Z3489⟩,⟨⟨(R u45 Z627 45),Z4774,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5723 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7003 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4850 u93 93),Z752,Z752⟩,⟨(R u43 Z1804 43),Z5772,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u120 Z2660 120),Z7129,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z179,Z4048,Z179,Z179⟩,⟨Z1007,(R Z5016 u112 112),Z1007,Z1007⟩,⟨Z1985,(R Z6252 u16 16),Z1985,Z1985⟩,⟨(R u113 Z2937 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z328,Z4274,Z328,Z328⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5173 u78 78) u112 112),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2223 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3325,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z4604 u112 112),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1477,Z5383,Z1477,Z1477⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6852 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z828 u112 112),(R Z4884 u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1858,Z5837,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4104 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1040 u88 88),(R Z5058 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2018,(R (R Z6348 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u60 Z3067 60),(R Z7456 u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z356,Z4337,Z356,Z356⟩,⟨(R u90 Z1290 90),Z5212,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2249 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3388,(R (R Z7753 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z568,(R Z4707 u112 112),Z568,Z568⟩,⟨(R u27 Z1584 27),(R (R Z5459 u93 93) u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2516 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z920 90),Z4921,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1886,Z6008,Z1886,Z1886⟩,⟨Z2780,(R (R Z7333 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z262,(R Z4156 u78 78),Z262,Z262⟩,⟨Z1107,(R Z5086 u78 78),Z1107,Z1107⟩,⟨Z2060,(R Z6452 u88 88),Z2060,Z2060⟩,⟨(R u109 Z3143 109),(R (R Z7530 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z386,(R Z4516 u93 93),Z386,Z386⟩,⟨(R u90 Z1351 90),(R Z5272 u112 112),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2311 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3452,(R Z7787 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4753 u78 78),Z609,Z609⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5489 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩⟩,⟨⟨⟨Z158,(R Z3980 u78 78),Z158,Z158⟩,⟨Z991,Z4957,Z991,Z991⟩,⟨Z1955,(R Z6124 u88 88),Z1955,Z1955⟩,⟨(R u87 Z2833 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z292,Z4216,Z292,Z292⟩,⟨(R Z1144 u88 88),(R (R Z5147 u78 78) u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6520,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3211,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z437 65),Z4559,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 Z1386 27) u59 59),Z5319,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u45 Z2337 45),Z6796,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3496⟩,⟨⟨(R u45 Z637 45),Z4784,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1731,(R Z5730 u93 93),Z1731,Z1731⟩,⟨(R u49 Z2591 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z773,(R Z4857 u93 93),Z773,Z773⟩,⟨(R u107 Z1819 107),Z5788,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2673 120),(R Z7139 u30 30),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,⟨Z1018,Z5027,Z1018,Z1018⟩,⟨Z1989,(R (R Z6260 u16 16) u30 30),Z1989,Z1989⟩,⟨(R u60 Z2957 60),(R Z7427 u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4295 u112 112),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1215,(R (R Z5186 u78 78) u112 112),Z1215,Z1215⟩,⟨(R u107 Z2229 107),Z6616,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3339,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u43 Z519 43),(R Z4630 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1556 90),Z5390,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2491 49),Z6858,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4903,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z5868 u112 112),Z1863,Z1863⟩,⟨Z2754,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1064 u23 23),(R Z5065 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2043,Z6376,Z2043,Z2043⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7482 u64 64) u128 128),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨Z363,(R Z4349 u112 112),Z363,Z363⟩,⟨(R u90 Z1337 90),Z5220,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6696,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3403,(R (R Z7765 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨(R Z586 u16 16),Z4732,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1596 u23 23),Z5465,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2520 113),(R Z6928 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z926 90),(R Z4932 u112 112),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1890,Z6032,Z1890,Z1890⟩,⟨Z2804,(R (R Z7339 u16 16) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z268,(R (R Z4170 u78 78) u112 112),Z268,Z268⟩,⟨Z1126,(R Z5093 u78 78),Z1126,Z1126⟩,⟨(R Z2072 u56 56),(R (R Z6460 u30 30) u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z394,(R Z4523 u93 93),Z394,Z394⟩,⟨(R u90 Z1355 90),Z5283,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2316 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z613,(R Z4760 u78 78),Z613,Z613⟩,⟨Z1657,(R Z5708 u93 93),Z1657,Z1657⟩,⟨(R u113 Z2552 113),(R Z6992 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3674⟩⟩,⟨⟨⟨Z162,(R Z4005 u93 93),Z162,Z162⟩,⟨Z995,Z4964,Z995,Z995⟩,⟨Z1961,Z6148,Z1961,Z1961⟩,⟨(R u120 Z2878 120),(R Z7393 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4228,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1186 87),(R (R Z5152 u78 78) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u106 Z2198 106),(R (R Z6565 u64 64) u128 128),(R u106 Z2198 106),(R u106 Z2198 106)⟩,⟨(R Z3237 u59 59),(R Z7646 u88 88),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z460,(R Z4570 u112 112),Z460,Z460⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5364 u93 93),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6819 u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3505⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4794 u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u106 Z1768 106),(R Z5737 u93 93),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2605 113),(R Z7060 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,Z4804,Z724,Z724⟩,⟨(R u106 Z1775 106),(R Z5756 u112 112),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2628,(R (R Z7094 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z172,Z4012,Z172,Z172⟩,⟨Z1000,(R Z5005 u93 93),Z1000,Z1000⟩,⟨Z1975,Z6216,Z1975,Z1975⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7402 u30 30),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z309,Z4246,Z309,Z309⟩,⟨(R u87 Z1191 87),(R (R Z5160 u78 78) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u106 (R Z2204 u105 105) 106),(R Z6576 u30 30),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z3263,(R (R Z7654 u30 30) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4583,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u60 Z1432 60),(R Z5372 u93 93),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6839 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,(R Z4863 u112 112),Z809,Z809⟩,⟨Z1840,(R Z5809 u112 112),Z1840,Z1840⟩,⟨(R u49 Z2694 49),(R Z7175 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z190,Z4082,Z190,Z190⟩,⟨Z1029,(R Z5037 u112 112),Z1029,Z1029⟩,⟨Z1994,(R Z6280 u16 16),Z1994,Z1994⟩,⟨(R u106 Z2989 106),Z7445,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4326 u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1225 u23 23) u56 56),Z5199,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2238 107),Z6636,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3359,Z7741,Z3359,Z3359⟩⟩,⟨⟨(R u107 Z545 107),(R Z4656 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R Z5410 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R Z6889 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1877,Z5980,Z1877,Z1877⟩,⟨(R u120 Z2764 120),(R Z7322 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z247,(R (R Z4146 u78 78) u93 93),Z247,Z247⟩,⟨Z1095,(R Z5073 u78 78),Z1095,Z1095⟩,⟨Z2049,(R Z6416 u30 30),Z2049,Z2049⟩,⟨(R u45 Z3115 45),(R Z7506 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z374 u16 16),Z4362,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1344 90),(R Z5261 u93 93),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2300 45),Z6723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3420,(R Z7776 u30 30),Z3420,Z3420⟩⟩,⟨⟨Z596,Z4741,Z596,Z596⟩,⟨(R (R Z1621 u91 91) u93 93),Z5473,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2525 49),Z6938,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z4942,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u109 Z1925 109),(R Z6068 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7354 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z273,(R Z4186 u78 78),Z273,Z273⟩,⟨Z1131,(R Z5101 u78 78),Z1131,Z1131⟩,⟨Z2082,(R Z6472 u88 88),Z2082,Z2082⟩,⟨Z3189,(R Z7570 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R Z403 u88 88),(R Z4546 u93 93),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1361 27),Z5296,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2326 109),Z6779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R Z7807 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z618,Z4768,Z618,Z618⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z5716 u93 93),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4811,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),Z5766,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 Z2643 60),(R Z7110 u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z176,(R Z4032 u112 112),Z176,Z176⟩,⟨Z1004,Z5012,Z1004,Z1004⟩,⟨Z1982,(R Z6244 u16 16),Z1982,Z1982⟩,⟨(R u113 Z2924 113),(R Z7411 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4269 u93 93),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5167 u78 78) u112 112),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2214 43),(R Z6588 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3322,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4592,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1453 90),Z5380,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6849 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z825 u78 78) u112 112),Z4874,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1851,Z5821,Z1851,Z1851⟩,⟨(R u113 Z2718 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,(R Z4101 u112 112),Z194,Z194⟩,⟨(R Z1036 u88 88),(R Z5050 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2006,(R Z6301 u88 88),Z2006,Z2006⟩,⟨(R u107 Z3037 107),(R Z7453 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z348,Z4330,Z348,Z348⟩,⟨(R u27 Z1266 27),Z5206,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2242,Z6656,Z2242,Z2242⟩,⟨Z3378,(R (R Z7747 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z559 u91 91),(R Z4704 u112 112),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1578 27),(R Z5455 u93 93),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2512 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z906,(R (R Z4916 u78 78) u112 112),Z906,Z906⟩,⟨Z1883,(R Z5993 u30 30),Z1883,Z1883⟩,⟨(R u120 Z2774 120),(R Z7328 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z258,(R Z4150 u78 78),Z258,Z258⟩,⟨Z1101,(R Z5080 u78 78),Z1101,Z1101⟩,⟨Z2054,Z6432,Z2054,Z2054⟩,⟨(R u109 Z3134 109),Z7523,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z381,(R Z4513 u93 93),Z381,Z381⟩,⟨(R u90 Z1348 90),Z5268,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2308 45),(R Z6736 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3437,(R Z7783 u30 30),Z3437,Z3437⟩⟩,⟨⟨Z603,Z4750,Z603,Z603⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5483 u112 112),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6962 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩⟩,⟨⟨⟨Z150,(R Z3954 u112 112),Z150,Z150⟩,⟨(R Z986 u91 91),Z4951,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1943,Z6096,Z1943,Z1943⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7366 u16 16) u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z285,Z4196,Z285,Z285⟩,⟨Z1141,(R (R Z5141 u78 78) u93 93),Z1141,Z1141⟩,⟨(R u120 Z2091 120),(R (R (R Z6489 u64 64) u88 88) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z3208 u128 128),(R Z7599 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4554,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5316 u93 93),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2331 45),Z6788,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3491⟩,⟨⟨(R u45 Z628 45),(R Z4779 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5724 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7004 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,(R Z4851 u93 93),Z753,Z753⟩,⟨Z1807,Z5773,Z1807,Z1807⟩,⟨(R u120 Z2661 120),Z7131,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z181,(R Z4052 u78 78),Z181,Z181⟩,⟨Z1008,Z5019,Z1008,Z1008⟩,⟨Z1986,(R Z6253 u16 16),Z1986,Z1986⟩,⟨(R Z2942 u105 105),(R Z7424 u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u87 Z329 87),Z4276,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5176 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z3326,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4614,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R Z1489 u30 30),(R Z5385 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4887,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1859,(R Z5845 u112 112),Z1859,Z1859⟩,⟨Z2731,(R Z7301 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),(R (R Z5062 u78 78) u93 93),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2020,(R Z6356 u88 88),Z2020,Z2020⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7457 u30 30),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z357,Z4338,Z357,Z357⟩,⟨(R (R Z1306 u91 91) u93 93),Z5213,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6684,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3390,Z7755,Z3390,Z3390⟩⟩,⟨⟨Z573,(R Z4708 u112 112),Z573,Z573⟩,⟨(R u27 Z1585 27),(R Z5462 u93 93),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2517 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z921,Z4922,Z921,Z921⟩,⟨Z1887,Z6016,Z1887,Z1887⟩,⟨Z2785,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z263,(R Z4158 u78 78),Z263,Z263⟩,⟨Z1108,(R Z5087 u78 78),Z1108,Z1108⟩,⟨Z2062,(R Z6453 u88 88),Z2062,Z2062⟩,⟨(R u109 Z3145 109),(R Z7533 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z388,(R Z4520 u93 93),Z388,Z388⟩,⟨(R u90 Z1352 90),Z5275,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2312 45),(R Z6766 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z610,(R (R Z4757 u78 78) u93 93),Z610,Z610⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5501 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6974 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3658⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨Z992,Z4958,Z992,Z992⟩,⟨Z1956,Z6128,Z1956,Z1956⟩,⟨(R u120 Z2867 120),(R Z7383 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4220,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1145 u88 88),(R Z5148 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6533 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7634 u30 30) u88 88),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4560,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5322 u112 112),Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z6801,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩,⟨⟨(R u109 Z657 109),(R Z4788 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R Z5731 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7022,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R Z4858 u93 93),Z774,Z774⟩,⟨(R u107 Z1827 107),Z5794,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u124 124),(R Z7141 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z186,(R Z4077 u93 93),Z186,Z186⟩,⟨Z1019,Z5028,Z1019,Z1019⟩,⟨Z1990,(R Z6264 u16 16),Z1990,Z1990⟩,⟨(R (R Z2971 u26 26) u42 42),(R Z7428 u88 88),(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4296 u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(R Z5192 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2230 107),Z6624,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3351,(R Z7733 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4632 u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u90 Z1558 90),(R Z5392 u112 112),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2495 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,Z5882,Z1866,Z1866⟩,⟨(R Z2756 u56 56),(R Z7307 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4128 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1065 u23 23),(R Z5066 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,Z6380,Z2044,Z2044⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7485 u64 64) u128 128),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z365,(R Z4350 u112 112),Z365,Z365⟩,⟨(R u90 Z1338 90),Z5221,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6713,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3412,(R Z7770 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R Z587 u16 16),(R Z4733 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1606 87),Z5466,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2521 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z927 90),Z4935,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u45 Z1892 45),Z6036,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7341 u16 16) u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z269,(R (R Z4172 u78 78) u112 112),Z269,Z269⟩,⟨Z1127,(R Z5094 u78 78),Z1127,Z1127⟩,⟨Z2076,(R Z6461 u88 88),Z2076,Z2076⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z397,(R Z4524 u93 93),Z397,Z397⟩,⟨(R u90 Z1356 90),(R Z5287 u112 112),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2317 109),(R Z6771 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,Z7797,Z3460,Z3460⟩⟩,⟨⟨Z614,(R Z4761 u78 78),Z614,Z614⟩,⟨Z1663,(R Z5709 u93 93),Z1663,Z1663⟩,⟨(R u113 Z2553 113),Z6993,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩⟩,⟨⟨⟨Z164,(R Z4006 u93 93),Z164,Z164⟩,⟨Z996,Z4965,Z996,Z996⟩,⟨Z1962,Z6156,Z1962,Z1962⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4233 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1187 87),(R Z5155 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u106 Z2199 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨(R Z3258 u128 128),(R Z7647 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z470,(R Z4571 u112 112),Z470,Z470⟩,⟨(R u27 Z1421 27),(R Z5365 u93 93),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2363 109),(R (R Z6820 u30 30) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨(R Z693 u16 16),Z4797,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1770,(R (R Z5745 u93 93) u112 112),Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z7062 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35197 ok35197)
