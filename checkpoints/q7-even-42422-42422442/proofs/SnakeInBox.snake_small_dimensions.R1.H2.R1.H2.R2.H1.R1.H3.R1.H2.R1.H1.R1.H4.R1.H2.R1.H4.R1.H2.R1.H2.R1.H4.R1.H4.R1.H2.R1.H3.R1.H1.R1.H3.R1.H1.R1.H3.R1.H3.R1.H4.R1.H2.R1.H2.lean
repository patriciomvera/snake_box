import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s20504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135014320964337722) (lf 90117) (lf 90117)) (node (lf 57728186064937) (lf 954857684640202796) (lf 57728186064937) (lf 57728186064937)) (lf 8191291231262545068174) (lf 8255266875)) (node (node (lf 92919001391241) (lf 6862945479326081286160) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731369614) (lf 1135019264605683788) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2023623) (lf 3490073)) (node (node (lf 11879456911) (lf 927825091357048856) (lf 11879456911) (lf 11879456911)) (node (lf 12819325107) (lf 1004407182856798264) (lf 12819325107) (lf 12819325107)) (lf 1585320401457348696) (lf 3359067)) (node (node (lf 12550627475) (lf 138546787385372) (lf 12550627475) (lf 12550627475)) (node (lf 4899528711) (lf 8560081977201117233194) (lf 4899528711) (lf 4899528711)) (lf 8389501005) (lf 878296495538143256))) (node (node (node (lf 1089541) (lf 138546787123235) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 1144008871808598060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 5436448841) (lf 17249050861)) (node (node (lf 1155085) (lf 900799095143661584) (lf 1155085) (lf 1155085)) (node (lf 97318390276241) (lf 1004417075240370184) (lf 97318390276241) (lf 97318390276241)) (lf 14564368537) (lf 3309861)) (node (node (lf 46731190542357) (lf 774706000279355420) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244511) (lf 7674485120582419595272) (lf 35738356244511) (lf 35738356244511)) (lf 7047258149) (lf 3342691)) (node (node (lf 12819095707) (lf 9371720695450234617886) (lf 12819095707) (lf 12819095707)) (node (lf 114912455614661) (lf 1153049060304551992) (lf 114912455614661) (lf 114912455614661)) (lf 8523735119) (lf 4496818204))) (node (node (node (lf 13221601413) (lf 954876383787122766) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 9371873833230728282170) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 114912656949392) (lf 17249059068)) (node (node (lf 112711552868493) (lf 1134986279256850448) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351829) (lf 1004393985898496014) (lf 1351829) (lf 1351829)) (lf 1810587) (lf 3408183)) (node (node (lf 204823) (lf 918828887084204060) (lf 204823) (lf 204823)) (node (lf 1441187619047669808) (lf 1153051256106614792) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449944167) (lf 3539321)) (node (node (lf 55528357437477) (lf 9371864810638310735902) (lf 55528357437477) (lf 55528357437477)) (lf 15772262603) (lf 13651140117478999998514) (lf 954870333990141982))) (node (node (node (lf 40133852209157) (lf 684626312492679184) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637135) (lf 954876376337989696) (lf 11879637135) (lf 11879637135)) (lf 9002984002601856041108) (lf 3178765)) (node (node (lf 10671480967) (lf 756688306724732952) (lf 10671480967) (lf 10671480967)) (node (lf 4362543129) (lf 1004396186532397094) (lf 4362543129) (lf 4362543129)) (lf 8389369933) (lf 3293511)) (node (node (lf 10268893321) (lf 116553870213148) (lf 10268893321) (lf 10268893321)) (node (lf 97926681115941660810297348) (lf 8560081961807954444302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108541542568) (lf 107214866432035)) (node (node (lf 1035920284480454790) (lf 918826688061112360) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 130306960629901) (lf 17114783975) (lf 1135001675037114412)))) (node (node (node (node (lf 548875) (lf 109962102112320) (lf 548875) (lf 548875)) (node (lf 128104984289447) (lf 900814489917128748) (lf 128104984289447) (lf 128104984289447)) (lf 1712209) (lf 16980599019)) (node (node (lf 1006739467) (lf 6862963493724590800912) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 1144030862041153620) (lf 26941055115281) (lf 26941055115281)) (lf 1777753) (lf 3473693)) (node (node (lf 14026940557) (lf 1143997876692058136) (lf 14026940557) (lf 14026940557)) (node (lf 16845856947) (lf 1062972120357503038) (lf 16845856947) (lf 16845856947)) (lf 876645) (lf 3375457)) (node (node (lf 10478164980977407000588) (lf 6862945487022662680606) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217785703672605851654) (lf 8560090987698906873904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110016824868412175078228012) (lf 918841536568459288))) (node (node (node (lf 4630585349) (lf 139651063988288) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 927843783054721082) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510223433) (lf 2089087)) (node (node (lf 42333143932939) (lf 79171280175120) (lf 42333143932939) (lf 42333143932939)) (node (lf 7718002739) (lf 1004392886252634124) (lf 7718002739) (lf 7718002739)) (lf 1007709) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 918821190502694940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956063) (lf 7674611221371986198536) (lf 69823350956063) (lf 69823350956063)) (lf 7852564549) (lf 3457393)) (node (node (lf 1294480) (lf 9371783745845017919518) (lf 1294480) (lf 1294480)) (node (lf 7969930299079227113608) (lf 1153049061915164752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1144045712696983758) (lf 113262784528412))) (node (node (node (lf 1006706695) (lf 116554675683363) (lf 1006706695) (lf 1006706695)) (node (lf 15906218155) (lf 1135009369001033786) (lf 15906218155) (lf 15906218155)) (lf 1745107) (lf 3162371)) (node (node (lf 918828891447050372) (lf 83567178907672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228325427) (lf 1044957718626762766) (lf 4228325427) (lf 4228325427)) (lf 1728715) (lf 3391803)) (node (node (lf 10671562903) (lf 1144008871808172060) (lf 10671562903) (lf 10671562903)) (node (lf 175926222979120) (lf 8707601870102859120652) (lf 175926222979120) (lf 175926222979120)) (lf 15638257831) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 9371900839435329765406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 59928551710733) (lf 8389566579) (lf 918841537642201128))) (node (node (node (lf 79790579942186610048679940) (lf 774698303697944592) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468623) (lf 116554675683392) (lf 16040468623) (lf 16040468623)) (lf 581655) (lf 3375377)) (node (node (lf 26939175854093) (lf 774702705234247704) (lf 26939175854093) (lf 26939175854093)) (node (lf 466969) (lf 140752454991910) (lf 466969) (lf 466969)) (lf 16980353237) (lf 3391821)) (node (node (lf 14564139161) (lf 954873077803057180) (lf 14564139161) (lf 14564139161)) (node (lf 112713432342661) (lf 1153035863748902932) (lf 112713432342661) (lf 112713432342661)) (lf 109412288176133265261412394) (lf 878296495001272336)) (node (node (lf 22542605918217) (lf 1144006672785080360) (lf 22542605918217) (lf 22542605918217)) (lf 8707854109071898132620) (lf 206715971502136) (lf 102265520652346)))) (node (node (node (node (lf 1335429) (lf 116553870213155) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 9298077842039919706156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535523155985) (lf 17114816699)) (node (node (lf 9597722763) (lf 774698307187736592) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 1004380791356112904) (lf 3288702993) (lf 3288702993)) (lf 5973385241) (lf 3408159)) (node (node (lf 14027202705) (lf 9298077831044803428376) (lf 14027202705) (lf 14027202705)) (node (lf 9224227823600260169882) (lf 1099000917779185732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876163) (lf 3490145)) (node (node (lf 1279072873654419468) (lf 756691605259616286) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 1153022671488221232) (lf 1646665) (lf 1646665)) (lf 1135037413930598572) (lf 1135014318682636312))) (node (node (node (lf 4630683653) (lf 109964249792584) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 1144016568389730362) (lf 59926672416811) (lf 59926672416811)) (lf 114912858317001) (lf 14093884496544365527102)) (node (node (lf 42333143965709) (lf 900799096754339856) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515699) (lf 950363984375562252) (lf 1515699) (lf 1515699)) (lf 1007699) (lf 3178801)) (node (node (lf 14295408787) (lf 1144001175226662940) (lf 14295408787) (lf 14295408787)) (node (lf 8523341855) (lf 7674674271766769500168) (lf 8523341855) (lf 8523341855)) (lf 16443580645) (lf 3277173)) (node (node (lf 319523) (lf 954849988058808350) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 1153055660998295662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315726385) (lf 13087014940))) (node (node (node (lf 11208302727) (lf 1135023667417153620) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 954873077803057216) (lf 11611185293) (lf 11611185293)) (lf 64327135043605) (lf 3285391)) (node (node (lf 43432789794827) (lf 1134990677302804504) (lf 43432789794827) (lf 43432789794827)) (node (lf 4228325399) (lf 140752454844436) (lf 4228325399) (lf 4228325399)) (lf 9224371956932425629850) (lf 3440961)) (node (node (lf 1253401) (lf 927843783054671900) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 8707628891700623392780) (lf 1614019) (lf 1614019)) (lf 860261) (lf 3506557)) (node (node (lf 11611185285) (lf 6862963506918730334248) (lf 11611185285) (lf 11611185285)) (lf 100344237589254090412032012) (lf 7852564565) (lf 94562295316515))) (node (node (node (lf 92919001325703) (lf 79171279880208) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819193999) (lf 139646433230912) (lf 12819193999) (lf 12819193999)) (lf 1777863) (lf 3490065)) (node (node (lf 10035389073414974177288) (lf 7379535382582227583000) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416524441) (lf 140752455024682) (lf 12416524441) (lf 12416524441)) (lf 778319) (lf 3359055)) (node (node (lf 1946378251) (lf 112156629106716) (lf 1946378251) (lf 1946378251)) (node (lf 117111747289221) (lf 8707628904894762926116) (lf 117111747289221) (lf 117111747289221)) (lf 16040943819) (lf 918841536031588368)) (node (node (lf 57727649128487) (lf 7379535393577343860780) (lf 57727649128487) (lf 57727649128487)) (lf 61028197556239) (lf 2056315) (lf 927848738104918074)))) (node (node (node (node (lf 1204363) (lf 6442975267) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 954857685445673004) (lf 58827831877675) (lf 58827831877675)) (lf 6510223439) (lf 1711436586065756252)) (node (node (lf 13624270987) (lf 7379535378184181071888) (lf 13624270987) (lf 13624270987)) (node (lf 11215908654132547092496) (lf 1004399483054063624) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 729161) (lf 3178789)) (node (node (lf 1220629) (lf 9371900836136794882072) (lf 1220629) (lf 1220629)) (node (lf 2072749) (lf 140753326932051) (lf 2072749) (lf 2072749)) (lf 8929278100447367282850) (lf 3195235)) (node (node (lf 10551960982613777399822) (lf 774706001621647390) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485877828) (lf 7674701316454277955634) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135037413527748780) (lf 107213926793244))) (node (node (node (lf 11074084997) (lf 954875282128011340) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 918836585008037946) (lf 26941055082509) (lf 26941055082509)) (lf 114912791199944) (lf 9445881521099197104318)) (node (node (lf 81000834017446539126980612) (lf 927820694518611984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 1071979316256817164) (lf 1515685) (lf 1515685)) (lf 104576584825608356753915930) (lf 3227955)) (node (node (lf 14295408773) (lf 92365419511836) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 8707800026287440527368) (lf 17114325151) (lf 17114325151)) (lf 15906676901) (lf 3408249)) (node (node (lf 1368227) (lf 7822320294045380313118) (lf 1368227) (lf 1368227)) (lf 5167996939) (lf 1657385143260282928) (lf 89620801388574))) (node (node (node (lf 40133315338247) (lf 138551552344160) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879669927) (lf 954875276826345536) (lf 11879669927) (lf 11879669927)) (lf 134704470204565) (lf 3178761)) (node (node (lf 10671497359) (lf 711652308303462424) (lf 10671497359) (lf 10671497359)) (node (lf 1396146674166186006) (lf 1004403882979688484) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 8389402717) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 1144016568389681180) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 7674728317161321299980) (lf 46734412161093) (lf 46734412161093)) (lf 7047028777) (lf 3408255)) (node (node (lf 1368103) (lf 837761893963087912) (lf 1368103) (lf 1368103)) (lf 100344827939109294114897932) (lf 16980549845) (lf 918841537910636588))) (node (node (node (lf 92918464454789) (lf 7822131135164449013776) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583335) (lf 1135017065582428232) (lf 16040583335) (lf 16040583335)) (lf 2023635) (lf 3277077)) (node (node (lf 79724190736521) (lf 9297996766251510611992) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949035) (lf 1071979318672736304) (lf 67623924949035) (lf 67623924949035)) (lf 2089183) (lf 3490133)) (node (node (lf 3959644179) (lf 1135020364117164060) (lf 3959644179) (lf 3959644179)) (node (lf 8412670172895966150788) (lf 7010591500505180471332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389501035) (lf 107212048171024)) (node (node (lf 57727649128485) (lf 9371783753541599313964) (lf 57727649128485) (lf 57727649128485)) (lf 100949364644900102929465358) (lf 8389615675) (lf 102261024309283))))) (node (node (node (node (node (lf 155653) (lf 1144016570873266234) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 94564442964012) (lf 57727649128457) (lf 57727649128457)) (lf 8781650092566125297806) (lf 114248139091603013227069498)) (node (node (lf 110511187435657) (lf 756683906530738192) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176328683662) (lf 1144026463994642508) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1630359) (lf 3375389)) (node (node (lf 14026940559) (lf 954846689523925016) (lf 14026940559) (lf 14026940559)) (node (lf 12819325099) (lf 1062972119954849848) (lf 12819325099) (lf 12819325099)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 12550627467) (lf 139646433230876) (lf 12550627467) (lf 12550627467)) (node (lf 6912860231) (lf 8707655929791062081578) (lf 6912860231) (lf 6912860231)) (lf 8389500973) (lf 878304192119652376))) (node (node (node (lf 872488965) (lf 138549404860480) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 9372080991117006307372) (lf 11611234443) (lf 11611234443)) (lf 6510223437) (lf 16980549869)) (node (node (lf 15944059559947) (lf 918813493921579024) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318323159184) (lf 140752454746120) (lf 97318323159184) (lf 97318323159184)) (lf 14564270233) (lf 3162407)) (node (node (lf 46731190509573) (lf 837756396002066460) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956091) (lf 7674512142180183867400) (lf 69823350956091) (lf 69823350956091)) (lf 7852630117) (lf 3391851)) (node (node (lf 8191210140077751713934) (lf 837756396404949022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 8707800055974254477374) (lf 128107132035269) (lf 128107132035269)) (lf 17114718443) (lf 13086752796))) (node (node (node (lf 11074183301) (lf 113262784675918) (lf 11074183301) (lf 11074183301)) (node (lf 11879686315) (lf 954865382027067450) (lf 11879686315) (lf 11879686315)) (lf 696403) (lf 17249059068)) (node (node (lf 774698310208405636) (lf 1143993478645809168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2007205) (lf 1004396184921784334) (lf 2007205) (lf 2007205)) (lf 1827019) (lf 3424567)) (node (node (lf 253975) (lf 954857684640038940) (lf 253975) (lf 253975)) (node (lf 175926223028280) (lf 6272631652368769122316) (lf 175926223028280) (lf 175926223028280)) (lf 7047274535) (lf 3187075)) (node (node (lf 10773096719422698307588) (lf 7822347315643144585246) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13758980235) (lf 16846315699) (lf 89620801650718))) (node (node (node (lf 22541666230281) (lf 7822104113566684741648) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040468647) (lf 113256140750912) (lf 16040468647) (lf 16040468647)) (lf 9003002017000365523092) (lf 3195149)) (node (node (lf 13892837519) (lf 6862963498122637312024) (lf 13892837519) (lf 13892837519)) (node (lf 532537) (lf 1004399485067329574) (lf 532537) (lf 532537)) (lf 6241755165) (lf 3424585)) (node (node (lf 12416393367) (lf 6442975260) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943859833552900) (lf 1153018271159943182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8255283307) (lf 13086752803)) (node (node (lf 1384489) (lf 954855485616947240) (lf 1384489) (lf 1384489)) (lf 8707854109071898132676) (lf 139654554599654) (lf 1135014320024813612)))) (node (node (node (node (lf 548883) (lf 109964249595968) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 9298059827641410191404) (lf 128104447402121) (lf 128104447402121)) (lf 44535523156041) (lf 16980598971)) (node (node (lf 2885787659) (lf 774698305040252944) (lf 2885787659) (lf 2885787659)) (node (lf 3288703017) (lf 9372081013107238862932) (lf 3288703017) (lf 3288703017)) (lf 6510288981) (lf 3490077)) (node (node (lf 114910844559501) (lf 900803494800850968) (lf 114910844559501) (lf 114910844559501)) (node (lf 12550758555) (lf 1071979319612260414) (lf 12550758555) (lf 12550758555)) (lf 876647) (lf 3408225)) (node (node (lf 1279072873654468628) (lf 756691603112132638) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893181639) (lf 7010591507102250238000) (lf 13893181639) (lf 13893181639)) (lf 139104127639757) (lf 927848735823216664))) (node (node (node (lf 1409392645) (lf 918844288233209928) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 954865381221597242) (lf 1417261) (lf 1417261)) (lf 53331750363153) (lf 1720444884832075870)) (node (node (lf 15944059559941) (lf 1134986279256588304) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 1004396184787566604) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 761883) (lf 3195179)) (node (node (lf 10182981046451145187332) (lf 954849988058529820) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4228341791) (lf 7674638242969750470664) (lf 4228341791) (lf 4228341791)) (lf 7852564517) (lf 3482023)) (node (node (lf 10604445840) (lf 900806791725056030) (lf 10604445840) (lf 10604445840)) (node (lf 8560226109437932765320) (lf 1153051260938453072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976937) (lf 116559171977244))) (node (node (node (lf 2617319431) (lf 116559172075604) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 1144016568389992506) (lf 130303739125901) (lf 130303739125901)) (lf 1728707) (lf 3187075)) (node (node (lf 918828891648401540) (lf 927825091356753944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825623079) (lf 1062972117136277518) (lf 3825623079) (lf 3825623079)) (lf 2056395) (lf 3350935)) (node (node (lf 10268893319) (lf 102258876825628) (lf 10268893319) (lf 10268893319)) (node (lf 1597507) (lf 1153011673955860492) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3391869)) (node (node (lf 11611218085) (lf 1134993975838244894) (lf 11611218085) (lf 11611218085)) (lf 59928820162573) (lf 7852679253) (lf 92365419733032))) (node (node (node (lf 79791760605864921497911300) (lf 837748699420655632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819194023) (lf 1135023662652096576) (lf 12819194023) (lf 12819194023)) (lf 12617996333166321254422) (lf 3408145)) (node (node (lf 26939175854089) (lf 9297933715856727310360) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543145) (lf 1004399485335765034) (lf 4362543145) (lf 4362543145)) (lf 16980353229) (lf 3457357)) (node (node (lf 7969822186296669536392) (lf 109957605818396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377215173) (lf 1153049057888632852) (lf 125908377215173) (lf 125908377215173)) (lf 16040960235) (lf 89619861864464)) (node (node (lf 57727112241189) (lf 954855486422417448) (lf 57727112241189) (lf 57727112241189)) (lf 8707854107422429315212) (lf 206715971371064) (lf 107214866481210)))) (node (node (node (node (lf 1597573) (lf 116559171977280) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 9371864818334892130348) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 53331750412361) (lf 2072701)) (node (node (lf 10403029131) (lf 9297933711458680799248) (lf 10403029131) (lf 10403029131)) (node (lf 35737416572945) (lf 1004392885984198664) (lf 35737416572945) (lf 35737416572945)) (lf 6510288969) (lf 3440927)) (node (node (lf 7674638247921714299016) (lf 9371864807339775852568) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1532077) (lf 140751447679056) (lf 1532077) (lf 1532077)) (lf 1892547) (lf 3514795)) (node (node (lf 1302559) (lf 9297915704756752678942) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1153025970023153712) (lf 40136939708425) (lf 40136939708425)) (lf 1067481769849749676) (lf 1144021517937393688))) (node (node (node (lf 4630814725) (lf 1135017070347386952) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7822320309438543102010) (lf 24741897609229) (lf 24741897609229)) (lf 114912858316945) (lf 141304358985975)) (node (node (lf 42334217707533) (lf 918813495263854608) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466533) (lf 1004407179904008204) (lf 1466533) (lf 1466533)) (lf 1007691) (lf 3211569)) (node (node (lf 10268876933) (lf 774711497837576220) (lf 10268876933) (lf 10268876933)) (node (lf 12819325087) (lf 7674701293364533772296) (lf 12819325087) (lf 12819325087)) (lf 15638241477) (lf 3309941)) (node (node (lf 352291) (lf 86867861569566) (lf 352291) (lf 352291)) (lf 1663051) (lf 7315529777) (lf 138551552344092))) (node (node (node (lf 7305658333200028598407) (lf 1144030862041055267) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 109957605818432) (lf 15906218149) (lf 15906218149)) (lf 102762974726248130400632900) (lf 3293443)) (node (node (lf 9961593097067773902854) (lf 1143997876691763224) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4228276263) (lf 1004393987374891044) (lf 4228276263) (lf 4228276263)) (lf 1810525) (lf 3473729)) (node (node (lf 31337759285257) (lf 954865381221548060) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 6789194529629104635916) (lf 1630403) (lf 1630403)) (lf 7047258185) (lf 3539325)) (node (node (lf 15369347237) (lf 774711499179786280) (lf 15369347237) (lf 15369347237)) (lf 100344827885064449117683724) (lf 13724936101522781798484) (lf 94568939257900))) (node (node (node (lf 110511187370119) (lf 1134986279256293392) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583339) (lf 1144052852273938496) (lf 16040583339) (lf 16040583339)) (lf 2023641) (lf 3522833)) (node (node (lf 10035389090457605750796) (lf 7527109335172172431384) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416516248) (lf 1004403883784994864) (lf 12416516248) (lf 12416516248)) (lf 1040479) (lf 3457359)) (node (node (lf 3959660571) (lf 1144026463994478620) (lf 3959660571) (lf 3959660571)) (node (lf 125908377182341) (lf 6789194542823244169252) (lf 125908377182341) (lf 125908377182341)) (lf 16040943787) (lf 954852740864573456)) (node (node (lf 57727112241161) (lf 7822257251347178405932) (lf 57727112241161) (lf 57727112241161)) (lf 61028197523471) (lf 8523849851) (lf 954865381221548067)))) (node (node (node (node (lf 1597579) (lf 10939531328) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 9298113870836938735660) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 53331750412305) (lf 1711436586065690716)) (node (node (lf 11476885643) (lf 7822257235954015617040) (lf 11476885643) (lf 11476885643)) (node (lf 11879686313) (lf 1004403881100640264) (lf 11879686313) (lf 11879686313)) (lf 5973286937) (lf 3195173)) (node (node (lf 15944596496403) (lf 1134990677303361560) (lf 15944596496403) (lf 15944596496403)) (node (lf 16912957612) (lf 140753327874156) (lf 16912957612) (lf 16912957612)) (lf 1876069) (lf 3228003)) (node (node (lf 10551960982613777367054) (lf 7822194193255813709854) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135164195684672269221896) (lf 7674701319752812838968) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1957999) (lf 107214866432028))) (node (node (node (lf 13221568645) (lf 954875284275494988) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 9371864826031473524794) (lf 59926672416805) (lf 59926672416805)) (lf 941365585509941392) (lf 9445881518900173848766)) (node (node (lf 95117487743115) (lf 954842292282884112) (lf 95117487743115) (lf 95117487743115)) (node (lf 1515669) (lf 1099000914021089292) (lf 1515669) (lf 1515669)) (lf 1827037) (lf 3277107)) (node (node (lf 1237015) (lf 837764092583575580) (lf 1237015) (lf 1237015)) (node (lf 139650796044446) (lf 8781587002582412951560) (lf 139650796044446) (lf 139650796044446)) (lf 16443547845) (lf 3424633)) (node (node (lf 1400995) (lf 900806793335734302) (lf 1400995) (lf 1400995)) (lf 7181295691) (lf 1657385142991847472) (lf 107212987432990))) (node (node (node (lf 40133852209159) (lf 139648916504672) (lf 40133852209159) (lf 40133852209159)) (node (lf 12819243179) (lf 112156629106752) (lf 12819243179) (lf 12819243179)) (lf 9003002018649834406084) (lf 3211529)) (node (node (lf 113810124972175) (lf 7822131139562495524888) (lf 113810124972175) (lf 113810124972175)) (node (lf 1396149973103722518) (lf 1004407181514620964) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510321693) (lf 3195205)) (node (node (lf 10330573028832560988168) (lf 109955995140124) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 55531042054213) (lf 8560226075896518934540) (lf 55531042054213) (lf 55531042054213)) (lf 128108608430249) (lf 3441023)) (node (node (lf 10847144904496058220550) (lf 7822257249148155150376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 130306155323595) (lf 16443547861) (lf 927848737165393964))) (node (node (node (lf 110510650499205) (lf 711647912404434960) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040386703) (lf 954875277631717452) (lf 16040386703) (lf 16040386703)) (lf 1827015) (lf 3293461)) (node (node (lf 9731956877) (lf 9371783742546483036184) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 140752455073840) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1826975) (lf 3359063)) (node (node (lf 10671579283) (lf 116554675683356) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 8707691955289546227748) (lf 1630279) (lf 1630279)) (lf 7315742797) (lf 1135014318145765392)) (node (node (lf 31338833158153) (lf 900814488306450476) (lf 31338833158153) (lf 31338833158153)) (lf 100949364644900102929432590) (lf 8523833459) (lf 102265520914490))))) (node (node (node (node (node (lf 548869) (lf 1144016568389754938) (lf 548869) (lf 548869)) (node (lf 101716168335525) (lf 1135001672419377196) (lf 101716168335525) (lf 101716168335525)) (lf 8781650092566125265038) (lf 17114833147)) (node (node (lf 110512261177481) (lf 7822176171160722800656) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 954876377143345230) (lf 1450033) (lf 1450033)) (lf 2023575) (lf 3391773)) (node (node (lf 9731940489) (lf 83569326686232) (lf 9731940489) (lf 9731940489)) (node (lf 12550824107) (lf 140752455139384) (lf 12550824107) (lf 12550824107)) (lf 1585320401457315920) (lf 3440987)) (node (node (lf 837756402512576650) (lf 1144052852273938460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302181895) (lf 1153018273038991402) (lf 5302181895) (lf 5302181895)) (lf 7315497005) (lf 107212584779800))) (node (node (node (lf 1409359877) (lf 138546787147840) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 900822184887844922) (lf 15772000427) (lf 15772000427)) (lf 53331750395921) (lf 16980484317)) (node (node (lf 42332338626571) (lf 927820693310537744) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466419) (lf 1004380791624548364) (lf 1466419) (lf 1466419)) (lf 761939) (lf 3211559)) (node (node (lf 10182728842672787832836) (lf 86865713807388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362592287) (lf 7674584199774221926408) (lf 4362592287) (lf 4362592287)) (lf 7315693637) (lf 3178861)) (node (node (lf 10671562897) (lf 7822257243650597011486) (lf 10671562897) (lf 10671562897)) (node (lf 128106595131529) (lf 8560226106682844512324) (lf 128106595131529) (lf 128106595131529)) (lf 17114718439) (lf 109964249595932))) (node (node (node (lf 13221798021) (lf 1135020368882270286) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 9298113878533520130106) (lf 130304007577771) (lf 130304007577771)) (lf 942163) (lf 2105598)) (node (node (lf 918813498284261508) (lf 774702701744455704) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2007189) (lf 1004399483456716814) (lf 2007189) (lf 2007189)) (lf 2056415) (lf 3506487)) (node (node (lf 188423) (lf 94564442800156) (lf 188423) (lf 188423)) (node (lf 175926223028272) (lf 6493992581253686394892) (lf 175926223028272) (lf 175926223028272)) (lf 7449927719) (lf 3219847)) (node (node (lf 10773348923201055662114) (lf 954849988864278558) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8634004080183119200394) (lf 9224480056519836713138) (lf 107212987695134))) (node (node (node (lf 40133852274697) (lf 711647907975233552) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819243151) (lf 1135020364117164096) (lf 12819243151) (lf 12819243151)) (lf 729111) (lf 3244301)) (node (node (lf 1187857) (lf 774702703086764056) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 1004403883113906214) (lf 3825541145) (lf 3825541145)) (lf 8389369885) (lf 3490121)) (node (node (lf 10268876937) (lf 138546787123228) (lf 10268876937) (lf 10268876937)) (node (lf 117111747322053) (lf 7010591491709087449108) (lf 117111747322053) (lf 117111747322053)) (lf 7315742763) (lf 139651063988259)) (node (node (lf 26940786663461) (lf 92365419708456) (lf 26940786663461) (lf 26940786663461)) (lf 8117504253868195217548) (lf 7852597305) (lf 1144008874291871788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 7822338316140471222316) (lf 128104447385737) (lf 128104447385737)) (lf 53331750412365) (lf 17114816755)) (node (node (lf 2885804043) (lf 7379472327789397770256) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 1144052852273938528) (lf 35737416605713) (lf 35737416605713)) (lf 5973385289) (lf 3522845)) (node (node (lf 11879456905) (lf 7600977376260437671960) (lf 11879456905) (lf 11879456905)) (node (lf 16845856939) (lf 1099000917376532542) (lf 16845856939) (lf 16845856939)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 1279072873654468620) (lf 7527028273677414498334) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503794375) (lf 8707691961886615994416) (lf 15503794375) (lf 15503794375)) (lf 139104127590605) (lf 89620398997528))) (node (node (node (lf 2483134469) (lf 927851487487967304) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 102261024358458) (lf 26941055131685) (lf 26941055131685)) (lf 5436416017) (lf 1720444884831944766)) (node (node (lf 42332338626565) (lf 1143993478645547024) (lf 42332338626565) (lf 42332338626565)) (node (lf 12550824083) (lf 1004399483322499084) (lf 12550824083) (lf 12550824083)) (lf 778315) (lf 3244331)) (node (node (lf 10268876947) (lf 86867861291036) (lf 10268876947) (lf 10268876947)) (node (lf 8523341883) (lf 1153018270757289992) (lf 8523341883) (lf 8523341883)) (lf 6778560549) (lf 3424627)) (node (node (lf 1245328) (lf 918821190502973470) (lf 1245328) (lf 1245328)) (node (lf 8560262138234951729288) (lf 1153052362060709992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976881) (lf 116561319460892))) (node (node (node (lf 4764803079) (lf 116554675683395) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 918844280247222336) (lf 11879686285) (lf 11879686285)) (lf 1990867) (lf 3227907)) (node (node (lf 1171471) (lf 954846689523630104) (lf 1171471) (lf 1171471)) (node (lf 3825623063) (lf 140752454795278) (lf 3825623063) (lf 3825623063)) (lf 1663131) (lf 3375425)) (node (node (lf 10671546515) (lf 900822184887795740) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 6494019602851450667020) (lf 565315) (lf 565315)) (lf 860263) (lf 3416479)) (node (node (lf 125905692598437) (lf 1144001175227203614) (lf 125905692598437) (lf 125905692598437)) (lf 59928551661581) (lf 8389566565) (lf 1135014319756378152))) (node (node (node (lf 84122371432583) (lf 79169132396560) (lf 84122371432583) (lf 84122371432583)) (node (lf 11476983951) (lf 1144030862041055296) (lf 11476983951) (lf 11476983951)) (lf 1777875) (lf 3440913)) (node (node (lf 26939175837705) (lf 9371720692151699734552) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543129) (lf 1004407181917274154) (lf 4362543129) (lf 4362543129)) (lf 138553297895628) (lf 3490125)) (node (node (lf 1269787) (lf 1144024264971190300) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 6494019616045590200356) (lf 117111478853765) (lf 117111478853765)) (lf 15906726059) (lf 107212047908880)) (node (node (lf 31339370061863) (lf 1134999473396383784) (lf 31339370061863) (lf 31339370061863)) (lf 8707854109071898083468) (lf 1693417238545760312) (lf 900827140340645946)))) (node (node (node (node (lf 1138823) (lf 116553870237760) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034107016) (lf 927836087681400876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5436465225) (lf 14020088513050675347548)) (node (node (lf 11476770955) (lf 9371720687753653223440) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 1004393985495842824) (lf 4362477609) (lf 4362477609)) (lf 794713) (lf 3490079)) (node (node (lf 3422724115) (lf 954846690329395224) (lf 3422724115) (lf 3422724115)) (node (lf 2072763) (lf 140753059438696) (lf 2072763) (lf 2072763)) (lf 1925315) (lf 3539297)) (node (node (lf 10551960965571011592206) (lf 9371702681051725103134) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259986953) (lf 1153029268558086192) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930401964) (lf 107212987154460))) (node (node (node (lf 9463472261) (lf 1144024269602144328) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 900822186498523194) (lf 59926403964965) (lf 59926403964965)) (lf 114912858284177) (lf 141304358887615)) (node (node (lf 24740957888517) (lf 9371864802941729341456) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466517) (lf 1004410478438940684) (lf 1466517) (lf 1466517)) (lf 614427) (lf 3162419)) (node (node (lf 117108257235077) (lf 837761893560287260) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325179) (lf 7674728314962298044424) (lf 17114325179) (lf 17114325179)) (lf 15638241445) (lf 3252619)) (node (node (lf 417827) (lf 1134993975837982750) (lf 417827) (lf 417827)) (lf 5302231115) (lf 1657385143260479568) (lf 139651063988252))) (node (node (node (lf 1122313) (lf 1144030862041055299) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 1135017065582231616) (lf 15906218125) (lf 15906218125)) (lf 102762089264516544363790356) (lf 3318163)) (node (node (lf 9731956875) (lf 6198817661073102192664) (lf 9731956875) (lf 9731956875)) (node (lf 4228276247) (lf 1004396186398179364) (lf 4228276247) (lf 4228276247)) (lf 6510321749) (lf 3506497)) (node (node (lf 10330428896601853558792) (lf 102261024309276) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 8707655913298387664908) (lf 1663171) (lf 1663171)) (lf 860233) (lf 3359103)) (node (node (lf 15369281669) (lf 774711501327269928) (lf 15369281669) (lf 15369281669)) (lf 100344827939109294114947084) (lf 16443662549) (lf 94562496806956))) (node (node (node (lf 110512261111943) (lf 1143993478645252112) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 7822347338732888768584) (lf 16040419471) (lf 16040419471)) (lf 1777815) (lf 3178773)) (node (node (lf 10035389090457605750792) (lf 7822257240352062128152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1531963) (lf 1004407182319927344) (lf 1531963) (lf 1531963)) (lf 778271) (lf 3391829)) (node (node (lf 2080595987) (lf 954876376337989660) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172896167502018) (lf 8707655926492527198244) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15772246187) (lf 954870333050617872)) (node (node (lf 31339370061861) (lf 837764095133827116) (lf 31339370061861) (lf 31339370061861)) (lf 100949364644900102929465414) (lf 8389615731) (lf 954865381221621818)))) (node (node (node (node (lf 1597587) (lf 6442999872) (lf 1597587) (lf 1597587)) (node (lf 10994736881380184383522) (lf 9371900847131911159852) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 5436465169) (lf 1711436585663037532)) (node (node (lf 13624500363) (lf 837748701971038224) (lf 13624500363) (lf 13624500363)) (node (lf 11879686289) (lf 1004407179635572744) (lf 11879686289) (lf 11879686289)) (lf 729113) (lf 3227941)) (node (node (lf 46731190509587) (lf 1143997876692320280) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564735) (lf 140753864745076) (lf 1564735) (lf 1564735)) (lf 7852597349) (lf 3260771)) (node (node (lf 86441664369572064459407374) (lf 774706003769131038) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 1153025970560024632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449960527) (lf 4295254044))) (node (node (node (lf 10000375941) (lf 112163273048140) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 7822347331036307374138) (lf 59926672416781) (lf 59926672416781)) (lf 114912791199888) (lf 9408965512754617893054)) (node (node (lf 112709673787531) (lf 9298113855443775946768) (lf 112709673787531) (lf 112709673787531)) (node (lf 2007225) (lf 140752454778892) (lf 2007225) (lf 2007225)) (lf 1810635) (lf 3309875)) (node (node (lf 1677910035) (lf 94562295316508) (lf 1677910035) (lf 1677910035)) (node (lf 35738356228145) (lf 9002947931467330224136) (lf 35738356228145) (lf 35738356228145)) (lf 16443547813) (lf 3449251)) (node (node (lf 1466531) (lf 7822338308443889827870) (lf 1466531) (lf 1466531)) (lf 99740291179273090748661770) (lf 1657384043480219696) (lf 900827138461597726))) (node (node (node (lf 13745036271621) (lf 139651063988320) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879669903) (lf 1135019264605519936) (lf 11879669903) (lf 11879669903)) (lf 8117540287063797563540) (lf 3227913)) (node (node (lf 13892722831) (lf 711652310450946072) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 1071979317867429924) (lf 1515577) (lf 1515577)) (lf 8389369941) (lf 3260741)) (node (node (lf 10330573028832560971784) (lf 112155286831132) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734143692805) (lf 1153035863212032012) (lf 46734143692805) (lf 46734143692805)) (lf 128108474212521) (lf 3473791)) (node (node (lf 11342766215) (lf 837761896110571560) (lf 11342766215) (lf 11342766215)) (lf 130305886871693) (lf 1135041812513980628) (lf 954870334929666092))) (node (node (node (lf 92919001325701) (lf 9297870661063897497616) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583311) (lf 9298113888429124780108) (lf 16040583311) (lf 16040583311)) (lf 2023647) (lf 3408153)) (node (node (lf 114908697059469) (lf 900803493190172696) (lf 114908697059469) (lf 114908697059469)) (node (lf 11585104751532957843482) (lf 1004407182454145074) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 12986944728738600517712) (lf 3424599)) (node (node (lf 10671579275) (lf 1135023662652096540) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 1153018272770555942) (lf 5302198343) (lf 5302198343)) (lf 7315742765) (lf 1144021517400522768)) (node (node (lf 57728185999397) (lf 918828887084367916) (lf 57728185999397) (lf 57728185999397)) (lf 131405532717199) (lf 8523833451) (lf 102261024383034))))) (node (node (node (node (node (lf 90119) (lf 1144021520219095098) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 1144008871808335916) (lf 128104447402149) (lf 128104447402149)) (lf 8781650092016033906830) (lf 16980599027)) (node (node (lf 110512261243017) (lf 756683908678221840) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416605737) (lf 1135023662652194900) (lf 35737416605737) (lf 35737416605737)) (lf 9076798002143725928598) (lf 3440925)) (node (node (lf 11879456909) (lf 1134990677303099416) (lf 11879456909) (lf 11879456909)) (node (lf 12550824091) (lf 1004417078864248894) (lf 12550824091) (lf 12550824091)) (lf 843877) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 6346436652957855711262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912794631) (lf 8707691958588081111082) (lf 6912794631) (lf 6912794631)) (lf 68726792233005) (lf 900827138058944536))) (node (node (node (lf 2483101701) (lf 138551552344128) (lf 2483101701) (lf 2483101701)) (node (lf 12550758539) (lf 918836583665762362) (lf 12550758539) (lf 12550758539)) (lf 5436448785) (lf 9445872513900345131228)) (node (node (lf 24740957888523) (lf 954842291477413904) (lf 24740957888523) (lf 24740957888523)) (node (lf 3959840787) (lf 1004384090159480844) (lf 3959840787) (lf 3959840787)) (lf 761931) (lf 3227943)) (node (node (lf 10182981044251920580612) (lf 900806791724777500) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8523358271) (lf 7674593206973476683784) (lf 8523358271) (lf 8523358271)) (lf 7315693605) (lf 3285391)) (node (node (lf 1294488) (lf 837756398552432670) (lf 1294488) (lf 1294488)) (node (lf 8560262142083443769540) (lf 1153049061109858372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17114718415) (lf 112163272884252))) (node (node (node (lf 7231862348606289805445) (lf 1144027568137027662) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 9371900854828492554298) (lf 11611234469) (lf 11611234469)) (lf 679955) (lf 2105596)) (node (node (lf 918828891648401546) (lf 837753097467166744) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098979476094877844) (lf 1004407180038225934) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1826971) (lf 3359035)) (node (node (lf 10268893331) (lf 1135001672419213340) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047669808) (lf 6789140486433576091660) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6912794663) (lf 3244411)) (node (node (lf 10773348921001831055364) (lf 9298113863140357341214) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1679437) (lf 2007157) (lf 107213658521640))) (node (node (node (lf 40134926016521) (lf 756683904920027152) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583345) (lf 1144027563506122816) (lf 16040583345) (lf 16040583345)) (lf 680007) (lf 3244303)) (node (node (lf 9346855575561) (lf 7822194189957278826520) (lf 9346855575561) (lf 9346855575561)) (node (lf 466985) (lf 1004407181648838694) (lf 466985) (lf 466985)) (lf 14832804045) (lf 3342667)) (node (node (lf 12416393353) (lf 139646432968732) (lf 12416393353) (lf 12416393353)) (node (lf 125907840344261) (lf 7674701299961603538964) (lf 125907840344261) (lf 125907840344261)) (lf 7449960491) (lf 107212047613968)) (node (node (lf 31338833174565) (lf 1134999473396121640) (lf 31338833174565) (lf 31338833174565)) (lf 8707800064226900869260) (lf 206715971502168) (lf 1144021519279570988)))) (node (node (node (node (lf 1138821) (lf 113262784528448) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 918828888426643500) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436465229) (lf 17114816747)) (node (node (lf 5033287691) (lf 7822194185559232315408) (lf 5033287691) (lf 5033287691)) (node (lf 4362477613) (lf 1004379691844468744) (lf 4362477613) (lf 4362477613)) (lf 729173) (lf 3359007)) (node (node (lf 14026940553) (lf 918817893310365720) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276715) (lf 140752455188542) (lf 105015911276715) (lf 105015911276715)) (lf 1925349) (lf 3473761)) (node (node (lf 10478164980977407000588) (lf 7822176178857304195102) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 8781478938181588418608) (lf 13490512007) (lf 13490512007)) (lf 139104127393965) (lf 107212585041944))) (node (node (node (lf 2483200005) (lf 954873085252239432) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 1135009369000771642) (lf 26941055131661) (lf 26941055131661)) (lf 6510223377) (lf 1720444884026638398)) (node (node (lf 24740957921293) (lf 7822320286348798918672) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376418857106) (lf 1004403881369075724) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 680011) (lf 3457325)) (node (node (lf 117108257235091) (lf 1134993975837704220) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 7674647250169005228040) (lf 69823216705567) (lf 69823216705567)) (lf 15906709733) (lf 3178869)) (node (node (lf 303139) (lf 927828389891932190) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 1153055660595642472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449944113) (lf 10939531292))) (node (node (node (lf 2617368583) (lf 116561319559252) (lf 2617368583) (lf 2617368583)) (node (lf 15906250925) (lf 927851479636181056) (lf 15906250925) (lf 15906250925)) (lf 1728659) (lf 3252619)) (node (node (lf 43432789811215) (lf 83569326391320) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228325415) (lf 1004407180440879124) (lf 4228325415) (lf 4228325415)) (lf 2056347) (lf 3408193)) (node (node (lf 10671546503) (lf 918836583665713180) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 6789167508031340363788) (lf 614467) (lf 614467)) (lf 7047274569) (lf 3441021)) (node (node (lf 15369314469) (lf 9372080983420424912926) (lf 15369314469) (lf 15369314469)) (lf 100344827939109294114947140) (lf 8389566549) (lf 878304193461829676))) (node (node (node (lf 92918464454791) (lf 954842291477118992) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040419495) (lf 138546787385408) (lf 16040419495) (lf 16040419495)) (lf 1827033) (lf 3457297)) (node (node (lf 10035244958226898321416) (lf 837753097870065688) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825541145) (lf 1071979318270083114) (lf 3825541145) (lf 3825541145)) (lf 794719) (lf 3539277)) (node (node (lf 2080612379) (lf 954875276826345500) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 6789167521225479897124) (lf 125908377247941) (lf 125908377247941)) (lf 16846282987) (lf 900827137522073616)) (node (node (lf 26940786663433) (lf 837764092986343468) (lf 26940786663433) (lf 26940786663433)) (lf 43435743043599) (lf 206715166064696) (lf 918841538850160698)))) (node (node (node (node (lf 1597575) (lf 116561319460928) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9298086849239174463532) (lf 1400875) (lf 1400875)) (lf 44535523123217) (lf 1711436586065756268)) (node (node (lf 13624254603) (lf 837748699823554576) (lf 13624254603) (lf 13624254603)) (node (lf 4362477585) (lf 1004396184519131144) (lf 4362477585) (lf 4362477585)) (lf 6510288921) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 9298113859841822457880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980074669) (lf 1099008066416705644) (lf 16980074669) (lf 16980074669)) (lf 1990851) (lf 3162467)) (node (node (lf 10551960982613777399830) (lf 6862963501421172195358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 1153051258790969392) (lf 57729259970569) (lf 57729259970569)) (lf 9298226494919463764140) (lf 107213658325020))) (node (node (node (lf 10000343173) (lf 927853686511222860) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 7822338323837052616762) (lf 59926403964941) (lf 59926403964941)) (lf 114912724066449) (lf 9445881521099733975230)) (node (node (lf 42334217805837) (lf 7822347307946563190800) (lf 42334217805837) (lf 42334217805837)) (node (lf 2007219) (lf 1044957718492545036) (lf 2007219) (lf 2007219)) (lf 1007643) (lf 3195187)) (node (node (lf 14295441557) (lf 92363272028188) (lf 14295441557) (lf 14295441557)) (node (lf 140200551866527) (lf 8560226073697495678984) (lf 140200551866527) (lf 140200551866527)) (lf 16443613413) (lf 3375481)) (node (node (lf 1351843) (lf 1144001175226941470) (lf 1351843) (lf 1351843)) (lf 7181279307) (lf 13577299093589848621104) (lf 878294296917508126))) (node (node (node (lf 13745036271623) (lf 1144030866671910996) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707655931444491223180) (lf 1144024264971190336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 102762974726248130400632852) (lf 3326211)) (node (node (lf 9731956871) (lf 6862900447727854010392) (lf 9731956871) (lf 9731956871)) (node (lf 1396149973103820822) (lf 1004399484933111844) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6510321741) (lf 3522881)) (node (node (lf 10330573011789929414664) (lf 1135009369000722460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 1153018271025725452) (lf 1613893) (lf 1613893)) (lf 860201) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 9371720700947792756776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 100344827939107644646129676) (lf 16980549861) (lf 107213926957100))) (node (node (node (lf 84122371432581) (lf 711647910256951312) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819161231) (lf 954873078608461896) (lf 12819161231) (lf 12819161231)) (lf 1728711) (lf 3227925)) (node (node (lf 10035389090457605734408) (lf 837753100017549336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34638576115755) (lf 1062972119417978928) (lf 34638576115755) (lf 34638576115755)) (lf 1827023) (lf 3424597)) (node (node (lf 3959676955) (lf 113256140750876) (lf 3959676955) (lf 3959676955)) (node (lf 8412670170696942895236) (lf 1153018272636338212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613) (lf 89619862126608)) (node (node (lf 26940786647049) (lf 9297996777246626889772) (lf 26940786647049) (lf 26940786647049)) (lf 100948774286038799349235726) (lf 8389615723) (lf 954870335869190202)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087014976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 1135001672419639340) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 53331750395977) (lf 16980599021)) (node (node (lf 7453250302387237781643) (lf 9371783738148436525072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653521) (lf 950373879711924232) (lf 11879653521) (lf 11879653521)) (lf 14564368585) (lf 3260709)) (node (node (lf 15944596496389) (lf 756691601501437980) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362592315) (lf 7674476113383164837896) (lf 4362592315) (lf 4362592315)) (lf 7047258181) (lf 3309923)) (node (node (lf 10671579279) (lf 9297933719155262193694) (lf 10671579279) (lf 10671579279)) (node (lf 99135754527527676485861384) (lf 1153029269094957112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927759) (lf 10939269148))) (node (node (node (lf 11074117765) (lf 1144026468625399884) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 927843784262795322) (lf 59926403915789) (lf 59926403915789)) (lf 114912791167120) (lf 17249059068)) (node (node (lf 95117487743109) (lf 9371900831738748370960) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443187349) (lf 1004392886386851854) (lf 16443187349) (lf 16443187349)) (lf 2056413) (lf 3359031)) (node (node (lf 2080579607) (lf 900814488306286620) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047669808) (lf 1153035862943596552) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15369543845) (lf 3506553)) (node (node (lf 24741763391493) (lf 918821191845249054) (lf 24741763391493) (lf 24741763391493)) (lf 13893214411) (lf 7852679219) (lf 927848736225869854))) (node (node (node (lf 40133315338245) (lf 1144052856904466556) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819243175) (lf 1144026463994478656) (lf 12819243175) (lf 12819243175)) (lf 9003002018649834406036) (lf 3293449)) (node (node (lf 10671480971) (lf 756688304577249304) (lf 10671480971) (lf 10671480971)) (node (lf 4362543145) (lf 140752454975524) (lf 4362543145) (lf 4362543145)) (lf 6241820701) (lf 3293509)) (node (node (lf 10268893333) (lf 113254932676636) (lf 10268893333) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 1153011674090078222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542600) (lf 3506559)) (node (node (lf 15503532199) (lf 9371783751342576058408) (lf 15503532199) (lf 15503532199)) (lf 130305886822541) (lf 17114783987) (lf 107213927219244))) (node (node (node (lf 110511187370117) (lf 6346436645261274316816) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697633505422) (lf 9371900864724097204300) (lf 855780697633505422) (lf 855780697633505422)) (lf 1826967) (lf 3424537)) (node (node (lf 9731956873) (lf 918817891968090136) (lf 9731956873) (lf 9731956873)) (node (lf 11585104749883086422042) (lf 140752455090226) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 12986944728738600517712) (lf 3490135)) (node (node (lf 12550660251) (lf 1144030862041055260) (lf 12550660251) (lf 12550660251)) (node (lf 6912811079) (lf 6789194546121779052586) (lf 6912811079) (lf 6912811079)) (lf 68726792478797) (lf 107212584484888)) (node (node (lf 31339370061833) (lf 927836086473326636) (lf 31339370061833) (lf 31339370061833)) (lf 8781650092566125297862) (lf 8523833403) (lf 107214866743354))))))
set_option maxRecDepth 524288 in
private def p20504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc59487310385081615a803f164a086c58f81af16462cfc1028b39047e15d434c87430d5219d2102c20517fd086e06580c7040a00fc592825b1652086c11a8b39056e304c15a8b3d0d422c8c383802f0dbe041c00783c707be0d8c59a421b818e096c59480cb007e2c9412f82650a0e2c9a104c2670c4a00fc59281af04ca2fe2065c0c705622cc401f8b2503ce097c59340c78a1608243998b1f040a00fc5928a9f15420c141848307165208d459c83dd020e003e063800f0195082615a803f164a081410482b7167a14ac28582f505622cc40d78b23005e0c140e48b290d321d0c354821b05c6274a10dc2b1166200fc59281af03ce2c9c1308b21011a086a104cb3305622cc460381e30d562ca428582f5007e2c940d78209166e1484131867b16751aae182850a8ceb00fc59281af0d5619d45944c158116087a609c03f164a06bc15b82b5167a2c8c295802f038d142e102850b16722ffc59f4c118a5e30062a482090ac12ffe310831a8a17142c01f8b2505622cc40d781e7164e09845908bff04b22ca42b2808d043e1ab439a869d0aea0ad45914bff807e2c9411a8c008a17142c01f8b250a4e2ccc1588b31035e071434c87430d521aac5948565059e2c9c1308bf998222c82355c2b117fe2cc2285c03f164a0ac4598823517fe2ca2284cb3b1642090e2b38c10840b090c1028b288a0f2c84126c04f035e09340ed85070a1607145fc8c10849b06bc35186a50e861d1434c86ab038a14246084205845600fc59281af049e093459c8205163d3046046821e980b19e4393869e97ff096412d8bff164d2fe65fb869897eb1c1c36f4733807e2c941198c0a8e631a643a186a9007e2c940d782670c4a08721eec3dd07c21342102c5650116304410246dd871e007a1b0c34d08a20d82358c1af045a023410d86ad0e6a1a740e4467b8ace087435687350d3a0712331c1bd007e2c941158239045a08ec58f8b291672025433d43798a6e00fc5928021006600bc0168b3516462c7c1a8845906f10b2e59d82078a8a159c33142058d3200fc592802d035e081459381c90386149c0f28b39049e2caa102c205166e152434c803f164a00b40d781c90386146c0f18560840b1a6401f8b25005a06bc29081c8807f0b0c59e803f17ea08145988207059519d60458565043d198e0d986a30d52076c003821e8c9f1d1433146498d5a1a9c5f646258ace2cea30fc649001916661678b30879b0b3c0278b33079a076a29fc1b103b60b4c0278b3304e22c821e6c545079914f606485990c4a187c049453986a20de61ef837886c70d34294845106c50fb61698b2685930b245984251893e117a01fc3ed165606dc128822b0a7e2cd41a6853903ae003c010803f00862c7c591822f047a2ca459c8c050ada08a416182b9165e0c5459e8b310b2e14a4228864e8a730944115853f166a0d341f68b2b0a3614e429e8b39167a08f41188b1f165200fc04a82c105660ae45918b2f1662032422880310c9f0f1c32783628ca319d4325c7430d690f361398b3a85df174c09486550e65094e1a683630ba61b74393873084a30b0c59e81b705722cc4129803f04a2075c29a82cb8bca2cda129c2b916620acc59782c116460b0c59e81b7163e00ac129853f166a0d3429484510c9e0d8c1e382cb079a2ce429c856d03ae165c007831504510b2e58f82530a7e2cd41618b3d0a520b04591802b069a11441598b2f05722cc43278363022a0fb45958b290596192c33a86b1024e04a405882ef05da0a62165c08b05662cbc0da82b916620fb459586a91806087c5fc856705962ccc59d8279164d193e08a86dd0ca219e460a425385822c8c1598b2f022a0b0c59e85bf036a0ae459883ed048e094c5948b390aca022c10f86ad0c9e1ae41558bf905962ccc6098b26982b0ba40934c1384f22ed2608c64b0d52087a607cb3b04fa2c82606c7430d451a9e32786a698170c145944c098aca0872603c2cf164d301601f8b1f001e0fb459581b7047a2ce433dc3050cf5300e045822f04350fb65fa8c0307d92fe617b8bf898070ae459882c917f1300612c8b2897ff0b3c5994bfd8c4616425fdc56d0b211aee32886ba97eb2c9c5fa8bf985662cba330cbf70cc119ee2b682288cab195433d4bf78e861aa25fac2b905962cc25f9c6a50d6f1d1435b43ed84be2cca1f3c3ed097a0f9a29fc1b7008a14fc0eb4bf18e6a1a722bac527005e072204ec575013a08a25f7c64f0e3614322cac2550a1f1654287859897db06cc02781da97d71d5c3474be988d61a4c39e86fc97cf012c2a181da97cb0d1c5f1c73b0e7a1b425e6c4f717992ac65588ab3090d15c65e281a3076305f400f43ab876211c41d5453b86a2116429d83788adf15c42b784d097c3128c0b54bdf8e161bd63a686f497bb05f404f4bdb8dee1cf43434bd989b6062427f8bd78d0a2f563a6870a97a70ed41e84bd185e204dc0b54bcf89ee0e2c1df843108012f361c584049797184431c4bc98c5a2f1e34a87130ebd0c2e0b982fa81370c2c04d8228978b05340bd81a2839b07342ae82108b17162c2c6851897870a5c21380b101e52f0627a816f17792efe24e82e90bd52ef61928bb8977713bc24584d50a012ee60a18196976f135c21283d0976b2cec59c85ad16552ece277842f092e141204bc49709f9024e049809709a1) (ReplayFast.packedGroup 6 0x1a52063c74d0d09025638887130e7d024e1928bc1011b0d0c01fc68f00671d5c366400b83161a3c3ab8682800b139c1b2845c80070bb424e815a80030004597803f164a06bc54f8aa100062cac0058005045608b411d823916522ce458f81bb0ada002404a809b061a0f740498b23005e04540468033038e1a643a186b5055616fc1028b3c80672a8454f8003165600fc592800504762ce41168b29045606ec2b6809b04722c7c004830d07ba146c29580330b2d02360018b2b007e2c94002823b167207e459b822b15422a7c1168b29037615b404d8239163e002418683dd0119024e01e80c880331cfc3898680800b00145998001165e0b240058001165e00fc59281af05762c8c0178115057a2cf429585bf03920aac00ac64b0d31002e0028b3300022cbc17b8b29001609bc0018b2b007e2c9400c81e303f22cdc2a48015176900865f88666802b2ccc0008b2f05ee2ca40dd82f50ada0924114801503c100660018b2b00422c7c01f8b25047200640018b2b000a2ccc0008b2f05ee2ca4005826d1642008458f80e9011200fc592802d047209bc59d869d0e6a199405c8bb50b5e0f1c2b68249166e02362978592804300145998001165e0bdc594800b04de06ec17a80030495002e0028b3300020fb45974003800a2ccc0008b2f00060bdc0638b28800700045978093167a16fc01f8b250a5606bc0df8b2900422c9c131826103d62cec590808d04421ab439a869d0d721c6c15580030016072428682350a822ce46088b36812700fc59281fd0126146c2938b3903820914103c56d17f907060028b3300022cbc0e08b2104c20fb20e0c005038200fc59281fd0126148459b852716720334608828283fb00145998001165e0fb40f5c25904c6189459440938382024c59d41c1800a2ccc0008b2f04c60fb20dfc001165e001459980c784b20fb2049c0051666024c59b8531057a2cc41678c01164d024e04985ab1671024e0028b3300022cbc01f8b25035e0de429b80c7166e093c3118bfb16520bdc0108b2704c22c8404682210d5a1cd434e81bf03fa024a0dfc03f164a032e0d781c6818f00846088b2680430014599800105a62cba002c03f164a06bc01080cb16520014115822d046a08cc0e08b2b16722c7c12f826504ce2c9c5908b3b03ce07ac04685670a8a2cc459b80c704421ab439a871b057a0004597803f164a06bc59e82070b7e1432063c03f164a032c5948005046a2ce41168b2b0042097c59381eb166e099c59d85450ace0994590808d009e08cc58f81c1037e08ac0008b2f035e031c59e85bf040e143439086cb0cae0a9c00642078a5e2a7c550834d166a0f7c020853c8197008401f8b2504b609ac59581e5164d0016010803f164a06bc00287350d5a082459581e5164e09e413b8508800b00840008b2f007e2c940d7869d0e36032c10d825f04ce2c9c59d81e70ace15145988005167a09541038b38800b06bc2df80050391095601f8b25035e095210dc0cb0d3a008401f8b25165607d410d8b3084ab0afc2ba8b22843700fc59281af039200bc15d8b22840f0de40e440cb804200fc592852b167a031c59581f50125031e010803f164a097c59381e701270af45984021807e2c940d78021164e097c135827904ee2cac5948b3b164208b412186ad0e6a1a7400c4021807e2c940108b2901262ce411a80c681270084594803f164a06bc04982f5018e08b4595826504ce2c8459d808d0ace151432482208127024c063c021165200fc5928019049a1a64590874304fa0b2a049c02116520004597803f164a06bc115822d165609941338b211676159c2a28bed0d461a943a187450d321c640498b3d0a5616fc0e38005800a1432049c623063500ce3118b3c80430004597803f164a06ec12d827316562cec2a2853f0d461d0c34c8019047208ec58f8b390606002200cc03f164a06bc0e181c5004200cc017802d0a4e14ac59a8b23163e2ce459e83df0a75000601f8b25035e0ac459880c7165607d406586990e861a8c0008b2701262ccc00c8b2904e20f34590401981262ccc0008b270032032c34c874305622cc401f8b25018e2cac0fa8207049a303a049c001164e0ac42cc400180022ccc00c80cb0d321d0c354803f164a06bc135827904ee142459440018032032c34d87450d661a643a186a905622cc401f8b25018e2cac0fa81af067a0a640008b1f01d22c8413d826d16762ca42b38c148003000400cc0c70cc62caa000c0c716560ac4598833d007e2c940fa80cb0d321a6c35087430e8a1c1c35486b30dbe0a641808b2900322c8413d80008033039410d80cb0d421c1c36f86990e861aa40de803f164a06bc54f8aa1011a087c2b28b3904aa003c1e383e107be2cd415b80c30032024c2e182ae856f00fc5928033007a2c8c15b836316790c0610d80c7037a09bc125cbb5001315b404a824b04510006595803f164a08b40d78b3b176a159c2d7821f166e2cfc0008009011615242978621163e157c2ca8391078e0f7c59a852d06bd086e60583011666031c595803f164a08b41588b31067a0bd40fa81af153e2a84184830701961a6434d87430e8a1aa43598c0318120a6458f8b3901ca0f7412a800e840b188c29b859681970ac4598803f164a031c59581f51825031e01f8b2504362c7c01680cb018e06bc10282f5061e)) (q (ReplayFast.packedGroup 6 0x100e27b840287ff13dc1ff440589ee1012203c4f7080d18f627c863c8c7313e431c42af837a0aba31bc4f90c6d18ee27c863a8a7f177c29f40098376002204ec1bb01392f1627d8bc4834713ec0d14c31884616045d54c2f832a12d41fb4c2b985a27fc1d783ad086e0d5c61589fc985b0e2c21a83ae97db10645f680dd13fd30ae2c083b5079d30a60a08097892e13bc0ad8623012d309e0a082da984b1b243484c238d0227ba610c4e5061916960b785a4983f1d44376c7130dd930760508190983705bc0c54c198b3616d260bc5f309ca18620e0c4ef038107ae27c861103d5092627782488273127427281388e2312542ab87110a0313bc2804c158bf21c62591c13f16452ca639c85e685bf300433282df05d62ca414a834911d21b4439e873b0cca0bac2ab8c13893a17ba592c4f5027e065a304c4df02420c32244c41317f10b7e600866505be122422fc2eb0aae0a5430442df9802199416f8c01164a199414a855706921b4439e873b0cca2f24247845f1431304618f833e981f0464298460986921b4439e873b179100ce01983408c0f182430385188dc71cf437141558c46055236ccbfd067d1a3636c868c9817137c0908155060e0c32604c16f17710a0e2f782830e6d19d627785ff0a0219d4384475589de092438487570eaa1a062ff8680980f11944e843ed8b6a0fd42bb83ec98032ca450147118e221c4c39f8bc89653125426d84ef16512ffe250845e967f125426d86a288ab110c22a46f9967e0d2233fc6f90cfd1cce27a873297fb031c3674bfb89be2c825fcc37d0739071e26f81c697e313ac27489fd06b228025f6c423085210644fe89fb179e27fa329c00d0e0e194a331c4db02de13d4331445f8bb2117a29ec4f50d5214f43844bb989ea0cc45dc42e785ce17aa342c70b0e9a1a140c64b29965219925eac55917930b9c2f74bb7818e19aa599c5ef0e761be639e8b328de31c4c37c46738db219ca0aec7570de105560ae846502a92ed625b84a903152cfe0ac85c50da1116e224845a967b02c420880f2800b11240024b3b8ab21264033837d082e0e7259cc32706851ca63958728966f27f40588190966b13ac3134b338da20d22592c4ef0cca1aa438887130e7e0bac24a8b2484a3112427485d904a12cc60b6818a965f0b7c1a1466789f6199c0d146b389221aca22fc44909d2117a595c7110e261b541a44b298a021c44389873f092a2c9e1738b258aae17ba591c5f915412c86090818a8b2713d42c949d58892117a3a5c0e70319086e4ea874a807f0c8409f8343007e086a58fc2210d9d2a8619789d189e627424ebc49d13ad24ce24e84e5088604842e7845700ef01dc2f54139888604844994131827204c400f4a9f86ae0df42aa8398853313bc26c85f30531275e0ac80190bd527563a6873893a71a2c389875093a32f240cb4987888624ce2e7845690ff15542dd42c989ca12742e782c88e67065c01f83468e6313cc19185ff052e18b4390c03306891c6e08c818a80ef1bd439c406d80ee01b400f471989de125426c81c08d830b5c17d86c10d931d3436446bf8eae1afa2d1c5a30a151bee1be86f78eae1bec235450b8bbe178428c408d864a0234285424b896e092a36bc6d90dad1bce3ae872b0de51b0e5db84b5031919964e982e3126619944ea89d305c624cc27783630d52275c38887130daa1bdc1a1831f13a2184432386c28def274c49986b9063e0c544e846b989de1ae2361c93309de274c35487110e261b541b189d709f60b8c361831d063e18dc4e8848502fe068c06c887f0dbf0a5c1a446c3926613bc4e986b98d521c4438986d50d6b0b8c1a146b3824205622d2c4f506621692355c2e301251aa624a84db0a011a0627986808d4713bc2ff832d05311a7618f834286c70b8c19384f3092a136c1b1445f826e117a34bc4990d2b15542f744fd892610a427e468f81b62f3a340c32d0c5916962f985a5177119ee06e8bce8ceb1d5c3aa824e8493136c124466781b206b2332c093130d198e124813f0e2a065c36c86968c931cf4361462589b6125c12481590c471c342e2c73d0cfd170e36682838eae0a0a2d2cbc7049516663a6874b0c35165e2ff85908b2b1b3436a87570e261a3c3888197095614022c9c08d032d16461938245848a093a019c0330ea915b6366834086f30c9c27984db06f10ade15b868e8a7f113430685c48a7b1d5c3478bc08a7713e430883370c7914de22484e708bd14c6224845e88b70d9422d452f88660efc1f2450b8286086a284c4d909de1b343848749068a140c2d9861a8a0f14bc2c843ed87660faa1f0c0a103190f7e224845a879b1c4c3884379892e0d8e1368500861f05040ac430d82e6062a184c18b060f031c33e400b82de04fc0058196860b04fc10d4301863a0d1217bc4f9067218da169c68f0eae0b3e36683448597168c2d28518859304840e3c443038d0afe2fc8618856f1d5c384428389e60a0a14cc5010e121d5c141c7550c5909ce5dd826d868609ae38887130da9099e38482638eae1d5212ac5f3049f13cc193862c849713cc198862c8493125c28042458eaa1d5c366834284431d343a5421b89ea0c840bb819684131be438987510c31081639e86f683fb1d2c3a6875883d70cd431b41c788ae1bdc39e86870315070630c8501037f2f543a540c98e26) (q (ReplayFast.packedGroup 6 0xd762aa873d111606944cc84290916135427f870f0e520f1c27580d113fe10cc1df83ff0802166c07d87270b6903462aa816f0852122c26a84ff0e1a1b8c384815d17d61cf40a887d50fa20df41cc839d07560d7402480d100d2196432d861f0c9e047405c8712877b27fc0718c230ae100361de800c889b03940d443b1940628140be89fb0852280424584d509fe0ec438643db85ba1a521e0c5a7080d0ec63748c3487570df438b438d88d20fda0beca01127a300439e8a0309161354280870b05e2031c0438bdf13de03940d4814917c2046459b8a0309161354280870b0dea1cf404382f117be27bc07281a902922f8408c845506ae115c2e38133025a13ec21780c70e12098c0ae84a30fa61f5c275817d086227fc622838d075a15742ad83b116620eaa1d8c4eb09920f041ed84870c4e142c32243ab89d61344226858b183a0faa1c6c7d30fae0e3c1d8847682fb1cf404384a30fa61f5c1d483ab071e0e342ae801f0c0e05f423b49ef8e7a222c0d2899902de122c26a85010e16031c38d873d034a26640b7848b09aa1404178870917d6021c5f0813b032e0cac18a89ee97bf1cf404384a3140613542458a050a021c2c38686f50dd2173c5ef845706ae0bc408c8be10906317262fc32b02ee2f2a62ec3ad0a96179a38bc1430e2d316e2d083fb07f211a425a81948e6b166c31e46238c461cd262cc0651871315e24084069673050459c4c55865e2c92379c3f50de618aa629c3b3079d179624d85c708c60d5c1cf85e50735314605083ea989f03340d14c4d8dd61a2217bc60505ed312e2f98c4298930ce4623c6110c6d31162f88605140e310e2d0862a9773152c1d6424b896618aa104cbeb04c6092c5dc41398be613942e78209027131062f9862a8033019424d85551872006461e4c3f82fe068a39ec73d0359179623485e502b5303e22885e68adf17fc31643fd8b8e303a1e2c56f07fa0f1261ec2e90bdd30ce1c5840088ef13ec241837b08ee0e2c26889ff07660fd41fb85a1019a30cc5034c3b87860f9261cc14105d2056a61bc37d07ed30d62e785550bcd308e19c83331846281a619c339034530be09f816f03292f7e26a85cf17762f7c2294bed89b614040b7870917d6065239eca0317da1cf2616c6f50e161402615c70b09fd30a617481589827053400f4c038be618b25f3c4cd080d1d6e235875b0c6123962ec846280ef01dc22b475789fe2f7c22b474d829a045a39ec8e505d224f44728a030e9a050439a870d0b8a127435981590e7a28023a6c8e50282239449e8a050e9a280450187350e1a1714374870b0dce136c3ab810f093a056408c849d177e17bc2e3854b074215544fd4bd98ca61bf21d0c49f08c20e84615475791ca280c17488e5127a136c3ab8c2896730ba4359475797b22804472893d140601543ab82e90e6a1c342e286e90e161b9c384815d09b6127439e815908d217ac2f785c70a96155459c89fb06ae127c22d8c2d13fa27fc1da83cf0b560fd239ec4e9093a046439e89fb0bb2127c2984bd9927a239450187350e161bd426d8121093a11541ab870d00aa2ce45e8c2e9177b1ba46094b398a9615541d589fa8eaf239417487569647139415f47578eae24f450284e511ca30a4501475791ca0ba449e8a0509ca0154472874d1402280c39a87090e161b9c38686e9140a280c27788e5093a191c58981410bde1bdc2a5855506f627ec24f8c2a8e9b04e437a870b0e6a280a3a3c555073d1d162e78bbe8e870254282473d8dd21a5239dc3b507e91cd626d8bbc8e5b0f3c259861a8e570efc20047278aee0fa21bac53306e91c8e14f811285cb0b946144037806e00ec22e471f8b8e1c7608c84608c2b171c2bb861487db13c41f6471789e230ba312c4ef0c4916562778594801713d400542538a52094a2b8c4fb0ae11c4e2778bd88e0f05dc591470585c62ce2381c4950d451aa627786a88aeb07cc5f341b38366300a0d7c1af0ae91c062508bd0833313d40cc450589de1412155c1b50555076e0d881da843f06cc10f421d836608721afc34d06bd07160d781c4839306bc0e443f789e20fda22bc44308ad114e22184528a0713bc281462d89e618b20cec4f50339065627a8194833713d40cd462b89e618aa318c4f30c610fee27883fa87eb13c41fa43f989e20fe20e1c1af0385195e38986568ce31c4c338468b8e261a2a372c7130dc9193639a864c8cef1cd433b465d8e6a197236dc7450db51a6e3a2869a8dd71cac37546af8e561aba337c72b0cdd170639e85c088d71cf423546e98e7a1cea2b4c74d0ad11b863a686e08dcf1d3437446cb8eae1b9a363c7570d8d0ef636583bc87131c1c1c4465f8e0e197a33cc7270cf11bfe3a186fe8c3f1d0c30f46038e8e180a2e0c72d0b8115a639185688a1b1c7428646ff8e2e143237ec71f0a1912e638284b88dcf1c0425c46e18e0612e2235c6fd08d5195e37f846a877b1b9c1de43898dc20e22006c65700191936326800c954317fc0bb8aa089fb13bc27e4bcb8286065e27a8196977b125c27fc4ef09fd116e24f84e708b518be279862e89ef13d45de42438366090a227c4f917950dd61a8837486ef0d441bb409b8376026a08bc44f022d075e0db81d683c306e40f044638892118a22ec44908b911862248460878b0d541e2440189ee1002114c1bb0451) (ReplayFast.packedGroup 6 0x12c2a24ab5865628c2553c4fb021a06a2290c4f90c862b3213cc4f90c862bea130c4f90c862c3a0e2c4f90c8900ee0e181c50a562aec2908ab70a5a2ad4013802f151e00ec553424d849a099412f8ac0849b2b1c121c26115cd001e0038af904f209f4571824d1589001e2b38243043e2b1400382770a8a2b8a22cc9d913120ca44ef403b88b200ea2a2c54503b506260b784db0311303e1608c0182d6069a2bdc48b0af52fc63428502907313ec0d44533805a070a1d2c37d08260fda1bbc83b1072007a01dc3a50a6600ec1bb4bdf892614120b0c4990aaa05825d5c4db04da14025d1c5550f49281e20f8a0691171254211888a96d315544184b5b8fae10a4211882a8faf20c420a88428eaf122c3ab45738ce61c5204ec0b101ed026e04e8573013613420c8c7d70bdd004600880130a15063e27180b7031d061e0c384ab03212d6626c8b41892a1402550c4d709fd1b0e26b842309fd024602080910189011638586e7018e136c36140438086011422e47d58286125419887d50413082428043e187c2044a3e9c6e90b8a2a823a1c49508521d0c34a4005893e116c00285c702321f4a0dac1b1036a0b6259bc4af07e92cc62d3844e82b312740ac4aa1893a2a845df4b198dd21a5a550c3fd02b11cf630284d08cab101420184830c4713340d145a3893e0012223c4730a6100f601e804108b9035e285863a80f3035406b801e80df01e4037801e876f188c35943958c6e168c31c4389895e0ed41db86f70dfa01341c44097883e136424b84ef012e0564012839500b60e5c37b84af088e0f441e7857f0dfa195439e455d828605bc198855d032d281e1ac84d517a61b9c6154095977e0254124427584ea068a1adc4d506b51d360bd874c843717ac10d861c940b163c1f54a03876a0fe2500c4cb0c7127fe2d0862e829f053c6094077891e01da1edc3db0bdd1c9624e87248df713c437d49fb8b0227ea4fec0b109c606324fdc5f90c3527be24e8c5893af161c30d470389b21c0a4ccc49513311d6e1be875a93a312a42804999891e127448a493d810a084a445c5eb0faf025427f47d5895612a44e847d38282275a3e8c5cf091e17aa39ec1290152194a39dc17309ca063239ac42f0a050ef624a83bc8e4f136c60d4595864a050c2ca83428e4b171461c471782421892389c0e3179d195e2e7861882e305c4329464f9646189e11086908c3f048426f83091671156e2ad86828c0f0efc07184068bc3171c23b420984121c222efc35509a1162e2e787188b131324280457b89aa13fa2aec2b71775156e5f58c5e8ab312140d1452f9776132619581770e122fac5e544778dd22efa236c6fd17ea0d7a0cac0cf0329115e11084dd0c3110060bb8c5485cb018c17243ff82862a821edc6570e7d0e361c681948783050c0ca43bd97ae14021d8c3cd0a010eae04880c28747184431e439f823205aa0bec38b07fd00060be800117fe1cf20bec73d000204dc3238a03140a136439e8001094213bc49e8c01092a1404385870d0e1e1b9c3748729073e27ec214855507b60e8c4fe850f0b022c645d585b5087211042cd808107022d040be81030726314c20343a38a6e171c2f3439f927a280c50284d9092a140438582210dce1cf4600864700021284002808713fa143c211858117560e7c2e3861c874312cc1ea439f8e7a128400289fd08c20d5c1d183d9074202c4445439d879a140a1bfc3b50d950dd626683e886bb0df439d435b985a115a0d0c1a3033f037c070801e82fb1cf40b5813b08d5059638681618dd2179a0afc5590bcd03460ee80528003280c0be89fb0852280426a848b0e7a13fc384870b04c6031c49e8c0103c6058408c815f076203440d4819f140628040be89fb127a30040f1816102320ec406881a911161354214848b09fe1c2c37a84570b96173c2aa845506b20d6c39e81650e1e1ca4384826302ba1c34221843f13fe00041be80eb0b42281c622837d13fa1ba421484ef0faa1f4c3e887d70b36167c2ce86ff18461c9431e85890d2a11ac2f085df05a2162c5d140d1891610a426a84ff0e161bd422a8bf106b227f41ab873d01ca06944cc816f01a21c4c4ff80a10a5d067e08c8c2301c62cc40d140eb87f603ac2dd4161927a3004501817d13f610a4500848b09aa13fc38686e30e12098c39e87d30fae067c02a8161010201f403881a90aaa0e741be83bc833f0ec449e8c01140605f44fd842914020d740728555033e27f4220800f06b202c45ad837516b1067e39e8a03140205f44fd893d18020ec41ae80e503520524245842909aa13fc38686e907b605ac23683810aaa1c3c394870904c613ac0d083bf06fe281c32285e70b8e067c2f884cf0c5a0c7407181a2833f13ec2688627033e15dc60c840686ff13ec30284d1033e0f020d0c73d140628040be89fb127a30041d8835d01ca06a40a4848b0852135427f870d0dd20f6c0b5847308da1554371870904c610fc4ff800106fa31141cc81a10c8a303c5b441a189f61c240ae837f07f60fdc2cd83b30c7a0684268437f8e1e1ca4384826301d616ec611873486bb078c214848b09aa13fc38686e30dd21c2c37a86e70e7a05443ea87d107b60dfc4fe835d070311c4241816a86ff15541ac839f08aa114c1cc8025023a17442e5838106fe01a432c861f0dfe02a41dc857b07a9)))) (q (q (ReplayFast.packedGroup 6 0x5600a802d000d005615c800909f2005418a864115f6079c56f401580120bd40e2801505720aec56f802f15a101a608381a88013001c0048c131846054402882c1058a04dc5738b0115b620e4034804101ca041407d8a9d158e009c1e540418a3614b4295852716222c5c020853880d330b456d8af503f62a9c54e405188fe13ec2378ae480131524004403b96562eea004c4f909f60cec00482bd05620aec15c81e109f62b6c5678afd161a00bc08a852b03921a7c33c8c1b034e0c6c0a882df0249002615c800715ce2b6c0048af5005b041c41c4009847608b4584800915d9001e034802d007604340038ac5047a2b2c0878acc800f043401d802d000e01a423f84fb08de04040d584bb021e06cc19e8af7047e2b5c1608051184506ce579823d1605043e27c810e835713e457a823d16122c3c087c6210c810406106847f09f611bc080410d807600b4003806908fe13ec2378aa5155e2ab419e8ab3041a040616081a700a32be40d4403b80d213ec01d8101154900ee27d8101005a001c03484fb00762b3456c81a8807700ec1038abe805b13ec028802d020304040d4402d805a01a40864051805a001c0348051021b2b1c1f48acc80a3014457a8ae7062a09e2028c4fb00a203fc0d4405183c211fc27d846f021a069c0b582c100a1043623f84fb08de2c3c60081e103fe1994160820f153609ec3108b0b0b5a2c22028c1f50cca09dc107402d80d2001c0f0805109f20c540168641097500b627d81a902021482003c069000e00b45638549062a1482028c4f909f601444d0832113f101461948323132d00b615c800703c211ec23e847f08de09640168ab115b62a7460d80510cca08cc11c8aed04ba2bd2028c1f703d2090c57a402d8572078427c84fb107215240808315034e0bc43208adf157a2bec55d810e800f0ae40348007005a099455f402d80d2001c18e81e1005a2a940868a910076014433281e90499014627d82f1053e06aa01dc23304b62b0a016c06904ca001e27c84fb041a001c5528aad1552131419d803b04e209f417a869915562ae45fb85670439001e106825f005a014456282591532001c0f4827715c5001e0e18699181a2fdc138800715d501460f084fb0366014460c866483cb16fc155405183f207dc0f28ac91522014456041b38366131612c8277152906ce01684f909f6070c34c833b181a2fdc138827d04ee0bd40d98ae115de09642a28a9684bf13e427d8abf15ae0cec138827d04ee0bd456a8add15a606cc35686a704b22a4c54a854484b313ec0b380ff035508361068259157e2b5c117827115a9096611c8233158a09c4575420d954a2ab4554822d04e22aaa087c2390cc901a60e2806909f6306455e8069021e2bec0868aa30046083415c8adf09f213ec19d825f05ea2ba40f48014841b2af40868aa300462c3c1068995002b0ae415d82b1057a2b7c5688aff163a16fc08a852b05560054065420d961e15240868aa3098e131415c82b115be0834188410d89f6059c08681aa841b07a412c8ae8821f2af4087806883cf07940fb81f915d22a8c0288b14821f078427d82b915be08e43328abb034d01a60f084f909f6043c0e281e70a6601a4332853506060cea034cabd15f620e407281e7021e13e427d833b09f60bd418181a7041a2bc40a88aa30366008c02480690cba1ab229acafb157a08bc5784533954e20e40e2820703ce11fc27d846f01ca069c0a8816b058a2af458e8adf154614ac01683cb8796032a0f3c10f0a66081c12f8b0515be079c574420788fe13ec23782c1040d14ce27d8201034e00e40f6c1ed00a207d222cc6770d5900e60f0847f08de0b0401c816a8403080457d43e989f21164320420d89f60fa40d4420b89f20c5432041d78932281a01cc535041a00e40eb40518416014222cc31515cd081e0d38aa702d5043e27d810f15662abc19e8aad157a2a6c18a81a9154e0a7c5478c4503f61162087c207021e130e58784bb95f60cf4582410f821e2a6c18a8548821f081c27c810f0c810fa604081a6821f2bd4074883903c213ec31081a71612054411e810f03fe2a746228533004e0f2e0248c530d41043e58484fb034e130c25d810f01022c1c1f482df07962502103c83901ca04340e28c0f160a00b40f08aa303f6012455b80690cb61a6c29980cb047e08cc28d852b16362bc41038b1c956f13ec55b4c538cbe01a2607cadf08fe13ec2378c0e988b11fc27d846f062a069c0b582c10a922b6a61ac06b0cbe1a8256cc10d08fe13ec2378c0105822a6c18a86210a922c2411f8ada953713e432141ff95ea2c040ff8a9c83eb2a6c0fa8ad703f62a620fac1ff03ea2a4a54dcaf315b207dc54d4201960a080458a4c2d960207d456d4ae5835204140b54abb95be059c0fb8aa283c30c4c2a481e0956b05cc164454989f213ec609826195762ad44db41e1862613e427d833b03c107b60f68af315ae079c57141ed83da2b4c0fa8ae483db07b40f28ad883c30c6413040518a9201440f04c2b8aca087a54aca9503ca07bc5494a95952a07dc5694c2389f6069a60ecbc70c61306e27d8c1985e2069a609c32709f213ec18f83251351116627c84fb08b2265627c84fb132a262c19789e8932b13e427d83210646265257cc0ff02d52b9e27c84fb06752aee198832d13452ade0a881a68a8b) (q (ReplayFast.packedGroup 6 0x2ace19485f30c622f1c5924ab1893a0bb42f5438d82ba2fac1c64aaf89ae109428143f989e2135c1bf424b84960fe2556c70904c607e43868141064e12ea4fdc0e513f610b45294aab864a050c0b782d295531b5c34e4aa7852e2cac39a42b798be0adc5ac45e589b614020a9c11902a61792005c1210015299e0bb85ff180e1412520ca41065e0c845334a4194520ca45204aa589b2140a256c70b0442034626c89d680eb01d406843e9892a0fa21c4c4ad07111f4e17487d281d71074075415f8932057a002c2e900092a8e62b863a8b6f166c2db4a9d89b227821e0c263078122de2818bbb116d185e30b8714885710ac5ef43a3866a0e8a54dc59b01b92a662f9861a952f169c06e4a75879a16b22cac49705c2165204fc227013d0b9621782e4873b0e743af44358b5a29d210ec43504392a565cf83971741274617889d095270bc404381cb05360852548c58707a92a3e1768348916f106445b45df8896177a156c13f05da0ab2299c2eb0a6529d65dd8505085e22f2503c42f0a09107e20f870893f710a421788a087cf0fac1f383bf087d27e64558bff114d100e0398be081bb037421983bf080527860df861a93af17e44e9c5830c35014e0ee805293a3021c5f04995873601540b54987893e0e9a1b8c37108b925060678c5a82fb169c1df843102f9222e19a8394871b033c1c648398aaa07d2237c59b0b4211bc531482d89b61c423d5c2490e1a1ba4290475797a21c3239fc38517b11cce2e384c68dbb091436e83428e5b0d6441e41db981a076a395c28f06891c8621485048e37046418643b187621b52379c6cf06910606096818084bf125412f4037894604d401b46ef8e3614c212fc6cd0daa098c1e6825e8dbb1b3c0638bb48d8b03345e746bb8aae0a542dd421d8716087235bc5d908b5115e2fc84568d631c444f043db893a0ba41ed46a78d42066c62682788d4313942c3819b13a6186a34fc4330e551a6e2e384608d2b10a420c8a748d0b1cfc33cc3cd16b119de2e78c148cbb309417e465b89322f52328c3450c3b2ff40c645c18e4207e212fc9d10c5906060c0825e85572ff40cd41f18dfe1cba0cdc4e3016e06320bac4dd0b9e0afa064c08d12a9013e04684950b5a1c5436b870d0dd21c2435f8beb05c60c940a180c90b8213dc16d85ef068e066c2e48175009e150c0f882ab17e6076a1b7c5db06de118a30bc6d7068917b624785e98b9e131a2f1c0af031904a61478348808712ec349403d8ca204a201bc36d006e00f402180468b73123c2e7821a85a70b4c0cb427d8b0213940588427031a1a2434686eb0ea609f21aec40b06b9101626e8404811b0b8c04640c982860b5c36283cd019216e22e0c4c70e6e1cfc5f583cd0b7313dc25585008b5b1364280459988ca17aa2c9c753164515d617183488acf1384396456193a606322afc48503d503ee18480fa8a93125417185948a8f0bc40e582148a732ffc544453589c2275a05fc28f017d143621380b30a1a1342299c5570bd114ae5f285ea8a4f10445e945218aaa080228dc3530db9143607986730ddd134621380b30b0a0f52233c4670dc1131e17185ea898b0b8c0a1859289871b4425dc2ed0dd217143248201177e03ec00182d705b616fc08a82ab17e600b225cc4e10b0e0d0c2c9847f8d9e12dc2cc447d8d4a1adc155447b94c60ed420783d488ef191c31b446f886a2f32222c445145a0ca4525444586420cbc53842658a26145c2f1826488831444289855e883f098c31743d988d612e21e9c3d3094e0f62202c48f130d0fa6247849914ed0f2e2068aa0878b11dc3a7425b85ae0b6c155854704b50f06197856e8743161c05983d4871f100c203838b08810cf614a828d0cc90cee14a828f0cc90c0e1468348855b05dc190873284fb186c13cc4a9074109de2c0806884e3127417685ee84cb0d4c2258486817f16142dc40bb817602fc00f425f855a045e0a3811680a7052c02940d1871e03420f5c64703d509763d587ad003d096e35d850c84b3037421a8c32849b17fc2d086f284870a3c1a0421d81ba169c202420f89e6098c37b84b10c59082626d8208841b13844fd420b89261a520f4c49d03d1081e26a87568403127461e41ff893a30e20fdc4450b8107e62ff83230c5907de15282ff042e0acc12b41f589fa10a438787290b7907b6209837d07e902662688099078907a617485ec83cf05fc27d860b09d613420f0c3b50749072628985110ac107162e78bae821b10dc08641b386a2128409b845c8357021c0d541b189ae222a0d5c35106a6128c1d64159824a2e1c11d8b7e824b08b411a8b8c821f043c206841f1059043e41b8413105504361a883530106128c1d4410789aa1a142bd4105816e061a080c83f106a0d6442b40fb85da0562028c29100a101a630b84a90c3901462c185b880830cac3314039819e0f0200aca6d14d21f544d8400993c6173c4f34007800e13ec034810d002a002401c8c228013043400a81010976002417a800703c211fc27d8107021e04941818afb15be2bc40d48c23020a03ec028870115462b34162802700821ac2092c0150202130a087c66515f62c3c56f8303045a2bc2086c015020212ec004800703c213ec57d8b0f040206a461181050606014457882c1042a2b7c1168664820f00540f6410184160022016c1b10ae9) (ReplayFast.packedGroup 6 0xf943df87848fb7152c2aa81ab10151efe24a84db09fe1c2c1108a7500021efc18c882687cb1e8c40f84950a36107426d84ff0e1a171437480e506a20d4c04a89ef167208042e3880b102e152c243898681870f941f1858f018503ae20e84990aaa0df407547bf86a22c8c33b85c711d6205a3d4c4db0f451c96392870c873b0e743404661865a18c205cc5f909ca1cec610861b0056022c05c866118550fe620683f90e122a923c5c5ff0b4218c2331c49d15422b1a305c60b133d146e4a1878b101e210c24b851b108e198c4fb88448cc7146c42389430f16203c42184970f52092433187090e1a1efc13185c50fb61fc4305899f09d22104090830e8fb707e4407451b9086250c3c5851b0f520504505451b92861e2c4218497101e21142d6870b0442031c50882ed0f5224cc420851b0fe218444cf84e7106e14d43ed451b92861e2c4218497101e21142d687150dae146a508c943034d282e4a1878b101e0bb41a887170c4a210408c84e911c9250e4a1884288af1f442e784570e711f6e18987da93ef0c9c14c4943901e1ea435487150dae250c56387f09287203c3d486a90e1a1ba424a8351062a211417184c70fa2250a4cfc4fb02fe177a4a3c49506b5250e420893f8b8e23ae2508ae08913124c24446a58d4a13fa449c16d189d0426084800e8fc302dc083456d885e29d2075c0eb17f1157e5a98b47045a2d3a233c5ff0c5a099e1338b408863250c08c8251127d10ae1718000850715541414365852e0c9c233856c80730d9401c81a686cb251c01c88eb00020b8450f82490e2a1b5c34e89f706ca288c1bcc33702fe157c3334365807223ac0f8c2e106f106261ab88ba825f07c42e9403980022b6c4498297007101f60c082f1033e04cc453403985c600e401d8a1e80e72b2c38a4039943e2b6c449803914222abc38580c700e627f44a340738856267c0b78946807310ac4cf8a1b00fa282c4a3816f143e136c2d1812f026a0464273836515b6224c3f187e115aa140c0c4870901422fac03984310072285a56acadb112610bc50f457395aa2aba215c001143610ac2b94073987601ca3acc0b1155e2f5c0c34573943e2b6c4498947029201f450581370b462f844e88a1100aa0cf42128aaf0ae60272215c2dd0002287c56d8893128e136c553407d95b6224c50f842b0eb219941788adf133e1d6433280010292128409b816b00fa01c438a86d705c605243f187e10d3a0d0c4fb831d0302244a570c13708c12b7e56d819303512b6e56d800095bb0b8c2f74adb943e06942a4899e8eb31c34374865a88cf098c4ff424d8b4218ac12684670eb12b662ff84348b830c8c2e04ad785da24ca56acbd713f92b4e17081410c120c1c3594ad193a22822567c01b003a06142ef400b89be002a1b0c03106c1079608a81e4805b30340164ac9822a16fc177425388a200c42df825295531aa438685c5093a0c3a551c34315431b442e2830e94771aa438a86d714270a5c2ba4913833e15c245ac9730d560b8c4e08a830d5222d438a8aa9147522d652f89730d521c5436b8aa11226069445a82e306060c4c5094aa182a22a82342c2e30d0a1f42550ca5f12e6244c12487150dae0b841a48313051e284a547cbe3098d1f4e0a087d294eb136c0b983c1815e2fc2194c1ad0352052461f42cf86520f0416743a1876a0e82502c4db015e0a34180445582421152331c3290cc5280626d830c883f107c124435b8b9e0d6a4e9cc1f0c3514d60cd84b70a6922fe5008aa2917b105c61b48bb89c602c429348b782e627f2457c149066630fa453c07d02d50c06352850281d3033407483010345226e040816a8ce319c436a407b86d201ec1d4488f89d62812265c33901c618f426584cf080e120c0d1415582aa1402243c43d08b610fa0dec1bd03760c42145c33b00020a2c1488882846f08dc5b6416984be0d120b1c16902c6121a0e6c1cd114d221627289d290f3108c281486f94ea1d420fec1fd041906fe0df8aa08b13136c2c4430b8bf20c2a0e6c2e3117621bc24a85010e2a1b5c0e6834306920c7c147889b062e223a437c8bb09b621ba431c49505311dd61d88344839b22f40e688bf0ee717cc21ac2e30b21073645e8ac9117607344318497086a1c5436b8313111e0a3c54741cd866a184445d88bd09b21dd43b98acf10f222dc0a48715187e1b5c32382e30e2218e4445827b02521d0c4428269111e22bc17881cc959f013c45d4ac99592226a566c5f315812b2e36b8ac6959322ec33cc679158f0b8c34e4ac589b2125c1d8851a8cf319e436a48b78a0622dc2048abc8ceb125433a4ac3828230a2560c2e10b21299e53383c10e1115662ac863c88db0bb42cb434d869a11b2093c115024d2afe26781a2957b0ce42d380e30ca9146e170869c861f0b8418740738946146c00f8073075100de04184a309ce0d942d18437006e0ea4097851b017a30ea4c9c5a1049526364c9858113192aee26b81909573138c2728a80832312540c8418989b60624063870b0a051cfe24a8bec8db72abc352c57301e509d619b817f188e113c242827482cb12542aa816509f9075e1c1873e833b02cc0eb40e782ee050c195819c8047012401180e700d50d7e28f802d06be1b6c3524099813215624eac4a113a9170e2f983290b860d1255bc4950a09092e0ae82630495))) (q (ReplayFast.packedGroup 6 0x18444cf84d3092a1404384815d017e0f1c27681030e160614373851b03921e140d2876d07420aee1898000839318444cf83c709da134c24a85010e1a1ba43858221018e0d4426385350b8e118408c875906260de40d28768830b02fc0a88378821f2efc38f8ac2820718444cf84e7066e05fc2398475093e14ec0d1859b019a043a078c611133e134c24a85010e1a171459c8611133e134c24a85010e2a19cc38686e9017e0cdc0bf851b02061e144138149034a0d6c3e881a30eda046416e80cd062607ac20d800108e602bc0b5805501e1040e308899f09a61254280870d0dd202fc08185e90f21040e308899f017e134c24a85010e1a1ba419b817f0a3605240d281a3019a0c4c2f680ff8fc61dec20d8a04817f18444cf849506aa112c0f384e9017e20343d3883b0d521c3437485c505c62ce4593820b0bde1e243e48185105502fe308899f09d20cdc0bf84950a3610341e5870d0e1e171439480ff187e15640a4859b0626040c0e48b390f4602fc3cc41c9902e02fc3ee41038f0a02fc3c040ff8a3612541e587150ce61c342e2870902ba1034308899f09d20d5422581e7019a0784501859b0a7611cc07f880b105e1e9459c8bc30f0e06943b740ff86a20d4c0e4810301fe0ea20e4c43d039206b2087c51b021e280c1fd837d105506ae0d3851b0f8a10640d5879509b6064417187ba835715543de854b0aae06ac3db419982de0662103c331183a3022074c2e10cfe0c3a018c48b0836140c38a86d70e16088437a870902ba114c103861900d200c425b84b30bee17d4292810701d20e941fb838306990abe2a585830b690a261448300849b136c59041c989460d441a983a70752021c0e442298bfe310a0fac4950b11071627885ff0499043642b85cf10bd03f614b83468187173c3df4007800e0edc28d80c301fa1fc420c849505c60c7c086877f02821414384870d0e2a1afc37485c50dae0b6c1008b2703fe0d1c12181d90a961e5c02a82850f3206ce0e58212821b0b8c1a883530946020c08683ad0f4e152c55d40fd876e001c06183510f6203f4427849f03661e3c3318ac702321b442f0846081fb1ec407e84a315a61e3a07ec0fd0f1e06ce35581a50f8903f61a883530389030e1db80fd018606cc3bc41c585da18246058687177a01545dc41b38f62137c0b9848f06a20d5414b82e3063e14ac32885cf014202c40578859107a223c3ef41858a9606aa085ca8f0691030e07e87b101fa030c42740c5863e1942061c0fd000e146c009801b02161de442c8647083a030c2e3845b090e20f406280b116b9030e0b98b2301861d4408c868b0b4627f441e410b800e127c1a884e90bb20f7a07ec007076e03f43f884950f5a1d9c24f8a070e161c3411086e902161ecc10684d9057e171c22d87a6821712541a884e90e660f7a07ec3b70a3613543f8876708320a5c28187150dae0b8c60840c389ca30843468753057d001e0d9800717fe0edc0d9800701862da43c782ed177a1b4409483190fbd030e28d84950832141438580c70186046407e8a010efd03f6176874314021e92061c4e906a22392003c00716b610e41db83e90882030c41882e3063e2eac3d240c386a215545d280c3021603f4361410b8026007400d801706ee15ec07ec70d0dd20b8c10540c38e5a213a003c4410a3614542898007105e155406185a90c8a0aec42b40c3876e06cc2758007109e1a5407e84fb105e155417a835100260d5400e801b002e18a430280c30bbe09740b686a909b61c2c38780c70e5206340c28c5081fb213c17a87c10642299c42b84f9101d001e1db851b000e20c420c80730af5001e22183b703660fa4220851b038a1ec426a841309fe1c243878729000e030c27d826303f2146c20984eb05ea13c41a883550a2a145c00e801b0aaa06141f583e30182042c07e87b50f3208a4302828f0bbe20b45c08b61055e05b41f88b8905f21b2a0c2c515003615dc2c781f50b6a08a4142828f0b361ea43f340c389d60d440098355003610fc0614007876e06cc28d87b108260fa427f870904c607e427582f506aa112c00e801b0f6a0614003873c838b07141db42bb8b422eb20e2c7f107d21f5c5b484df0a360df456386cf0da2031c37486e3061a0e6422884c68367145c28883b70c8e06cc2ee844105762da442c81c5109d0aee28b85110a360edc32381b30bba110417a835108320fe441988510aaa15ec5d38ba9175e1c34228843f0dc62dac244805506a20aec1608a9505d61f3410a82a106350fe628d83b70c8e06cc20c83e909b201cc27f41b388820d440d983f909ce1324420884316d21e3c1768ba1057a0aec231484389ca1aa460a870b0b8e031c38d84629083210c3c843f982e6110428d843916b62c4c5d48b690aaa20cc41585f907f106ce22081b309ce1ec45d1810f08722ea20d9c84103661dfa421c2ed10b21d0c419484185da1ec43a187a487b705041ed483782920992416c41510fd203e3028ace8fe301cc35447a98672036414044c989ce06ca1dbc81f076e1f1c41687a287cb173c3808816876f146c1f2876d076e1e1440f8419092a06943dd84c90a090ede17483b70a36207c20c87a903210ede1f2876d0a360d441a9854b0aaa202c042881f075a106424f881702820ba41db87a28f7f18641108b2887cb146c20e881f0f46) (q (ReplayFast.packedGroup 6 0x158459141bf98421a1c2e2810281a3108c0df820c80c30344030423b8c0a191a11cc49705c20c7c5d5422f89ca17c425f80c70442062c1fe8618842b020414f8214845b08b411c823d045e2dc2116c23b169208b45a8423b846208ec5a1425d953a141212dc55f04b62dcc1178b6e84b708e41198b7e80b70a4402d42118c22222a014c02906bd040e24e8ac280e31384081405380e2014a0f8c49108a9079e2b5850683c314a41b041c989b62ae20d5c46904b506761a78388830b10744a04167852214320b1c4e1152105562498720827b08440b38212821f193c62f410d884a1b6a01ac035075504162738370820710441d040ff938a173c4e54097936a173c4d84061841a02e2018c3390b4e038c45f84cb0c66156200bc5a702920ce407184cb034612045f34007802e001c03080970d521c245f580311782209a018c061012e005c01880070d5603fa080c2f1113503fe0c986a9035202fc38686e909b612543ea882903d6121438887c70fb602041f285e681e3191c31c40bf8326069a04bc01700c21aac40f40898b8e173c47581cc80c31ec400380170f46013c3d94007802e001c03086ab0f61018640f80078c26005c0c980070a3613c41a58495034e018420c85050e121c2c386870f0dd21ca404487630f4605bc26d81430e221cfc3e387db0bce2ffc40b84430ba2172c37b838307e60fbc2da86e10ac62fbc30140898a92005a030c7d5002d016e05780f28063001c3ff80070fd6005c29e879a802f001c01880170ffd00c600b805b035601843d8878f0062213c09083550896079c41e849d158619f40638317020a1f7a030c1ab002e016c3c78859103e2b341bc885c80b7005c030885d0356016c40f81490a360d5422581a50f621de4044885903ce20f420880b106660c5c61f87df019a0a34079866f0da61c12044c017103e01843b9885c80c306ac02d8149002e146c19b8611034a30fc4cf8779103e1ec406683130fbe0a34044885905c60182044c611133e134c1aa844b03ce20f41da850c80c30c0c36786d1018e088437485350fa220f4273884e80b7005c00387fe8037050437b401783561254003851b06a20d4c00b87eb00361e0c176805b00c2015404485010e1a025c3fb849f075a152c5de4097802e001c3c184950112140438685c516721e6a044c4db0f3501863cd82ed092a0d4426d86a902aa1c3408c81210dd217143fb8003093e1a6c2cc405b8fda1fac3c180f108262f7c38686e9092a131c3cd84db08261e0c5ef870b0dea125405f839708aa1fdc38685c506a2171c02d846302322b0a02dc4db08262f7c38586f5092a0e5c22a87f700b601842a9854f0e1a171411086e70e1205741768761069613a427388010fde17242b383b503c20f4404b857f011204f45ec40f188261d5c5ef40bf88261c945ef401b8356001c00b87eb0f361aa438a86d700361f3c00ec2e30251006e00b80070fd60b8c00b80070fd61e6c354870d0dd212542638017000e1e6c2e386a90e1a1ba41a888eb0fee1f4418c8800802f13ec00b801b003a20a405f87850062209c0bf849506a21e8c12488630e1a0c7437485c50cce11d4087401d802e006c0bf801d0f6a1aa438a86d701e21e4c1768343063a03fc23a866681ff1ed435487930e1a1714374849506a2043a00ec01b0062005c27d801d093e20dc07f870916b21aa43d940ff84c609543d981f10f2103c627d80be803b006c00b84fb003a02fe0a484a104c9007600d8031003a20cc5668786806313a4305401d8a36104c5ef870906fa12540bf83330cce04ec193820e8037007400d899f0be2182c21a88170b16209a00ec01b133e17c4305801710be043438c401b803a134c00b817f0a3602fc27683c7006203c400d87730f65006e23a801b0ee6214200dc6a90e1608840bf80ff06660c4c33381a50036068a07fc5cf182d03c628d817f002e134c05f84ed078e00c440b88270be6162a05fc01d08ea05fc28d83550896079c05f880d102e0ccc18b8667034a0004251876d033a202a05fc3550896079c00e84d3002e146c05f80f106c61e9a078c51b081a0d5422581e708ea11cc0bf84fb06a60b8c19383330cce058c0d284a308762e6a05fc3550896079c24a8857107e1ed41da840d07961c24385870d02ba1b9c37485c505c62ce42f787930946040441a83cf0b560d7200ec017092a13ec28d801d017e215c41f83cb0e1a17143da826502922ce43c940bf803a005c28d849509f602fc07887a7079609940a48aad0efd03c61b180bf892a13ec40687a3102e0f2c38685c504ca052459c8784806320a43b2885710be04343da80bf029200c40d2877c803b00741aa844b03ce005c27d851b04ca05242d080bf9052215c42f87b515ae1e4a00ec3550896079c00b84d30a2a144c2d485170a2217743208bb1021a099c620862f064e209a00dc0cd01fd005e308899f09a612541a885010e121c340ae86e90b8a03c400b81030f46043c263893f0efd005e308899f09a6125428080f10e1a1ba405f8013003a006c00b87a30f6617b412e40f181e218444cf84d3092a140438a86d7017e146c0c282f9060210340e443018602203440b84c90f090c06171831306f206941808303039a13243b843018fba13243ec42f9817e0cdc0bf851b104e1e440a481a50346033418980fe8393) (ReplayFast.packedGroup 6 0x191c02184230fe20f1c2c088f509da097404c85f31231012e0a084e505da05cc2fc869d063e198c36086cd0d9e1b4408f811b05521afc36380c704421ba42e282db05fa1cec591861b040207fc025808b0b9a15941ad4191879606440f041db863e2b1c36686d10d7e1ba42e282db05ae2c9c263820103fe012c154854d0aa2174c0ed872e83c3191c5438043049208e41e38709155a29142768beb151602641d841b189ca0eaa0c8c1ad07960da427282ed093a0f440218249084606c43a181910b021c2c2e685c90a9a097406386e7044217cc2fb8bb50ace214c42a81e087a32b34544436986d20ef61bc81a686d3191c27283cb05da12740d3833902820da40218249012a108c11c86250e8606442c0870b0b9a17243f987f50a9a097437382210bee159c0f0c6fd17ea07821b4c4e505da290c2fc83690d3a0c7c50c86cf0da20a7411086e907790f2e4818a6b14d2010c12483c38e16088415d820d00020c4c51543c189e20ba42aa84150d2e0df439b83db02ba2cda1dec61b040216c45c9436989ca275c58f812880f30da403c420384062f221d1c19b018e1c2c43c41c5876a07121bbc1190c490aee11080c70a6909b60b9819a8307061c07ecbb701ed010e1978043035e09b44b0831f05c603f40c181cc81fb125407e426d919a09b4495859512c109b64b0831f05c209b424b8bb302aa14140e6841906ee25a20d7c2bb035e010c1d187f1000215b41de43a380860aec0d787f102e6136c0d281cd076e1c2438586c7018e088418c8a6b031a062c2fc861b1646028408c85770b8e1c444f181cb05e20a6c1d143bf896218045ec8145070a1bda1dec1a503990ede26d8734874b02bc146865085770aec0214061818e088403042bb8fe207d60fa89b0835f010c15d82490e1a1714374870b0442031c3848beb09b60cbc11c8c5f102220544d88711012a080408181ff13c615442aa854d00aa29441d2864714d617e42e4861b110a15e42d880010dfe0a6c0e58699035e2dda1d2c3a5039a0abc1d3c31900010e960b980d9053e0e9a1d1c1f7058d0aee0438042855f05cc2f14093819a15c2043c7f11205010e049808712a625841718183039a1524495817f02920ccc0d180e312ea106c0218ab683070694060c5491255021e04980c109b628ac24a86a905c61c4438687150e86276c37486d7146617bc09480870a9627cc14d854681ab06944d240bd852e185c39a409f817a0f0c0c180d5013d0306197809301820e8c0d2833306520734066842f05760c54502831300720abc03e81ea857710bc26d85030e2a19cc02d82ba8747136c4d883a3039a0b8c55343a389b60e8c38a86d7039f0b8c09481ce874713f428189b9083219ec4e142af80721dcc50e41cf8626266a060c0930a7a136c1978813102e050c1d186a90e7e184419a870f019a1ca40608a61019e073418a8a6b0c8e084431c87110832166c4f1831305e2073c00082af04290e8e3ea8a6c8713101c0034255885e0f02060c3bf0b4e315c1d14093865e0e241d2849704aa29144a98a2b09b2050412482e1159a1c2438687150126291c37485c50dae26940ad834900aa0a140948aa713e6073406c8a970182044c51e843714660edc2d78200876f0df40ae84ef03da12bc37b4255865e125c0d383b712fa25842d6870904c609541bc897e876f069c0bf82490e2a1b5c1db83330cce0ef41e582e106f204a41898a1c87970de453643bd89060924384826304aa17cc315859b1886181c53043b7834e29ac135837915150ec64e38bc114d50eae2f184b711090e9e21b83e0874b245c47a81a7074a0de448c43a586c2240a1c4c389062a254a1d0cab7140e10640e6821d12e900ce19382e1092e00ca1c4c38904921c5436b831514560b841cbc129063227ca135c2e104d507be2fd81ef08fa15121c4c31511e90dde347897484d70c9c24b834304d62b021b8c6d702520c5c47343478c460e3a019c033068e09ae25483b081fb281c13580fc865f25bc1978a58813318440bf84fb066e312404c844e865f29ec26d82e306e229f41978aa703990dc635487150dae1fc451b82e306920c5c1478a0c865f29ec197836114fd0cbe53d832f137a2d6417187150dae1a7451b81a50c260cbc1bc89bc86c30c9c4314043852e2caa01fc03f00850cbe355896e8067093c1708032831f0cbc3c5415997b6063a092c15902490d3e2d885b3032104960928b72846310841ac83d2845b08b4118423f89d2118a11bc0af09b60d8211ac32f001508ce1198b7684630d3c118823f046d08c65a28235169905660ac8b6f04622dea119cb8504662d5a1b0c3bd03190d7e0bb865d18bd04960928b7e8297052c20141fd83fa1a021aec35d1322262426c85f90c260d7c46a867716b230544c7870b0b8e128409b82210a6e263430d435f958a262a1aec35d126a1aac4ec435d856e24e435589e486b7150c5ec4301884e160418040fb89ca03ea1a8c61106210d3e1168b75170608cc5aa434d89ca109c0588581060227f219fc61d067d0d2e36c85e286630b8c599409988f20262190c2f1114d01f60008333090a30fc239817f0062001c30881bd08562d6438a86d7069201f419e4301896a12dc4e983d485f305cc13e40d78c1a183c16580d684cf0ba43a142658d1a164a0a9c42902a61d0a11ec17309ca))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c0cf8bc305c604961b888b5020a2a22007c22b04b604941ee800e86e31f44546430d86d227b2165c4e713a907d644e8a3f167a28e20afc4a1026e168c29b8a790b8e057a04cc6d10dd21b3c0638bff002a137c4fa82df061a1a5c08c8ad08087069c04c8363008623dc56c8098808702641b1804280f717cc4424043866606b402180990f1a1e3c17187050b221b3c25b80c70336243c03d82cb1215010e04c804306c623a204cc37103ea07240d680d900860b8c47b831b063e090c36886e90d2e242c36780c702e60a3c0d68099121e10dc1bf84df0d6e00521bfc173063e06b419f830d01420464128899908be0d2c47041f586e207240fa891c86e3010c47488ed0fe207d447141c98d521c5436b801c80870dc402182e30392165c18b88f686e31aa438a86d70e0a010a0e4c7731235010e18c8313017e010c1bf88dc80870c4c3238371070e1ae418e81ad01ca03640b385a705c60e1c354870d0dd21c2c11086e7018e12543f884c70e8623e42e385cf11e2005422d849f008607221c3c91b11ee0b8c2728ac70d9e1b4422b80c704421ba400a830d041a1a5c08c890f0b46242a1b8c31306e10dfe3f888d686e323ec3f8891c8697021439142cb8d2e2f8c094420f8596085a0d5c28d069505161718597064e137c2478705086a1b7436686cf0da212dc2fe85fb0246047435f8263018e1ba4317818d0bd617bc2a080a30ba22f640d58145041d0da65938be3165d0d56171810a80eb01d4489410d86862f8c55840f98c22043201ac0f9006907c626f81f0820b12840824353828212ea167c4dd0b71006e24e801a858b168c162845a84bb12643df42178672035a0c7cbc7031d04c61da825c81bf037c098819e805b184c27285f918421cec185831b05fa046405082a50396085c0164297852e0b3a180c35306aa0e2206bc0d7072907d6190848503e90b0e161825684fb07342b981ae84bb102c61b413589b60972082c1350209093e0bf8333049d01160588045155d093e0de81a083df0db4230415b81620c0413e403384921c342e2870904c61afc24b832705c205040198aa905b6093c20f82d702b6046c0f74277898205b4377425d8846140c38580c70dce088413b41c983920da44874043808609721b4c8f3122224340b9831f0bf21064284850300c31b1c385806105f909de13b85c70b020da430d425d8846160412e83698ace2ed41ab871c86cf0a1c15d86f284ff0dac23041b9837206ec13f4131826204121adc4f106fd0d363268bef028a0e1c23540fd81fa0aba125c41d00b616841258668868f038c457432f978226a2190c17f0666199a188c2b304590406239848502010b2e2eb858d16690aae16e839e855311cc11dc133064107ee37f865883eb0c540f541cf8c42191a0e2c63b047618f20c8c337089d059e31d8639090a2afa097cc49066e121461f410d866e05fc18840f58b4e001c16540db855207ea06ac0db0d3d021e1708aa28087171c13b402d84ae1854163402989860d0a00ac015010e00a40168043039a0a5c05880d501ea043406688af035103d60e684e3138a0b8c199819106522a1c06680e3062e2a1450c83b502cd03560e680b1052e138c17180c5154e290a062c1730189010e0e286a90e2a1b5c02181a5039d010e0e287f101a900b63558014805300540438043005a073414b8029151217045218aab138a05240bf8333034603340718a850b421074125866900b60c4c50c4029805a07340a886ab138a052400b8339150a1074171802901ea290c18b8c3f14320334094867100b503d630982e3083a0a5c4268849063e2b1c36686d10da61afc374872901ea27ac2ab8b270a661aec2de84650b3e167429182d7055204ba07ac2e3158e1b44374869714ee1b3c06380f5074d06c62cf83f481eb02bc0c3811913a100a61718339052e212c427832f0c8e2a1c36f86d10da61ba433787290d2e29dc0458a43187e113c10880cd04f6166c134836701ea2df42dd80291729022e17186df0d9e031c11081b10d9a1b1c2728173063e17e4610873b0616022c17e41c5834a2712016c1a50d56271200aca69008607d453684950d861c543398423005a021c00a8149034a07340e28a2b02fe0ccc18b81a30002033402d41c594d21254361870904c60f1c21184db02e615bc0e285ff063a298431580e30b360d1a11cc337065107d65348043092a1b0c38586e7018e136c016808703ea005c0d28a61039a0ed42688001062e22dc51541f5805a29a40fa835a8117186c055808b024f30ac22c8126805b29a45358043092a0f0c36140038d9a1b4435f86e90b8a0b6c16b8bbf0402000c154851d005900fe0b782e1028213dc192803e81330aac0944087869a026411c891505c61aa4043871506e223d211cc34d06d2026418a82e10762092411c87150dae0e5a1d8ca43158e1b3c063826d074d0da61a68099065e010c48a836905ea05040d383b115120c9c18b84c30e5628621d8c337035a2454425884f076229dc03dc43702fe199c04f8475090601ec0a743b185da14843a086d702520e9e18c8a1886d30d34021891505da266404c8613148605040ed402d8ba600b4397434d92060264534804304921c2c063834d06b70c54515434d84da0e9a0f0c4c10ccd064636f8bfd069902660c8891707961aac46d89151332) (ReplayFast.packedGroup 6 0x6d456e81ff03b207cc2a580550046072c10982a10359008e00787cb009627b200ec319003a003c0a8802d0d521c341a9831d034e003c0a882ed02821c5c00a80950b8e1aa43868647004618dc239848503c21f4a011c00f02a212fc26780230ccd00b6007803f028205440168a490ff61ffc4d38ad706720054019864701ae010c0188667147e11d424286370c7612fc2cd83df07820dac51a4043801e2b5c00a84c102da133c07d86370232111a014c14105da00a2019c00f15ae0054272849d05da171c2ea85db098e086c08580f50e7215dc14280c70442186425b85f1031a18f4050850b044a0b0a016c00f02a20ef2011c00f05da11d409d83770a61007618c86410456003c24e82ed028200b43548aa9012a00cc384870d0e2a046408d811f17d61afc37485c50dae06d413881ff0a960154189832f100e20144018349050a080c4ef81cb042607640ee82d9054a07943a686bd0c96197c00e8699113e070c06c80bb169614840118b5e805b003c1898a49159a292a00ec6a90e16031c26d800f01da015c0b8818c801f00b43f8802d0d521c245f58bc1008601dc01686a90e2a1b5c007801d132d010e0218089005a1254354870d0dd201f417881cb042a152c56e4089805a1aa43848beb178201dc01684db001e1c444c4407d801e06a203bc315005a14f4171807703d6010c007808900fa0c4c178802d0d521c5436b870d0dd212541a485ef0a96024c146809910fa0404160821481331aa438686e90e16088406385350fa206ba049c0390fa2266a03ec137020206a203bc2e30086003c03b8313005a1aa438686e90e1608840638495064e01f44e789a10a6a1f444e084e71391022e2e385cf13aa0052044c313067600b4354807f8e2a1b5c2ba407d898e0c9c2e389cf13aa1f444e440778d7200b201bc0f5050100b6355802d001e00dc56c89a6806f003c01b8315139500de3b9802d8d5600b403e800f0086273443d82e317fe2714247803705e20a7c18a89a7063e01dc1478319133901de5c88b8b0682073c31a86d1171a2e3c37485ab0bdd00de0078991008600b45ff89c5091e117a016c6ab00fa003c02189cd10f6272c27282e3006e0a1403b89a702e60c7c14a899105e21a7436686cf0d8e031c110802c80ef0b8c0f5848500ee0a544c84037801e0b8c4e5807d10f627340218037134e0c7c22b8341138a1b3c250813704422c8c2e38537041a26fa01bc00f05c6272c272804303d6121401b899100ef0204080870100ed00de00789cb001e0b8c3e1804306921b3c36886e90fa2196c4e289bb006e26fc15d8313133901de08c89c501fe01da03ec44d001f003c1b1800f00860694171832700fa01fc1a38343048a1b3425b84a904c60e944ff88b880fb0694171807d00ff0c9c2cb8245113a1fe43fe85f3028a29245ff8a4280fb0d1c1718313142a0d94448400f80fa072403e80430112003c0d2807f17fe073426f848f02920b8c18a889d063e090c1b486cf0da2221c06386e90d2e22c438d89d080ff069400b88b9000e0ce40a488c105c6026444e81810c22022c1278887050e0d9c1a488b30da2041437487d10399003e021807d0112005c0038339001e2ffc00a848f09be024c06282f105c601fa06fc59b01d501fe14680af06921b3c36886d3018e1ba433782af030e1fec08c807f0d2e28d2062c28d015e0b8c0628173063e0cfa062c45f13b9024e18a800f8456003c18d808b802e001c0a481810c2207ac154824e801f08ac171831b002e001c19c81a50456052427d817f030218440f581bd049e11e432382a301ae09d40ea83510562003a044c089062d01fe0a4814b17c2015403f809301dd022617180890a72137c18a8a4b02e60c7c0d5408985c60a34057885d10b6052454684e5018a0d2452586cf0da205fc199818105761ba409281a080fb010c045807d034a1aa438686e909b6125417187f10bde152c51d88890e221a5c4408a93113101f606f83150c220d1c00381a50d521c343748495029207ac23981810626093c01c823b00fa199417582e70cb61f44044888d06da073206fc315034a038406f83131129038618987e481bf1aa438686e901be0c4c01c85ed1439037e1a38007030222bc07080cd0d521c5433984a101be2f0c45a408b8086096c16f8043002e001c19c81a50116224444e88b901320c644604099863e0b8c22b81cd158e04dc25084e50eee052436686cf0d8e0574110830b057e0a942e380890e9a275429b84c11166068c0d080cd06da04c4458408b8086022c0a48a1305c60c6404c408b8116284a0afc18911d5022e0218339002e069436786d1018e088437481f505c6022c178831f0c8e2e72045c08b091e05d418f830c811705cc4fe804301162a1c4f6815f150107d636886e30dd2052451f8a4905c61f44521813703ea277438089d100aa28d424c841706fa17ac1cd85c706ae23aa0fac6d30cde1b4437486cf018e0a4c32d8a350b4628e40fa889313f90dc62e382ca85bf010c12d8a4b05be0c5e0d288c285bf288418c8ac70da21ba41718a8d06e2022a12dc1a505be284c0d2825b05bf0c4c448425b8da619bc36886e9115e03341a380070292060412d83130c22093c1718bc302661a5c5078a09020a274450c82df0fa200e212dc6d30cde1b4437488af019a0d1c0038a2110b6)) (q (ReplayFast.packedGroup 6 0x248c33c80288057002400c85490053000c49689450626032200cc1a7005213640048001062600644d18c150bf201b402181c8803300a45ac870d0dd21c2c063870917d6069c24a84d9003200240008313056e252c0b7818b1796046418e802b0be211dc0808b2706b900ae0048001062600a40d382b7129605bc5ac870b018e13640c5811903921c642e3802d094214dc2c08a2680530064072800900020c4c4d98a2d12c602fc2fc84e502a2043c62f832b0b9e1a441af80c70d92088405c873b18420c2c30d80a90056049a00cc00900020c4c00c8b590e122fac01880291346225c4a5814302de1cfc0cb8195019a0c740c385a70c8e22fa014cb590e160884063870917d6136415f8c5f124a01b4014873a80630024000801916b21c342e2870b018e1c245f584d9062600c447789a3112e252c61781ff02de1d2a018cb590e1a17143858221018e17e406280cf056e249443b88d90e7627bc01482c5023500660048001062626cc5168963115205bc00c810f18be171c2e7869114d2031c09b84a113fa14dc52d4019801200044b18313145a241455a801914d100260ad809f006200240d280b300e1027e0d680310006002404f80c1002e21cc4bc828d08360b8c5958ab68183027c00480310167000c2a4892e813f002401880718006260202bc2ed06921b442e286cd0d8e000c18f80e906620d540ff82fb004a14745644031801208ac18d8057006206941bc4031847222ac0d6896514de02bc066817f09b600c404b814b013e279a02bc00914de259426d822b063626d402b807111561aa438580c70e4e04640f581010e22279a038c96514de05bc11b4057817e26d2004c07102b600241158b590e2a1b5c06081a5063608e402b80b3012f05fc0188007012d02ce171830306920a1c433405782b60304115831b034a08e40388b590e1a1ba424a800910da02cc4ae87a30c2205fc19b81bd0302025c0cf8937020a015c17340c180e2056c004822b063606a40f58b590e2a1b5c07c8685018204dc08082e306920a1c2a4891e81f32d6438686e9092a03e409b8101026103e65ac870d0dd212544b08057128e0b9c08c8101126d01c60ad8009045603e40d2831b12c621c40c082e306061b3c36886e70dd21f444bd817f0c221ec40a48031049e25dc082807112e103e60ad800912c624b41718325098a050c1a184ab096e12e436789710442031430c837112f502ce5ac870b0dce13642c380b3084a09e40e4409f88360a2204bc61102fe0cdc0de8149030207ac154819e80db171c1658096806b139400180b70b0e066c35086890d1a12cc375875307ae01a41ab85c70b9e23ac534400984560c6c0ad8647001206940a48c49025e064413a847304d209ec07c82b1056a0acc0b58035046608b414581e70279002603684950c8e056c115831b09ca000c0bd8335000e00243dc89af0b06035c20c84ff0e161b9c11081d500d226b40f08096801308ac18d81eb08e606a4036849502b6139400185e50e16031c11082bb0e4e046408086b109ca000c2c1871100d2171c29b800880db000c4d9816f0352160c001822b0636056c40f881b0c8e07ac0bd821108e61214531806d14b602dc20786a680db000c40f881b0302027c03681e114d2123c2e782cf0556071a0f0c1370355056e11583bd06350066001890509ca22a40ad801903b7296c1628a52831f13940c740ef893e07ba035c0ef1251013638882010a4207fc081801b0a9a009402681fb00d5075605b840f076a058a0e6c583039327845ac41b5893e09fa0d5c4e706dd063e1db870b018e08841d541898672169c07188be830f317c514417b866a2cc20bacc4d046105661ac812102b207c20b8c37d029f13d40a18be918bd052e4bc800314c905164da8003125d038600180e08277166c1e041358bfe0bf207ec0af01f904c65938936825326c4001892a824b225c001886a823f21dc0018864823726ac001892680a31d74394805082170cb447740ff831e100207dc28f118903b619280ec81df0b1449340ed8b060a3c39582d3095611fa028c5a1083a0142075c41d132503864b685971299033e00a8960818b137432b403f891e00fa05dc0bb0f5d030e17489048177000c40d409989820dd2049ca41135d02260a781a280fb0ba4484407780ee0c7c193895880ef252c196896680af173c4b0404b841a189c1824043935a16044da403f8be6030a016ca2b0b9e28ba014c00310ee02c44d640238496298a00ec16f019e016c334866b071a031c25385e2801f094400a4003801e05440d3802900061aa438a86d70e1a1714011801d001e0bb43f88aa91672046400a825102522c644f840038052008c309800f05da05040168ad3063e000c563402d801e050400e849d05da27d414786f9066204640908555002a094451a40298046007418d4023862a003c0a88321090a04ec23a82ed03d6008c35487150dae04a400e800f05da1c5c00a80390d521c34007826b0fa6139c09a88b48047003c0a88321090a07ac23a82f5004600a400782ed064e2a34094800f15ae005436786d105761f4c2738a82804700740078039159a288200ec01d0fe200b40114033829a05ec333402380460072016c613003a003c24e82ed02822b4c0ed4023801e1274176815102822b1c18f86cd0da21afc37485c505b6) (q (ReplayFast.packedGroup 6 0xc7c05e8ac510ea06944694009804e00240038029092a17cc26c802b062600da015c9a30412252a014c967146200bc4db8495062624240b785e5000200a4385858314be088403485cf0116139c0d7402785ea001c004826110c60adc4db40098066009c00384d9007a17cc01b8007004e00cc01e85f3062623bc4a58009034a225a004c4950056171c004802c807b259c4848a31062600040c781a5115900de0e680008067009c003849709b200bc01983130002160c4378a98806717cc26c894b02720ba40678743039228942c082c5144d00be0a88967146201f449982490626033c3a1870b0002295c15d82c514bd009e01380070e06259c484849501a2297c0d28173092a17e4015867704fa139c0454027800e009c26c802f05ca10bc1ce89e8805f125c2d6802f0e1a0cb43748b2713d1009e24b8027095a16b2013c02702a206b2013c2f5000e18fc06c831b053e03940f181cb05d200cc01b8391010a2d8c5bb8b2d0092009c61a81c2806f17e426c834f039100ce24b8033005f16b414c802f12cd00ce196874314ad00c62d3838e805f05cc2fc80610e1100ae26c81c08053160c05b84230d4d0096214841911fa1a3c4804019835e05cc12640138612040a004c137094223ac29b8357008a289a003c00700320024008c07114dd00260038019028a152424a80070032002401c8145062625942c48a2e800f001c00180111302002400380030022004c00fc94506262552009c0070006004419c8009128a004c0d28871002e25dc18f82e30d3a115c36786d112f608843718137003e24e459d896b0b4608344b8401f82a2078c0e582f116f22d94017812b180a070a009c003119e0bb424e831f0d3a1b3436886bf0dd217146138add03fe07640f9854b00aa24e414d81b28023001c0018009002200e418989570006004c00b81a5029621cc20d8073156d004e24a800311a20bb418f814104e6021c08683430d9a1b4435f86e90b8a0b5c56e81ff0b7e0a9c28e802505dd0046003849500062d64384870d0e2a057437486d70022004c014801f0bd2254a014c339034a001c001800906520c4c04b8869067a15d200fc017067206940018951024a04dc2508149092a000c26382e30b8e0d244ea8537052613044a7893503460ed44e880cd117a2532008cb590e2a1b5c003800300120044014800716b21c5436b80110e1a171437487090d7e000c189801f0e8a231a014c3791275007e003849500060c4c46382e104022efc187814103fe0d242a58055004a080c14289350396084c0ec82d903ca045401e401396b21c5436b8011958e001e0038a6f001200041898a2d12c6004453485cf04ca001c0088a69001200044b1848f062628b40b98a6f0b9e071c08e812300520694454801714c6139440c881d031a028c24785cf088613c42fc86570f7e1d243a8874f0de2114c28f80db003d00460038a6f00520694454801714c605240048001062628b42fc896302e613940088a5b13fa02c4344823d0dd6171c0af4011826e128427385a30a6e117452985c7057a0d5c24c841706fa18640b5875100aa1b941cd40078012000418984ef092a001c4b28a2f09b605cc0088149002e06940a588ab083613fc384870b0e1a031c37486e3031606344fe811914ba004c535802b0292259426d849505ce279c4e8816514a900ae4b2811d0886172c2e889650156028c0ae81731042209400f84b3077e0e0c0d8401f8d8e1b2c1dd834d0d5a087c17f82fd05aa075c23540138942139c2d1853708ba295415e835706fa2652008c00900020c4c0038a2f12ca05cc48382e90282004c00880ce80271acc183824c8023001c483814105d22594411882704920254312870d0b8e0464374802b0a422952003c013002e001c19c81a50292136424a800900020c4c2d687090e161c340ae86e70dea08843748011024a28a400f8a2b005a101432b8069023212cc17385e713b227442d581ed1449007e3f4894b003e176c32380d6803f04dc25088eb0a6e0d5c45d8a26802312542d6870b04421b9c384815d0d8e0ce400981a5002e052426c8009000217e415f86570392171c2e485cd0aee00c43d0896110da1e744af84a1026e2754475841b0a6e12fc260835712ba11dc0d185270afe0f24066801f012202b405283f700220e0c1c2817917b100c626c8221057e171c2fc80c7067206940a4817318421cec13e811901421284475822f04ee11dc0d1801f002300440db81bb04ad007e13480f08023005c0038149067207dc08b81a103a20dcc12b82250021004e004800109b2125419c85ad035a1c24385870d01b20a7436380c704421ba42e281b9006217e415f86570392171c06785770012000414e833901b206e401980130f4623240818119005614844ad40138bf20a740dc817318421cec08c80a103ee14fc01b8257058e088c16e82f30bde152c009805500de07fc3c240138026007a01bc1b903a6091c01b401f8396084c12b81dd04de088c180801e8027004c0e8804704ae0b1c1b9822505e614640ef821280630c4c47787eb177e040c2e3802d023200ac2908a24805300240008313145a258c0b98019120a207c40d82c914d200a42e381ad01b206fc08c802b14a60ce4323818902ce04ec531402b836a191c10b4029878a2c8a00cc02b0032000c00489210626) (ReplayFast.packedGroup 6 0x122c004886d085e13fc38686e30dd21c24221879f0f46006c00b833912be1c4449b803712b610fc10586fb006600bc1668b67056a2e6201bc14913a204b4099819f00e900d60a48473090208ec0cf8053122500be245844304160b4437d401b800a001c0128bff12c21354245801a804b06b4004c005000e00245ff896109aa122c18a894b0a021c245f58015034a002200dc31512961a8c4b3401598be2492004c0070012257446484d7092e0014003842309fe1c342e286e90e161b9c3848319000216143ce8141020607fc2908bbf040204644ad854d0aa209444b084510b9606741e74009800e002400388c9002a001400388c901ca0c544a5879d0f420c6400084ef12c2110c26a8bbb0e121c2c38686e90b8a006c5df837b0b96174406a804d12be00662be859d0c020eec10c8568802b0b14133895a800f001c26d80050632000418a80150032268c092816f04a900660038005002a0c6400086130ada047c00c852f13f100660028015000e047c18c8001008200ba00ac00709b6001418c8001062a00544d1816f00320e8c5134019800e001418a89a302de136c277801917fe28ac221848b17761c2438580c7031a02840128a310e22050c54b89d917da1bdc5148081053e03341be8113086e2892012c005062a001c4d1801917fe15745154015800a0c64000800702e600645ff8025006a14bc00a4035935a04a421187e0804b001400c8bff078e06bc5dd870917d6317c0128019000e00d454b89ae806b001c00287b909d60c5427c8605159e05cc26d8bff078e06bc5dd870b018e062c08c818d01421c34371871113160bc4040829f070200cc08d84a3086e27441d48113028e01e2019c419091615541be8032804b001400c8bff078e06bc5dd870904c62fac003831518be0092019c39908a20592012c4db136e17fc2338c430c562a6c0494019834e001e002800717fe0c5400c8a2b0916052426d83190002069409280af085e0a4408384ff0d4a05b425b8709019a098c0d1831d0c5a0ce45184019803205cc003800517fe136c18c800104fa122c5dd870b0e1a031c37182af04da06340c5876b0eda228c0508119004a1814107800509d605240e78017114a1064388888313a2228454f83e6804b122c35188ac80330694003400f88e609da003c005062a001c47782490e1a1ba42908a250b8a001459c801509d2127c3e94007835a05cc00384db000a0c64000802504921c2c063826d031a062c00c80a1000e092408c8033000a13a4007870c8067001427485d90a6211d42398251089213ec18c8001062a295c4048a4d0c0a0ce417b81ab038a199c0e7809b01ea026429f81110621009606c817309b624243028339092a1aa4384870b0e1a1c3c0ae80c70dd21b8c394826d031a23fc05084eb152e0094480803311fa15541be839906ae0fb42cd855902ce13340e783ea8067036421b8b270696237a007c5c50dc6054c0b04007800a0c5400388ef04921c342e28033001e2892019c005062a001c3d588ee801f001418a88ef02062ce40074007800a0c6400080070eaa00be2b68860800f136c00384930d45001e0b984db000a0c64000800704921c243858263018e09b40c580190232176427482510a622934238822901aa293a003c4db000e119a007c119001d00ae221812103e21bdc1c981568053156c1364011891a0042013c7b10006207a011c445064626ca008c143088613cc011875a801302fc492400785ea0c8c0854005800a00440038005001229c40018982803f0a44032842d01f900260048005004e00a4015801f005e258c14785c2805f00a4001816f00f61d240d48263188200d4625859b14b600b606e8a628057001400483ff0051009e0028009004e00a400f85a5119e04fc0768962805326cc001892c804f00140048027005205dc467896301fe0a5c0258ab312ee21c454d8970805324b4013c00313661c1c48240238286110c0bb848d06fa11ac1ec869307e2039a004c009000a00a400f822b063622bc1a381a5019a008c0018871004e25da014c009000a0bd418d81a50052000c39888708053258c45482f914b600a42a585570aaa27945498a52805313942f9803f14d2139c162808b04ba294a011c963004622a200fc01f000600041898a2c804f01446254009800a00244b18acd119d00260028003001228b4189800100f61d44376874904c6000c2f98c031886310418e8a630b360c84071865509060ca42048433080e296c1d980b702c500260028003120a04e4534849d0be6030c19681fd0506076a002c0070012009c00280090faa0512002c00700120014013ca7300062612002c0050052002424a80270006255c45781a5068e0334439814b140e03ac3844027945e259418988af034a0d1c01c80cd1156092c0a54005805200240138003104e208c5178907062605fc1908333049211d4241814d0e1a1ba42e285210402025459c810303fe29542a585c714d6046402a80ef000a14c41d7819f011212f4084822717b900a60048b3f0052259424a81f90ebe0f340d28a0710e500a60048b3f004f259413588d0801300241b080090006001c01389590626252414785830c8613641718839154e0b3c4b6887512fe0b144b9850f186204445cb4027800e002401384d90ce9009e0138003009e24c2013c00309b2)))) (q (q (ReplayFast.packedGroup 5 0x31c162826d14b50026002800f000e000c4d98315145a0c640008009002700a452d4009800e0014001890514a6126c00789b3027e002418a8a2d0c260f1c275801511522a5c531837d082a0cac62f86930dd21b8c2e286490aaa030c0f481030732094c16b400f801200140038003120a0c5451683190002064c007801314b6138c05b826d0b0a1a2433786af0dd60084454821d08f5004e0038003000a241418a8a2d02e60b1430f8a68801f001c001800500120ce43028905062a28b40b98a530026155452d84eb002a22a454b80d914c613c41be8141004a29a42ec83c10a420f6c2cd8739094a18f42ac80c7001d002600280070006241418a8a2d0632000453885ff0012296c13686830d122fac131866f0d5e1bac20089b30026294c01088a901b211bc33040218b0a02dc2718291084e1344079809d04820f4c1da83b90092034c02e80630a5a00840654013800a0c640018001062a001c516826d0d121bac2c280b709c624140b98159084229a41e985d906ae08fc08c8012804b126c5fd86830d0e1714102802a8013000c002800714e2241418a8a2d02e600241628a6917f608d434189b3003f098c389822914c5002600180070012294a00dc59b005900560018005000e294c24d8315145a0c6400080af0522019400f89fb09be03dc0c18a690cda04642ec86e308c60d5c3a34009800e0014001890509360c545168a710bfe0cb40618282800f00140048bff000e000c18c8315002a24ec4a9828f00fe2eea00ac00500122ffc00a8039000e1ad400380030daa0f345dd815512d212541d04015800a001c0018319062a01dc00a8ad900650056002800917fe001c00183450daa0f345dd803d12fd00260038003000a0c6418a8009000a001c01c8025017e1b541e68bbb005e000c18c8155002a00ec00d828f092e10c404340158daa0f340aa8007000600540358423156d00ee5dd8007000600143098495156e1dd42048419095612a455e80571195009601c8007000a0c640124039863e001a017c0070006001418c8315005e0026463893b092e0a3c176800906921d0c36a894d079a0b14361894e805f001c0028319007200bc01d832304bd00f6003832302d100ee5dd80070006001418a88d312fe125c0aa86c305da038416288b4805f00bc00d846d006500e6384871504c61b5c01781f90067000c1478948805f000c1a2834906460bb44694025868a0d0c170801b800603ea00ac0030d9a1b545f583cd177624ac18288cc8013000c463895305da00ea003c005000e00945ff896109aa122c004886d062a252c21784ff0e122fac00a8005000e00945ff896109aa) (q (ReplayFast.packedGroup 4 0x2c5ff8a6909be0c545168319000202ec0138a53001e296c00688a9052227ec15780fd0d061a1c344806717d60574371866f0e52279402d80cd18be26cc00b833914c62f1401a80df0389003e05b826d0b0a05d2006c007000a000c004800b034a26cc5298bff14d2123c2218315145a2a5c0b88a6280170014003800300122ffc53484df08860c5451681730632000453884f30bfe002c52d80b704da1614341868906b61b2c33786eb0e52298c1d9823114a6128c1c5825911520a44213809d00b60f4c02a80cd06ae0eb4203854b0b6d002e0038005000629c40048bff14d2137c18a8a2d06320004005800d11520abc3418beb02ba003c4d98023030a06643628a62801f001418c80030002001c0048bff14d2137c18a8a2d055e007c341400d8012002c0038005062a000c5168a710bfe069433d89b314c61684103400b878e001c0028315000628b453885ff09e600245ff8a6909be110c0b983190002206440e8a53001622a414889fb055e03f4341868900be016436382630d9619bc02d808f0bfe0cb417d81350c620a9c10c85a10019002e0018005000e294c18a8a2d14e217fc0048bff14d2137c00589b30046081c008801a80170694004c0070006241400789b30012001418a8007000628b418c80010656317c005869114d2) (ReplayFast.packedGroup 3 0x17044c14003855a24b2000c0050006001c0048bff14d2137c18a8a2d06320004005800f11520abc344866f0dd6003452d842709a2016c1d983b5019a00c4531400d800a0c640018001000e00245ff8a6909be0c54516800f11520abc34386e9001a002c24780bb004e05f4531841d003a26cc19c8037164e2792007c009000a001c18a8003145a0c6400081a51366004c00380050006002400681a51366020c2518bff14d2002c24784df08860c5451681730632000440c881d086e2a5c5318c5f029e1a441bd83850706031c37a83a9031a062c1ab80b5014e047422986530ba2172c00c86fc801b001c00180050012))) (q (ReplayFast.packedGroup 2 0x1c18a800112aa258c00181a5001702344964003800a001c000896306322514147831512aa233c0018001000a001c467800912c60c644a2828f062a255419c849d05da0c7c1b4824312721b34368829f0d7e1ba45c58c270a4209c415c81d912d6152c49e4009800a001c000896306322514147831512aa) (q (ReplayFast.packedGroup 1 0x2c0008005000e00345ff897b0012123c0018871062a25544b180bb004e005c19c8977083a0c7c1b482e312720bc401b843f173500360d68003800a) (ReplayFast.packedGroup 0 0x5000e0c54000895512c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20504 : (runProg 6 (evenMask 217) (s20504,get4 s20504 0) p20504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h78 h80 h87 h90 h91 h94 h96 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s20504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1007,(R Z5467 u96 96),Z1007,Z1007⟩,Z2044,(R u45 Z3125 45)⟩,⟨⟨Z184,Z4788,Z184,Z184⟩,⟨(R u87 Z1198 87),(R Z5830 u112 112),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u107 Z2238 107),Z3437⟩,⟨⟨(R u80 Z387 80),(R Z5014 u96 96),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u94 Z1493 94),Z6540,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R (R Z2458 u16 16) u64 64),Z3733⟩,⟨⟨(R u109 Z663 109),(R (R Z5185 u78 78) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1793 43),Z7573,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u56 Z2748 56),Z4064⟩⟩,⟨⟨⟨Z35,(R Z4581 u96 96),Z35,Z35⟩,⟨(R Z1068 u23 23),(R Z5502 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u56 Z2061 56),(R u94 Z3199 94)⟩,⟨⟨Z247,(R Z4859 u96 96),Z247,Z247⟩,⟨Z1239,Z6008,Z1239,Z1239⟩,(R u107 Z2272 107),Z3495⟩,⟨⟨Z472,(R Z5058 u78 78),Z472,Z472⟩,⟨Z1575,Z6742,Z1575,Z1575⟩,(R u49 Z2526 49),Z3774⟩,⟨⟨(R u80 Z753 80),Z5221,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1864,(R Z7762 u64 64),Z1864,Z1864⟩,(R u56 Z2795 56),(R (R Z4151 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u30 30),Z5737,(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R (R Z2101 u112 112) u120 120),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z289,(R Z4896 u112 112),Z289,Z289⟩,⟨(R u94 (R u90 Z1350 90) 94),Z6116,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u109 Z2317 109),Z3574⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5094 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6880 u64 64),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2576 49),Z3864⟩,⟨⟨Z896,Z5291,Z896,Z896⟩,(R u109 Z1924 109),(R Z2916 u59 59),Z4232⟩⟩,⟨⟨⟨Z156,(R Z4741 u96 96),Z156,Z156⟩,⟨(R u87 Z1180 87),(R Z5768 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2205,Z3372⟩,⟨⟨(R u87 Z343 87),(R Z4947 u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1419 27),Z6352,(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u45 Z2337 45),Z3649⟩,⟨⟨(R u80 Z596 80),(R (R Z5151 u78 78) u96 96),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1755,Z7113,Z1755,Z1755⟩,(R (R Z2676 u120 120) u124 124),Z3930⟩,⟨⟨(R Z986 u91 91),(R Z5374 u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,Z1989,(R u107 Z3042 107),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4554 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1022,(R Z5476 u112 112),Z1022,Z1022⟩,Z2049,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z195 1),Z4802,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,(R Z5856 u112 112),Z1213,Z1213⟩,Z2242,Z3455⟩,⟨⟨(R u80 Z394 80),(R Z5020 u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u94 Z1499 94),Z6616,(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u49 Z2491 49),Z3758⟩,⟨⟨(R Z693 u16 16),Z5197,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1807,Z7638,Z1807,Z1807⟩,Z2759,Z4092⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4588 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R Z5710 u96 96),Z1093,Z1093⟩,(R u56 Z2066 56),Z3211⟩,⟨⟨Z256,(R (R Z4863 u96 96) u112 112),Z256,Z256⟩,⟨(R u27 Z1267 27),Z6044,(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u45 Z2300 45),Z3517⟩,⟨⟨(R Z484 u26 26),(R Z5065 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1582,Z6812,Z1582,Z1582⟩,(R u49 Z2530 49),Z3829⟩,⟨⟨(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),Z5267,(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112)⟩,⟨Z1885,(R Z7836 u64 64),Z1885,Z1885⟩,(R Z2834 u120 120),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4673 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1130 94),(R Z5745 u112 112),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u109 (R u107 Z2129 107) 109),Z3317⟩,⟨⟨(R Z298 u78 78),(R (R Z4911 u78 78) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1361 27),Z6152,(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u109 Z2322 109),Z3591⟩,⟨⟨(R u107 Z545 107),(R Z5101 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6942,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2605 113),Z3873⟩,⟨⟨(R Z908 u26 26),Z5302,(R Z908 u26 26),(R Z908 u26 26)⟩,Z1953,(R u60 Z2947 60),Z4284⟩⟩,⟨⟨⟨Z162,(R Z4753 u78 78),Z162,Z162⟩,⟨(R u87 Z1184 87),(R (R Z5774 u96 96) u112 112),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u43 Z2223 43),Z3392⟩,⟨⟨Z356,(R Z4961 u112 112),Z356,Z356⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6400 u64 64),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,(R u109 Z2361 109),Z3672⟩,⟨⟨(R u80 Z610 80),(R Z5159 u78 78),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1770,(R Z7282 u64 64),Z1770,Z1770⟩,Z2705,Z3992⟩,⟨⟨Z992,(R Z5381 u96 96),Z992,Z992⟩,Z1993,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z4514 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4565 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,Z5486,Z1037,Z1037⟩,Z2053,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z221 65),(R Z4808 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1217 56),Z5960,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u43 Z2246 43),Z3462⟩,⟨⟨(R u80 Z399 80),Z5034,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1518,Z6648,Z1518,Z1518⟩,(R u113 Z2509 113),Z3762⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5203 u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1837,(R Z7651 u64 64),Z1837,Z1837⟩,(R Z2782 u120 120),Z4116⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4604 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,(R Z5716 u96 96),Z1099,Z1099⟩,Z2076,(R Z3237 u59 59)⟩,⟨⟨Z262,(R Z4871 u112 112),Z262,Z262⟩,⟨(R u94 (R u90 Z1334 90) 94),Z6070,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u45 Z2307 45),Z3545⟩,⟨⟨(R u90 Z495 90),(R Z5072 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u27 Z1591 27),Z6842,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2550 113),Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5271 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,(R Z7852 u64 64),Z1889,Z1889⟩,(R u56 Z2853 56),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1138 94),(R Z5755 u96 96),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2175,Z3324⟩,⟨⟨Z315,(R Z4919 u78 78),Z315,Z315⟩,⟨(R u27 Z1366 27),(R Z6232 u64 64),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u109 Z2328 109),Z3616⟩,⟨⟨Z565,(R Z5141 u78 78),Z565,Z565⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6967,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u60 (R u56 Z2639 56) 60),Z3878⟩,⟨⟨(R u90 Z926 90),Z5316,(R u90 Z926 90),(R u90 Z926 90)⟩,Z1965,(R u60 Z2960 60),(R Z4329 u96 96)⟩⟩,⟨⟨⟨Z175,(R (R Z4763 u78 78) u112 112),Z175,Z175⟩,⟨(R u87 Z1188 87),(R (R Z5782 u96 96) u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2228 107),Z3397⟩,⟨⟨(R Z375 u16 16),Z5003,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1453 90),(R Z6448 u64 64),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3680⟩,⟨⟨(R u45 Z627 45),(R (R Z5167 u78 78) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1775,Z7419,Z1775,Z1775⟩,(R u113 Z2719 113),Z4020⟩,⟨⟨Z996,Z5455,Z996,Z996⟩,Z2012,Z3105,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4569 u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R Z5494 u112 112),Z1051,Z1051⟩,(R u56 Z2057 56),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1222 u23 23),Z5984,(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u60 (R u43 Z2250 43) 60),Z3488⟩,⟨⟨Z459,Z5046,Z459,Z459⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z6697 u64 64),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,(R u113 Z2521 113),Z3767⟩,⟨⟨(R Z748 u16 16),(R Z5212 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1858,Z7706,Z1858,Z1858⟩,(R Z2786 u120 120),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4626,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R Z5727 u112 112),Z1107,Z1107⟩,(R (R Z2096 u112 112) u120 120),Z3261⟩,⟨⟨Z270,(R Z4884 u112 112),Z270,Z270⟩,⟨(R u94 (R u90 Z1344 90) 94),Z6092,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u45 Z2312 45),Z3557⟩,⟨⟨(R u90 Z505 90),(R (R Z5083 u78 78) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1618 87),Z6870,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2555 113),Z3859⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5279,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z1899 45),(R (R u56 Z2864 56) u64 64),(R Z4214 u96 96)⟩⟩,⟨⟨⟨Z148,(R Z4704 u112 112),Z148,Z148⟩,⟨(R u87 Z1175 87),(R Z5762 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2201,Z3351⟩,⟨⟨(R u87 Z334 87),(R Z4927 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u27 Z1384 27) u59 59),Z6312,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,(R u45 Z2332 45),Z3620⟩,⟨⟨(R Z588 u16 16),(R Z5147 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1742,Z7016,Z1742,Z1742⟩,(R u60 Z2648 60),Z3882⟩,⟨⟨Z936,(R Z5363 u96 96),Z936,Z936⟩,Z1969,(R u90 Z2991 90),Z4340⟩⟩,⟨⟨⟨Z179,Z4778,Z179,Z179⟩,⟨(R u87 Z1192 87),(R Z5809 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2233 107),Z3417⟩,⟨⟨Z380,Z5010,Z380,Z380⟩,⟨Z1484,Z6484,Z1484,Z1484⟩,(R u109 (R u107 Z2420 107) 109),Z3713⟩,⟨⟨(R u45 Z637 45),(R Z5176 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1782,Z7445,Z1782,Z1782⟩,(R u56 Z2736 56),(R Z4032 u112 112)⟩,⟨⟨Z1002,Z5463,Z1002,Z1002⟩,Z2020,(R u45 Z3115 45),(R Z4533 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R (R Z5468 u96 96) u112 112),Z1008,Z1008⟩,Z2046,Z3127⟩,⟨⟨Z185,(R Z4789 u96 96),Z185,Z185⟩,⟨(R u87 Z1200 87),(R Z5831 u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u107 Z2239 107),Z3451⟩,⟨⟨(R u80 Z388 80),(R Z5015 u96 96),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u94 Z1494 94),Z6556,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨⟨(R u109 Z664 109),(R (R Z5186 u78 78) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1801 43),Z7574,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u56 Z2749 56),Z4080⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4582 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1071 87),Z5508,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u56 Z2063 56),(R u94 Z3202 94)⟩,⟨⟨Z249,(R Z4860 u96 96),Z249,Z249⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z6028 u64 64),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,(R u107 Z2277 107),Z3498⟩,⟨⟨Z477,(R Z5062 u78 78),Z477,Z477⟩,⟨Z1576,Z6758,Z1576,Z1576⟩,(R u49 Z2527 49),Z3803⟩,⟨⟨Z776,(R Z5258 u96 96),Z776,Z776⟩,⟨Z1875,Z7804,Z1875,Z1875⟩,(R u87 Z2828 87),(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4656 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1123 94),(R Z5738 u112 112),(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R u45 (R u43 Z2103 43) 45),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z294 u78 78),(R Z4897 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z6120,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5096 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6933,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2579 49),Z3866⟩,⟨⟨(R Z904 u26 26),Z5292,(R Z904 u26 26),(R Z904 u26 26)⟩,(R u109 Z1925 109),(R u113 Z2937 113),(R Z4234 u112 112)⟩⟩,⟨⟨⟨Z158,Z4745,Z158,Z158⟩,⟨(R u87 Z1181 87),(R (R Z5769 u96 96) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2206,Z3373⟩,⟨⟨(R u87 Z346 87),Z4955,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z6356,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,(R u45 Z2338 45),Z3654⟩,⟨⟨(R u80 Z597 80),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1756,(R Z7117 u64 64),Z1756,Z1756⟩,(R u49 Z2686 49),(R Z3934 u96 96)⟩,⟨⟨Z989,(R Z5376 u96 96),Z989,Z989⟩,Z1990,(R (R Z3047 u91 91) u124 124),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4556 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1025,Z5479,Z1025,Z1025⟩,Z2050,(R u109 Z3141 109)⟩,⟨⟨(R u1 Z200 1),(R Z4803 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1214 56),Z5862,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u43 Z2243 43),Z3456⟩,⟨⟨Z395,(R Z5024 u112 112),Z395,Z395⟩,⟨(R u94 Z1500 94),Z6620,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u49 Z2495 49),Z3759⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5198 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),Z7644,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2768,Z4096⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4592,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5711 u96 96),Z1095,Z1095⟩,Z2067,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z258,(R Z4866 u96 96),Z258,Z258⟩,⟨(R Z1279 u26 26),Z6052,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u45 Z2301 45),Z3519⟩,⟨⟨(R Z485 u26 26),(R Z5067 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u27 Z1584 27),Z6823,(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u49 Z2531 49),Z3830⟩,⟨⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R Z5268 u96 96),(R (R (R u80 Z828 80) u96 96) u112 112),(R (R (R u80 Z828 80) u96 96) u112 112)⟩,⟨Z1886,(R Z7839 u64 64),Z1886,Z1886⟩,(R u56 Z2841 56),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4674 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,(R Z5746 u112 112),Z1131,Z1131⟩,(R u109 (R u107 Z2139 107) 109),Z3318⟩,⟨⟨(R Z299 u78 78),(R Z4914 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u27 Z1362 27),Z6156,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2325 109),Z3613⟩,⟨⟨(R u107 Z547 107),(R (R Z5138 u78 78) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1678,(R Z6945 u64 64),Z1678,Z1678⟩,Z2628,Z3874⟩,⟨⟨(R u90 Z920 90),(R Z5305 u112 112),(R u90 Z920 90),(R u90 Z920 90)⟩,Z1959,(R u60 Z2949 60),(R Z4295 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4757 u78 78),Z164,Z164⟩,⟨(R u87 Z1185 87),(R Z5777 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R (R u43 Z2225 43) u59 59),Z3393⟩,⟨⟨Z359,Z4964,Z359,Z359⟩,⟨(R u60 Z1431 60),Z6404,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2363 109),Z3675⟩,⟨⟨Z615,(R (R Z5160 u78 78) u112 112),Z615,Z615⟩,⟨Z1771,(R Z7286 u64 64),Z1771,Z1771⟩,(R u113 Z2708 113),(R Z4010 u96 96)⟩,⟨⟨Z993,(R Z5403 u112 112),Z993,Z993⟩,Z1994,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4566 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z5487,Z1038,Z1038⟩,Z2054,Z3158⟩,⟨⟨(R u65 Z225 65),Z4811,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1218,Z5972,Z1218,Z1218⟩,(R u43 Z2247 43),Z3463⟩,⟨⟨Z402,Z5035,Z402,Z402⟩,⟨(R u94 (R u90 Z1550 90) 94),(R Z6669 u64 64),(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,(R u113 Z2513 113),Z3763⟩,⟨⟨Z724,Z5206,Z724,Z724⟩,⟨Z1841,(R Z7666 u64 64),Z1841,Z1841⟩,(R Z2783 u120 120),Z4120⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5719,Z1101,Z1101⟩,Z2079,Z3238⟩,⟨⟨Z263,(R Z4878 u112 112),Z263,Z263⟩,⟨(R u94 (R u90 Z1338 90) 94),Z6072,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u45 Z2309 45),Z3546⟩,⟨⟨(R u90 Z499 90),(R Z5073 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u87 Z1612 87),Z6857,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2551 113),Z3848⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5272 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1890,(R u56 Z2856 56),(R Z4184 u78 78)⟩⟩,⟨⟨⟨Z139,Z4689,Z139,Z139⟩,⟨(R u94 Z1139 94),(R (R Z5756 u96 96) u112 112),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2176,Z3325⟩,⟨⟨(R Z326 u23 23),(R Z4920 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u27 Z1371 27),Z6296,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2329,Z3617⟩,⟨⟨Z579,(R Z5142 u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6972,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u60 Z2642 60),Z3879⟩,⟨⟨(R u90 Z927 90),(R Z5317 u96 96),(R u90 Z927 90),(R u90 Z927 90)⟩,Z1966,(R Z2971 u26 26),(R Z4330 u96 96)⟩⟩,⟨⟨⟨Z176,(R Z4766 u78 78),Z176,Z176⟩,⟨(R u87 Z1189 87),(R Z5788 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2229 107),Z3399⟩,⟨⟨(R Z377 u16 16),Z5004,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),Z6456,(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,(R u45 (R u43 Z2394 43) 45),Z3684⟩,⟨⟨(R u45 Z628 45),(R Z5171 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1777,Z7424,Z1777,Z1777⟩,(R u113 Z2720 113),Z4026⟩,⟨⟨Z999,Z5458,Z999,Z999⟩,Z2015,(R u45 Z3108 45),Z4529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4570 u96 96) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),Z5497,(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2058,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z237 65),Z4853,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1228 87),Z5992,(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u43 Z2251 43),Z3489⟩,⟨⟨Z460,(R Z5049 u112 112),Z460,Z460⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z6700 u64 64),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,Z2522,Z3769⟩,⟨⟨(R Z749 u16 16),Z5216,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1859,Z7742,Z1859,Z1859⟩,Z2787,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4628,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5731,Z1108,Z1108⟩,(R Z2097 u112 112),Z3262⟩,⟨⟨Z276,(R Z4889 u112 112),Z276,Z276⟩,⟨(R u94 (R u90 Z1345 90) 94),Z6096,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u109 Z2313 109),Z3559⟩,⟨⟨Z512,(R Z5091 u78 78),Z512,Z512⟩,⟨(R (R Z1621 u91 91) u96 96),Z6871,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5280 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z1904 45),(R (R u56 Z2865 56) u64 64),(R Z4216 u96 96)⟩⟩,⟨⟨⟨Z150,(R Z4706 u112 112),Z150,Z150⟩,⟨(R u87 Z1176 87),(R (R Z5763 u96 96) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2202,Z3352⟩,⟨⟨Z335,Z4931,Z335,Z335⟩,⟨(R (R u27 Z1385 27) u59 59),Z6320,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,(R u45 Z2333 45),Z3633⟩,⟨⟨(R Z590 u16 16),(R (R Z5148 u78 78) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1745,Z7022,Z1745,Z1745⟩,Z2664,Z3883⟩,⟨⟨(R Z959 u23 23),Z5367,(R Z959 u23 23),(R Z959 u23 23)⟩,Z1972,(R u90 Z2992 90),Z4344⟩⟩,⟨⟨⟨Z180,(R Z4779 u112 112),Z180,Z180⟩,⟨(R u87 Z1193 87),(R Z5823 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2235 107),Z3418⟩,⟨⟨(R u80 Z381 80),Z5011,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1489 u30 30),(R Z6492 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3716⟩,⟨⟨(R u109 Z657 109),(R (R Z5178 u78 78) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,Z7449,Z1784,Z1784⟩,(R u56 Z2737 56),Z4044⟩,⟨⟨Z1003,(R Z5464 u96 96),Z1003,Z1003⟩,Z2021,(R u45 Z3117 45),(R Z4534 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4551,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1017,(R Z5471 u96 96),Z1017,Z1017⟩,Z2047,(R u109 Z3134 109)⟩,⟨⟨Z186,Z4793,Z186,Z186⟩,⟨Z1201,(R Z5838 u112 112),Z1201,Z1201⟩,(R u107 Z2240 107),Z3452⟩,⟨⟨(R u80 Z390 80),(R (R Z5016 u96 96) u112 112),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u94 Z1497 94),(R Z6568 u64 64),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R (R Z2460 u16 16) u64 64),Z3737⟩,⟨⟨(R Z665 u78 78),(R Z5192 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1802 43),(R Z7577 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u56 Z2750 56),(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4583 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1072 87),(R Z5708 u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2064,(R u94 Z3204 94)⟩,⟨⟨Z251,(R Z4861 u96 96),Z251,Z251⟩,⟨Z1254,Z6032,Z1254,Z1254⟩,(R u45 Z2298 45),Z3500⟩,⟨⟨(R Z480 u26 26),(R (R Z5063 u78 78) u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u27 Z1578 27),Z6787,(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u49 Z2528 49),Z3810⟩,⟨⟨(R u80 Z808 80),Z5262,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1879,Z7818,Z1879,Z1879⟩,(R u87 Z2831 87),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z5741,Z1125,Z1125⟩,(R u45 (R u43 Z2114 43) 45),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z295 u78 78),(R Z4906 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z6124,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u109 Z2320 109),Z3578⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z5097 u78 78) u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6934,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2588 49),Z3868⟩,⟨⟨(R Z905 u26 26),(R Z5298 u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1939,Z2942,(R Z4236 u112 112)⟩⟩,⟨⟨⟨Z159,(R Z4751 u78 78),Z159,Z159⟩,⟨(R u87 Z1182 87),(R Z5772 u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u43 Z2214 43),Z3375⟩,⟨⟨Z353,(R Z4956 u96 96),Z353,Z353⟩,⟨(R u27 Z1421 27),Z6364,(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u45 Z2339 45),Z3658⟩,⟨⟨(R u80 Z602 80),(R (R Z5155 u78 78) u96 96),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1768,Z7249,Z1768,Z1768⟩,(R u49 Z2688 49),Z3970⟩,⟨⟨Z990,(R (R Z5377 u96 96) u112 112),Z990,Z990⟩,Z1991,(R u60 Z3067 60),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4560 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,Z5482,Z1031,Z1031⟩,Z2051,(R u109 Z3143 109)⟩,⟨⟨(R u1 Z206 1),Z4804,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,(R Z5868 u112 112),Z1215,Z1215⟩,(R u43 Z2244 43),Z3458⟩,⟨⟨(R u80 Z396 80),Z5029,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u94 Z1501 94),Z6624,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5200,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),Z7648,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2777,(R Z4102 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z5712 u96 96) u112 112),Z1096,Z1096⟩,(R u56 Z2068 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z260,(R Z4867 u96 96),Z260,Z260⟩,⟨(R u90 Z1286 90),Z6056,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u45 Z2303 45),Z3521⟩,⟨⟨(R u90 Z488 90),(R (R Z5068 u78 78) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u27 Z1585 27),(R Z6828 u64 64),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u49 Z2532 49),Z3837⟩,⟨⟨(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R Z5269 u96 96),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112)⟩,⟨Z1887,(R Z7847 u64 64),Z1887,Z1887⟩,(R u56 Z2844 56),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4675 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1135 94),(R Z5753 u96 96),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u109 (R u107 Z2140 107) 109),Z3321⟩,⟨⟨Z300,(R Z4915 u78 78),Z300,Z300⟩,⟨(R u27 Z1363 27),(R Z6168 u64 64),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u109 Z2326 109),Z3614⟩,⟨⟨(R u107 Z551 107),(R Z5139 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6959,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u60 (R u56 Z2633 56) 60),Z3875⟩,⟨⟨Z922,(R Z5306 u112 112),Z922,Z922⟩,Z1962,(R u60 Z2957 60),Z4308⟩⟩,⟨⟨⟨Z172,(R (R Z4758 u78 78) u96 96),Z172,Z172⟩,⟨(R u87 Z1186 87),(R Z5778 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2226 107),Z3394⟩,⟨⟨Z365,Z4965,Z365,Z365⟩,⟨(R u60 Z1432 60),Z6420,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2381 u78 78) u112 112),Z3677⟩,⟨⟨Z618,(R Z5164 u78 78),Z618,Z618⟩,⟨Z1772,Z7411,Z1772,Z1772⟩,(R u113 Z2714 113),(R Z4012 u96 96)⟩,⟨⟨Z994,(R Z5410 u112 112),Z994,Z994⟩,Z1995,(R u60 (R Z3076 u59 59) 60),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4567 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,(R Z5489 u112 112),Z1041,Z1041⟩,(R u56 Z2055 56),(R Z3179 u64 64)⟩,⟨⟨(R u65 Z226 65),Z4812,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1219 56),Z5976,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u60 (R u43 Z2248 43) 60),Z3465⟩,⟨⟨(R u1 Z414 1),(R Z5042 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1552 90) 94),(R Z6688 u64 64),(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,(R u113 Z2516 113),Z3764⟩,⟨⟨(R Z746 u16 16),Z5207,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1847,(R Z7672 u64 64),Z1847,Z1847⟩,(R Z2784 u120 120),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R Z5720 u112 112),Z1102,Z1102⟩,Z2082,Z3246⟩,⟨⟨Z264,Z4882,Z264,Z264⟩,⟨(R u94 (R u90 Z1339 90) 94),Z6076,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u45 Z2310 45),Z3553⟩,⟨⟨Z500,(R Z5077 u78 78),Z500,Z500⟩,⟨(R u87 Z1613 87),Z6863,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2552 113),Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5275 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z1892 45),(R (R u56 Z2861 56) u64 64),(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z141,Z4691,Z141,Z141⟩,⟨(R u94 Z1141 94),(R Z5759 u96 96),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2177,Z3326⟩,⟨⟨(R u87 Z329 87),Z4921,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1372 27),Z6300,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u45 Z2330 45),Z3618⟩,⟨⟨(R Z586 u16 16),(R (R Z5143 u78 78) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6978,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u60 (R u56 Z2645 56) 60),Z3880⟩,⟨⟨(R u90 Z929 90),(R Z5322 u112 112),(R u90 Z929 90),(R u90 Z929 90)⟩,Z1967,(R u90 Z2982 90),(R Z4331 u96 96)⟩⟩,⟨⟨⟨Z177,(R Z4767 u78 78),Z177,Z177⟩,⟨(R u87 Z1190 87),Z5796,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2230 107),Z3412⟩,⟨⟨(R Z378 u16 16),Z5006,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1466,Z6464,Z1466,Z1466⟩,(R u45 (R u43 Z2395 43) 45),Z3708⟩,⟨⟨(R u45 Z631 45),(R Z5172 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1778,Z7430,Z1778,Z1778⟩,(R u113 Z2726 113),Z4028⟩,⟨⟨Z1000,(R Z5459 u112 112),Z1000,Z1000⟩,Z2017,(R u45 Z3111 45),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4571 u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),Z5498,(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u56 Z2059 56),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z4854 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1230 87),Z6000,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u60 (R u43 Z2252 43) 60),Z3491⟩,⟨⟨Z466,(R Z5050 u112 112),Z466,Z466⟩,⟨Z1572,(R Z6712 u64 64),Z1572,Z1572⟩,(R u49 Z2524 49),Z3771⟩,⟨⟨Z750,(R Z5217 u112 112),Z750,Z750⟩,⟨Z1862,(R Z7747 u64 64),Z1862,Z1862⟩,(R u56 Z2790 56),(R (R Z4149 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4632 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z5732,Z1111,Z1111⟩,(R (R Z2099 u112 112) u120 120),Z3263⟩,⟨⟨Z277,Z4892,Z277,Z277⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z6100 u64 64),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u109 Z2315 109),Z3560⟩,⟨⟨(R u43 Z516 43),(R (R Z5092 u78 78) u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1630,Z6872,Z1630,Z1630⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5286,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1913,(R (R u56 Z2866 56) u64 64),Z4220⟩⟩,⟨⟨⟨Z152,(R Z4708 u112 112),Z152,Z152⟩,⟨(R u87 Z1177 87),(R Z5766 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2203,Z3353⟩,⟨⟨(R u87 Z336 87),(R Z4932 u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1413,Z6340,Z1413,Z1413⟩,(R u45 Z2335 45),Z3637⟩,⟨⟨(R Z591 u16 16),(R (R Z5149 u78 78) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1746,(R Z7026 u64 64),Z1746,Z1746⟩,Z2670,Z3884⟩,⟨⟨(R u87 Z968 87),(R Z5368 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,Z1979,(R Z2993 u124 124),Z4348⟩⟩,⟨⟨⟨Z181,Z4782,Z181,Z181⟩,⟨(R u87 Z1194 87),Z5826,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2236 107),Z3433⟩,⟨⟨Z383,(R Z5012 u96 96),Z383,Z383⟩,⟨(R Z1490 u30 30),Z6504,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2456 u64 64),Z3719⟩,⟨⟨(R u109 Z659 109),(R Z5181 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R Z7511 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2738 56),Z4048⟩,⟨⟨Z1004,(R Z5465 u96 96),Z1004,Z1004⟩,Z2038,(R u45 Z3119 45),(R Z4535 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4552,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,(R Z5472 u96 96),Z1019,Z1019⟩,Z2048,(R u109 Z3137 109)⟩,⟨⟨Z187,(R Z4794 u112 112),Z187,Z187⟩,⟨Z1212,(R Z5855 u112 112),Z1212,Z1212⟩,(R u107 Z2241 107),Z3454⟩,⟨⟨(R u80 Z393 80),(R Z5019 u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u94 Z1498 94),Z6608,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u49 Z2490 49),Z3756⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5193,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1804 43),Z7593,(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2754,Z4088⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4584 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),(R Z5709 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u56 Z2065 56),Z3205⟩,⟨⟨Z255,(R Z4862 u96 96),Z255,Z255⟩,⟨(R u27 Z1266 27),Z6036,(R u27 Z1266 27),(R u27 Z1266 27)⟩,(R u45 Z2299 45),Z3501⟩,⟨⟨(R Z483 u26 26),(R Z5064 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u27 Z1579 27),Z6800,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u49 Z2529 49),Z3823⟩,⟨⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R Z5263 u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,⟨Z1884,(R Z7826 u64 64),Z1884,Z1884⟩,(R u87 Z2833 87),(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z87,Z4672,Z87,Z87⟩,⟨(R u94 Z1126 94),Z5742,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u45 (R u43 Z2115 43) 45),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z297 u78 78),(R Z4910 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1357 90),Z6140,(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u109 Z2321 109),Z3589⟩,⟨⟨(R u107 Z542 107),(R Z5100 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6936,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2591 49),Z3869⟩,⟨⟨(R Z907 u26 26),Z5301,(R Z907 u26 26),(R Z907 u26 26)⟩,Z1943,Z2946,(R Z4276 u96 96)⟩⟩,⟨⟨⟨Z160,(R Z4752 u78 78),Z160,Z160⟩,⟨(R u87 Z1183 87),(R Z5773 u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u43 Z2216 43),Z3385⟩,⟨⟨Z354,Z4960,Z354,Z354⟩,⟨(R u60 (R u27 Z1422 27) 60),Z6372,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,(R u109 Z2360 109),Z3670⟩,⟨⟨(R u80 Z608 80),(R (R Z5156 u78 78) u96 96),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1769,Z7266,Z1769,Z1769⟩,(R u49 Z2694 49),(R Z3980 u78 78)⟩,⟨⟨Z991,(R Z5380 u96 96),Z991,Z991⟩,Z1992,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4564 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,(R Z5483 u112 112),Z1036,Z1036⟩,(R u56 Z2052 56),(R u109 Z3145 109)⟩,⟨⟨(R u1 Z207 1),Z4807,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u56 Z1216 56),Z5956,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u60 (R u43 Z2245 43) 60),Z3460⟩,⟨⟨(R u80 Z397 80),(R Z5031 u112 112),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1503,(R Z6628 u64 64),Z1503,Z1503⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R Z696 u30 30),Z5202,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1819 107),Z7649,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2780,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4600,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,(R Z5715 u96 96),Z1098,Z1098⟩,(R u56 Z2069 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z261,Z4870,Z261,Z261⟩,⟨(R Z1306 u91 91),Z6064,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u45 Z2306 45),Z3531⟩,⟨⟨Z489,(R Z5071 u78 78),Z489,Z489⟩,⟨Z1588,Z6833,Z1588,Z1588⟩,(R u113 Z2549 113),Z3842⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5270 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,(R Z7848 u64 64),Z1888,Z1888⟩,(R u56 Z2847 56),(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4676 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1136 94),(R Z5754 u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u109 (R u107 Z2141 107) 109),Z3322⟩,⟨⟨Z309,(R (R Z4916 u78 78) u112 112),Z309,Z309⟩,⟨(R u27 Z1365 27),Z6204,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2327 109),Z3615⟩,⟨⟨(R u107 Z556 107),(R Z5140 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6961,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u60 Z2636 60),Z3876⟩,⟨⟨(R u90 Z924 90),Z5312,(R u90 Z924 90),(R u90 Z924 90)⟩,Z1964,(R u60 Z2958 60),Z4328⟩⟩,⟨⟨⟨Z173,(R Z4762 u78 78),Z173,Z173⟩,⟨(R u87 Z1187 87),(R (R Z5781 u96 96) u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2227 107),Z3395⟩,⟨⟨(R Z374 u16 16),(R Z5002 u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u60 Z1433 60),Z6440,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 (R u43 Z2383 43) 45),Z3679⟩,⟨⟨(R u45 Z622 45),(R Z5166 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,Z7413,Z1774,Z1774⟩,(R u113 Z2718 113),Z4016⟩,⟨⟨Z995,(R Z5454 u96 96),Z995,Z995⟩,Z2009,(R (R u60 (R Z3077 u59 59) 60) u64 64),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4568 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,Z5492,Z1042,Z1042⟩,Z2056,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4849 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1221 56),Z5980,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u43 Z2249 43),Z3467⟩,⟨⟨Z455,Z5045,Z455,Z455⟩,⟨(R u94 Z1554 94),Z6696,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u113 Z2518 113),Z3765⟩,⟨⟨(R Z747 u16 16),Z5211,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R Z7684 u64 64),Z1853,Z1853⟩,Z2785,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4624,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5726,Z1105,Z1105⟩,Z2088,Z3260⟩,⟨⟨Z267,Z4883,Z267,Z267⟩,⟨(R u94 (R u90 Z1340 90) 94),Z6084,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u45 Z2311 45),Z3555⟩,⟨⟨(R u90 Z501 90),(R (R Z5078 u78 78) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1614,Z6869,Z1614,Z1614⟩,(R u113 Z2553 113),Z3858⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5276 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z1898 45),(R u56 Z2863 56),Z4192⟩⟩,⟨⟨⟨Z146,Z4692,Z146,Z146⟩,⟨Z1144,(R Z5760 u96 96),Z1144,Z1144⟩,Z2178,Z3327⟩,⟨⟨(R u87 Z332 87),Z4926,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u27 Z1383 27) u59 59),Z6304,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,(R u45 Z2331 45),Z3619⟩,⟨⟨(R Z587 u16 16),(R Z5146 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R Z6981 u64 64),Z1731,Z1731⟩,(R u60 (R u56 Z2646 56) 60),Z3881⟩,⟨⟨Z932,Z5326,Z932,Z932⟩,Z1968,(R u90 Z2990 90),(R Z4332 u96 96)⟩⟩,⟨⟨⟨Z178,(R Z4774 u96 96),Z178,Z178⟩,⟨(R u87 Z1191 87),(R Z5802 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2232 107),Z3415⟩,⟨⟨(R Z379 u16 16),(R Z5007 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1477,Z6480,Z1477,Z1477⟩,(R u109 (R u107 Z2419 107) 109),Z3710⟩,⟨⟨(R u45 Z634 45),(R (R Z5173 u78 78) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1781,(R Z7433 u64 64),Z1781,Z1781⟩,Z2734,(R Z4030 u112 112)⟩,⟨⟨Z1001,Z5462,Z1001,Z1001⟩,Z2018,(R u45 Z3113 45),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4572 u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R Z5501 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2060,(R u94 Z3193 94)⟩,⟨⟨Z244,Z4858,Z244,Z244⟩,⟨(R u87 Z1233 87),Z6006,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2270 107),Z3493⟩,⟨⟨Z470,(R Z5057 u78 78),Z470,Z470⟩,⟨(R u27 Z1573 27),Z6725,(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u49 Z2525 49),Z3773⟩,⟨⟨(R u80 Z752 80),Z5220,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1863,(R Z7753 u64 64),Z1863,Z1863⟩,(R u56 Z2793 56),(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4648,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5733 u112 112),Z1114,Z1114⟩,(R (R Z2100 u112 112) u120 120),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨Z285,Z4893,Z285,Z285⟩,⟨(R u90 Z1349 90),Z6112,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u109 Z2316 109),Z3572⟩,⟨⟨(R u43 Z519 43),(R Z5093 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6873 u64 64),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2558 113),Z3863⟩,⟨⟨Z895,(R Z5287 u112 112),Z895,Z895⟩,(R u109 Z1918 109),(R u49 Z2902 49),Z4228⟩⟩,⟨⟨⟨Z154,Z4732,Z154,Z154⟩,⟨(R u87 Z1179 87),(R Z5767 u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2204,Z3357⟩,⟨⟨(R u87 Z340 87),(R Z4942 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1418 27),(R Z6348 u64 64),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u45 Z2336 45),Z3639⟩,⟨⟨(R u80 Z592 80),(R (R Z5150 u78 78) u96 96),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1754,(R Z7081 u64 64),Z1754,Z1754⟩,(R (R Z2675 u120 120) u124 124),Z3885⟩,⟨⟨(R u87 Z969 87),Z5372,(R u87 Z969 87),(R u87 Z969 87)⟩,Z1988,(R u107 Z3037 107),(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z182,Z4784,Z182,Z182⟩,⟨(R u87 Z1195 87),Z5827,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u107 Z2237 107),Z3434⟩,⟨⟨(R u80 Z384 80),(R Z5013 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1491 u30 30),(R Z6532 u64 64),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R Z2457 u16 16),Z3722⟩,⟨⟨(R u109 Z660 109),(R Z5182 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1792 43),Z7568,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2742,(R Z4052 u78 78)⟩,⟨⟨Z1006,(R Z5466 u96 96),Z1006,Z1006⟩,Z2043,(R u45 Z3121 45),(R Z4536 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20504 ok20504)
