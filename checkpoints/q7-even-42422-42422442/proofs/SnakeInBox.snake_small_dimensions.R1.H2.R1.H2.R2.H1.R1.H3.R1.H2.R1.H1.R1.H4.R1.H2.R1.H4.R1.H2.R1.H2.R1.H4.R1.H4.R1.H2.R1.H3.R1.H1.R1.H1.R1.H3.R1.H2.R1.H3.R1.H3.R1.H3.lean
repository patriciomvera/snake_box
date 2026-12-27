import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s40671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527069) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 8265006115321614434320) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1004407181917274154) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826975) (lf 101165807632432) (lf 1826975) (lf 1826975))) (node (node (lf 13490004103) (lf 3408193) (lf 13490004103) (lf 13490004103)) (node (lf 7449485327) (lf 131954281152576) (lf 7449485327) (lf 7449485327)) (node (lf 100344827885064449117683724) (lf 7231754255613330292744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 936842186350526506) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3424633) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 9371810779537410097204) (lf 1499191) (lf 1499191)) (node (lf 114912858316945) (lf 87970325856268) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574799) (lf 7674728341350577111096) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14563942549) (lf 954870333990141982) (lf 14563942549) (lf 14563942549)) (node (lf 434221) (lf 950360685840629772) (lf 434221) (lf 434221)) (node (lf 1630359) (lf 936826793187737614) (lf 1630359) (lf 1630359)) (lf 139104664576213))) (node (node (node (lf 1597579) (lf 1148555360443547838) (lf 1597579) (lf 1597579)) (node (lf 15637880969) (lf 105563719991326) (lf 15637880969) (lf 15637880969)) (node (lf 8486430125394151096454) (lf 127558314950704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 1062957274937262148) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 136353133035596) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132620) (lf 1062937482117349384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 130853293113386) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817679) (lf 3506559) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015642742935) (lf 7600977398250670227520) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353681) (lf 855760899175481356) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374734) (lf 114361960628286) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 86871821664394) (lf 1080969474624847936) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592287) (lf 950360685974847502) (lf 4362592287) (lf 4362592287)) (node (lf 16711885001) (lf 8707908115977032499214) (lf 16711885001) (lf 16711885001)) (lf 9298262528114529304756))) (node (node (node (lf 11074084997) (lf 3440913) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 14161526846) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 93469494558756) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 1089970077883973778) (lf 138553498501216) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405666967695) (lf 1044909887320358920) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 1071961172301299760) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 12080930868) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 8265069196502723313736) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 8781532961585907662860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225344864161882050265136) (lf 129756331606096) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 8191075032088930599054) (lf 1008922877850550356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 1098994317488193556) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810635) (lf 1062930883168043028) (lf 1810635) (lf 1810635)) (lf 9372063017957968363702))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 15570985064) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3178861) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852171301) (lf 9298023791147809767454) (lf 7852171301) (lf 7852171301)) (node (lf 62128917192783) (lf 130851011411976) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 1099008059235991600) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 15033983072) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 1062965519663857672) (lf 16711688377) (lf 16711688377)) (node (lf 974919) (lf 1071944681774759950) (lf 974919) (lf 974919)) (lf 16846332147)) (node (node (lf 303139) (lf 113259361976336) (lf 303139) (lf 303139)) (node (lf 106115624272032) (lf 950360687451242532) (lf 106115624272032) (lf 106115624272032)) (node (lf 6241820749) (lf 765702107344224292) (lf 6241820749) (lf 6241820749)) (lf 1121531562716496056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000063196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 8265042144118633463824) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 1099000916034355242) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 127554087092272) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490004101) (lf 3547567) (lf 13490004101) (lf 13490004101)) (node (lf 4228210703) (lf 112163608428616) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871749) (lf 720654014831771656) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757368004680) (lf 97867943788586) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175837705) (lf 3539321) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 7527136373262611120182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506252353743) (lf 10738565132) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735143) (lf 8781587028970692018232) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942537) (lf 1144021518340046878) (lf 14563942537) (lf 14563942537)) (node (lf 8389140533) (lf 1071979316256817164) (lf 8389140533) (lf 8389140533)) (node (lf 5973385289) (lf 8781451897892126474254) (lf 5973385289) (lf 5973385289)) (lf 139104933028021))) (node (node (node (lf 872488965) (lf 3162371) (lf 872488965) (lf 872488965)) (node (lf 1044936279761125512) (lf 116558836432926) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 130856849883184) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 13959954512) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 123159127523406) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028331806791) (lf 7231862342004387381256) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712016073) (lf 1044932977064558640) (lf 16712016073) (lf 16712016073))) (node (node (lf 114909770817673) (lf 878288798419763216) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 9371864829330008408128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966672) (lf 1062926485121531916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 8781587035567761784900) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399830) (lf 927851487487967304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 1062965520066510862) (lf 4228309023) (lf 4228309023)) (node (lf 761931) (lf 129751902421006) (lf 761931) (lf 761931)) (lf 8121147447))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 138550008840236) (lf 3288703013) (lf 3288703013)) (node (lf 128107668906181) (lf 14966882372) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 1071946878650023972) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579237) (lf 139654083887216) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 9002839845076273135624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 1044942872669356080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981059645083369476) (lf 12886237248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 9298113886230101524552) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 8707908114877520871436) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650863194270) (lf 122606956314666) (lf 139650863194270) (lf 139650863194270)) (node (lf 2056415) (lf 97866467393556) (lf 2056415) (lf 2056415)) (lf 13872496543863466164280))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753983303820) (lf 113261912113206) (lf 129753983303820) (lf 129753983303820)) (node (lf 15772278987) (lf 1099008065611399276) (lf 15772278987) (lf 15772278987)) (node (lf 7047274567) (lf 134151425392676) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740181) (lf 7600959372857044434988) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 6124958620587021942796) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 16375513136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1499287) (lf 16644333688) (lf 1499287) (lf 1499287)) (node (lf 516139) (lf 14161084424) (lf 516139) (lf 516139)) (node (lf 1777875) (lf 738668407435853838) (lf 1777875) (lf 1777875)) (lf 16846315699)) (node (node (lf 1466531) (lf 136349106503696) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 14161313828) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 936838893184614436) (lf 15101305037) (lf 15101305037)) (lf 1024123)))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 8855364976076177129488) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 122607492284464) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1310768) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1646729) (lf 3375433) (lf 1646729) (lf 1646729)) (node (lf 7449600015) (lf 131954818023496) (lf 7449600015) (lf 7449600015)) (node (lf 114912724033677) (lf 7231763262812585050120) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 8560172049193664806954) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389090457605750796) (lf 3391869) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015777091751) (lf 9371810780636921724982) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579145) (lf 7231862344203410636812) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 8781713129760258621496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972878685320429716) (lf 1080971125033140276) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1564735) (lf 122606285078542) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 104463134605326) (lf 8120901705) (lf 8120901705)) (lf 139104664461525))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1409392645) (lf 1409392645)) (node (lf 368683) (lf 138549069316126) (lf 368683) (lf 368683)) (node (lf 57729796874249) (lf 1062965522482430002) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 15570567272) (lf 1892515) (lf 1892515))) (node (node (lf 9887797105876965343236) (lf 3539279) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 139651802185806) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 7231889363602151653384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 936849882931986480) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233932) (lf 1008913528579162128) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 9298113881832055013440) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 7674647252368028483596) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 130855037943876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521357615255) (lf 1135017070347386952) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 14161133582) (lf 8523341855) (lf 8523341855)) (node (lf 1007699) (lf 6567779561946705330196) (lf 1007699) (lf 1007699)) (lf 17114800375))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 1071979320820219984) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 97867541135396) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 7852171315) (lf 8264961087021922041886) (lf 7852171315) (lf 7852171315)) (node (lf 1712209) (lf 8781505937789120135176) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 1062963868517138480) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 13691543628) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 8855446073854818779212) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 130851279847436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587536)) (node (node (lf 106113677910161) (lf 1144052856904466556) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592313) (lf 129757338665068) (lf 4362592313) (lf 4362592313)) (node (lf 2056395) (lf 8781587009179482718228) (lf 2056395) (lf 2056395)) (lf 13872496542763149099064))) (node (node (node (lf 1188989884648439812) (lf 3506487) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228259883) (lf 136351656640566) (lf 4228259883) (lf 4228259883)) (node (lf 59928820162629) (lf 15973638254) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 104464745218086) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 7379562419573154644020) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 8559928838321111941132) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 104465550524466) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282224791) (lf 16913031292) (lf 12282224791) (lf 12282224791)) (node (lf 352283) (lf 950340894631034892) (lf 352283) (lf 352283)) (node (lf 1777815) (lf 8560027918612425900046) (lf 1777815) (lf 1777815)) (lf 68727597867093)) (node (node (lf 10773348923200854310916) (lf 7084261372214724771856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 122606686961702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 1098968479770247204) (lf 16980353229) (lf 16980353229)) (lf 16980599027)))) (node (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1335431) (lf 1335431)) (node (lf 15637733513) (lf 9298275985030361579536) (lf 15637733513) (lf 15637733513)) (node (lf 13490512007) (lf 122608700391472) (lf 13490512007) (lf 13490512007)) (node (lf 1013431976714764448) (lf 936849888300892216) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10403029131) (lf 3490121) (lf 10403029131) (lf 10403029131)) (node (lf 4362477613) (lf 113263388508236) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629901) (lf 765699906710355976) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 114360618450986) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 88520417992845) (lf 3383707) (lf 88520417992845) (lf 88520417992845)) (node (lf 135802102669479) (lf 7822320312737077985344) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579089) (lf 91268860657676) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 8560172060188781084734) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 1004396184921784334) (lf 8523358271) (lf 8523358271)) (node (lf 1777877) (lf 107761669537806) (lf 1777877) (lf 1777877)) (lf 9298276040563618513108))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 105564659515436) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 1098994319904112696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 16375873652) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3490133) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602810945683) (lf 138552693194836) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644899552838074382) (lf 828737101985349640) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1098979471933243440) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 7600977402648716738632) (lf 66524816023605) (lf 66524816023605)) (node (lf 1744981) (lf 9002839847275296391180) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 9003056057440805912656) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014166282391) (lf 1080976073842098252) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341855) (lf 116008409235476) (lf 8523341855) (lf 8523341855)) (node (lf 1007643) (lf 801722100888240148) (lf 1007643) (lf 1007643)) (lf 16577880247))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 123157382692916) (lf 7315234829) (lf 7315234829)) (node (lf 8560262138234951729288) (lf 1062977070374420584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 8781532974780047196196) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301739535) (lf 3195235) (lf 5301739535) (lf 5301739535)) (node (lf 7852204085) (lf 7822284265248361283614) (lf 7852204085) (lf 7852204085)) (node (lf 44535523155985) (lf 8781587002582412951560) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 1062977062656868400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515701) (lf 1004393985495842824) (lf 1515701) (lf 1515701)) (node (lf 729111) (lf 87970460073998) (lf 729111) (lf 729111)) (lf 132507124957392)) (node (node (lf 15100813457) (lf 100065222246416) (lf 15100813457) (lf 15100813457)) (node (lf 106115691389089) (lf 950350791846445092) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810525) (lf 127553281785876) (lf 1810525) (lf 1810525)) (lf 1121531563521933528))) (node (node (node (lf 9731907719) (lf 3195197) (lf 9731907719) (lf 9731907719)) (node (lf 3288653839) (lf 112163071557696) (lf 3288653839) (lf 3288653839)) (node (lf 59928551661581) (lf 720652915320127496) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394254614662) (lf 3277173) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476296319140) (lf 8265006135112823734324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62128917192721) (lf 8707529812508821061644) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 127555295051826) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805764233) (lf 878301993499017246) (lf 10805764233) (lf 10805764233)) (node (lf 11585104751532353863706) (lf 1004393985764278284) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1827015) (lf 8781397854696597929998) (lf 1827015) (lf 1827015)) (lf 112434676557187077582389300)) (node (node (lf 15369347237) (lf 8264916043329066860560) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 1071979318001647654) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 882798996190953514) (lf 778271) (lf 778271)) (lf 2072701))))) (node (node (node (node (node (lf 90117) (lf 1139548161054703836) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 8855301925681393827856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1004410480452206634) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 104464342564912) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3440961) (lf 9731907717) (lf 9731907717)) (node (lf 4228210727) (lf 136352327729216) (lf 4228210727) (lf 4228210727)) (node (lf 100344827939109294114947084) (lf 8707493781512778776584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 1044928579018031146) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854089) (lf 3449251) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 9298113875234985246772) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 855771899526365196) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523751535) (lf 8707746009480191049784) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416360585) (lf 1008913529518686238) (lf 12416360585) (lf 12416360585)) (node (lf 1024053) (lf 1004407179904008204) (lf 1024053) (lf 1024053)) (node (lf 2023575) (lf 1044913185855242254) (lf 2023575) (lf 2023575)) (lf 139104664576181))) (node (node (node (lf 1335443) (lf 1148555359906676926) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 109961766567966) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 129756532932656) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 13154648132) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3490125) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 138552156323916) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 1098966279136378888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 828760191729549360) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802505322663) (lf 7822338327135587500096) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609906966728) (lf 882782497342357516) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788341966) (lf 127556100358206) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1004403881503293454) (lf 8523358271) (lf 8523358271)) (node (lf 1777865) (lf 8781695092272004923406) (lf 1777865) (lf 1777865)) (lf 9298276040562678857908))) (node (node (node (lf 13221568645) (lf 3457297) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 123156845821996) (lf 3020251173) (lf 3020251173)) (node (lf 119311039013061) (lf 14966833214) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 855774093315014692) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089971177395601554) (lf 139653010145376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532717199) (lf 1062924286098276360) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 1098982770468175920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 8855365006862502707272) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 107761535320076) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510795824) (lf 130855843250256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140627843104918) (lf 1080980469741125716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935550622) (lf 14161182740) (lf 105565935550622) (lf 105565935550622)) (node (lf 2056413) (lf 1071938082557001748) (lf 2056413) (lf 2056413)) (lf 2039929))) (node (node (node (lf 13355835527) (lf 3359023) (lf 13355835527) (lf 13355835527)) (node (lf 95119165653132) (lf 105565330604086) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893214411) (lf 15571083368) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 3195245) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852171285) (lf 9371810767442782191646) (lf 7852171285) (lf 7852171285)) (node (lf 53331750412305) (lf 134149546344456) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823917) (lf 15838576688) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237139) (lf 16107462768) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 1062972116733624328) (lf 16711688377) (lf 16711688377)) (node (lf 581655) (lf 1098966279539032078) (lf 581655) (lf 581655)) (lf 16443662515)) (node (node (lf 1351843) (lf 116557896908816) (lf 1351843) (lf 1351843)) (node (lf 12953518240) (lf 1062965521542905892) (lf 12953518240) (lf 12953518240)) (node (lf 8389369941) (lf 90170691289124) (lf 8389369941) (lf 8389369941)) (lf 1121530463204868280)))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 8855337954478412857360) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 14161362986) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 129753110380592) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1187977) (lf 3227973) (lf 1187977) (lf 1187977)) (node (lf 7449436175) (lf 113263120072776) (lf 7449436175) (lf 7449436175)) (node (lf 112713566560397) (lf 6051171642093026263048) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 8707718980185845383210) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091763) (lf 7822284278442500816950) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 6125057699778824273932) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735119) (lf 114361557975096) (lf 8523735119) (lf 8523735119))) (node (node (lf 14564139169) (lf 918841537910636588) (lf 14564139169) (lf 14564139169)) (node (lf 8389140525) (lf 1098994316951322636) (lf 8389140525) (lf 8389140525)) (node (lf 8120901717) (lf 8781478919489890746382) (lf 8120901717) (lf 8120901717)) (lf 136905641205973))) (node (node (node (lf 1409359877) (lf 3260675) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213000) (lf 123155906297886) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729796874309) (lf 134154579509296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 1062977066146562152) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3440975) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 131955220676686) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028331806735) (lf 8781388844198808289288) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 1062947375842476080) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 720655664502898824) (lf 878301992559493136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076626847213796245654) (lf 8265069192104676802624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906933904) (lf 1071933684510490636) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 114362363281476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777399822) (lf 954873085252239432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 1062972117136277518) (lf 8523341879) (lf 8523341879)) (node (lf 1007709) (lf 130851414065166) (lf 1007709) (lf 1007709)) (lf 8523800691))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1062965524495695952) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 11006246948) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 3408225) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579221) (lf 138555109113976) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 7231979435594699227144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1062957271447273520) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039680132456452) (lf 13087801408) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 136902151184567) (lf 8855446071655795523656) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002018649834406084) (lf 127552744914956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 134155988795496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805829777) (lf 1135030264486920288) (lf 10805829777) (lf 10805829777)) (node (lf 1144019871287656606) (lf 14966587440) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728715) (lf 8560117993903508357140) (lf 1728715) (lf 1728715)) (lf 13872496543863466033208))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 116560447045686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893197963) (lf 1099008066416705644) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 765703199339659302) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 3375473) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517816152213) (lf 8265042159511796252716) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 639588116121894924) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 8560118010396182773810) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 16643981379) (lf 10671546515) (lf 10671546515)) (node (lf 417835) (lf 14966390792) (lf 417835) (lf 417835)) (node (lf 1827033) (lf 7010501416418004992014) (lf 1827033) (lf 1827033)) (lf 9224480056519836713138)) (node (node (lf 1351717) (lf 138548129792016) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 14966620196) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 1044925284241702948) (lf 16980386013) (lf 16980386013)) (lf 8523833459)))) (node (node (node (node (lf 1597573) (lf 14093884496544902398014) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 9150539902853831098384) (lf 15637733541) (lf 15637733541)) (node (lf 5302198343) (lf 116010825220144) (lf 5302198343) (lf 5302198343)) (node (lf 123709622460577) (lf 1098976176351641650) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 11142328850567661961254) (lf 136352864600136) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 121510062301325) (lf 7674485120582419595272) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 107763548586026) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389090457605750792) (lf 3416479) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015777091735) (lf 9150512902146787754038) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 8707601870102859120652) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 130854232637496) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972878684649324680) (lf 878307492667850806) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592311) (lf 950349690858405902) (lf 4362592311) (lf 4362592311)) (node (lf 15101272277) (lf 7674728318260832927758) (lf 15101272277) (lf 15101272277)) (lf 139104664461493))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 139648580960286) (lf 94569476931722) (lf 94569476931722)) (node (lf 99135754527527676485877828) (lf 14161428530) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 1071986464424575084) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270329483274) (lf 3375445) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7717937171) (lf 123159530176596) (lf 7717937171) (lf 7717937171)) (node (lf 100948774286038799349235726) (lf 7674611221371986198536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 1044936275599491120) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233928) (lf 1080971122617221136) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558581) (lf 8855446067257749012544) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728707) (lf 7231952416195958210572) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 134153572876356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521357615247) (lf 1144024269602144328) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309023) (lf 14966439950) (lf 4228309023) (lf 4228309023)) (node (lf 679963) (lf 6789140490831622602772) (lf 679963) (lf 679963)) (lf 16712130791))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 112162266251316) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769540) (lf 14161674320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 9002839860469435924516) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973575) (lf 3514795) (lf 1140973575) (lf 1140973575)) (node (lf 29140480991253) (lf 7379562407478526738462) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 104462731952136) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 1071971067906097200) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147925125) (lf 13691805772) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 8855392031758801862734) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 134149814779916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507124990184)) (node (node (lf 123705863954577) (lf 86871082516496) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592305) (lf 1310803) (lf 4362592305) (lf 4362592305)) (node (lf 1663131) (lf 114359142055956) (lf 1663131) (lf 1663131)) (lf 136905775554745))) (node (node (node (lf 1188989885118226438) (lf 3211577) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3288686607) (lf 138550679928886) (lf 3288686607) (lf 3288686607)) (node (lf 44535388872717) (lf 15973736558) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 107763280150566) (lf 15638257831) (lf 15638257831))) (node (node (lf 927820697673220230) (lf 3482023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702591025317) (lf 7527136372163099492404) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 8781289767206029213708) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 114361155321906) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 1007659) (lf 122606285062156) (lf 1007659) (lf 1007659)) (node (lf 1728711) (lf 8781388847497343172622) (lf 1728711) (lf 1728711)) (lf 68727597867061)) (node (node (lf 88255274414894044026257412) (lf 7379472327789397770256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1004407181648838694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 11007164452) (lf 794719) (lf 794719)) (lf 16980599019)))) (node (node (node (node (lf 1597575) (lf 140204578824383) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 94568603549726) (lf 12416491657) (lf 12416491657)) (node (lf 15503843527) (lf 116012436029488) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976714698912) (lf 12349341752) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476770955) (lf 3539273) (lf 11476770955) (lf 11476770955)) (node (lf 3288702993) (lf 116561923440716) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 87970057420808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145189) (lf 8707908131370195288106) (lf 16175145189) (lf 16175145189))) (node (node (lf 114908697059469) (lf 3408255) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 8265042170506912530496) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 765688905688498188) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 107764890763326) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 253979) (lf 1135014320695902262) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 116008006582286) (lf 4362592311) (lf 4362592311)) (node (lf 15101272265) (lf 8560226076996030562318) (lf 15101272265) (lf 15101272265)) (lf 9298276040563618513076))) (node (node (node (lf 4630814725) (lf 3293453) (lf 4630814725) (lf 4630814725)) (node (lf 128654337392778) (lf 109962706092076) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912455614661) (lf 14161477688) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 765702099828031524) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 819754100241744018) (lf 139652204838996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 131405666967755) (lf 855758700152225800) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 12348489776) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 8265060189303468556360) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 64327135043605) (lf 101164465455116) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 105014166282383) (lf 1135019269370642508) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691372703) (lf 950360686377500692) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 828743699055116308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783975))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1071984268823871592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 3211625) (lf 2080497675) (lf 2080497675)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 114358336749576) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 1071984262045827120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 15033172003) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 1004396184519131144) (lf 16711622837) (lf 16711622837)) (node (lf 680007) (lf 801728704132038670) (lf 680007) (lf 680007)) (lf 132506990739664)) (node (node (lf 15101075617) (lf 105562780467216) (lf 15101075617) (lf 15101075617)) (node (lf 106115624272032) (lf 1004396186398179364) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321749) (lf 8781713109969049321492) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933496))) (node (node (node (lf 110510650499207) (lf 3244349) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449485351) (lf 113262583201856) (lf 7449485351) (lf 7449485351)) (node (lf 59929625468941) (lf 630578717843881992) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577781927) (lf 8781713119864653971494) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 8855301945472603127860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912858317001) (lf 81373255860236) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298226494919463764140) (lf 8781713126461723738162) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416458903) (lf 878307491057238046) (lf 12416458903) (lf 12416458903)) (node (lf 532533) (lf 116007872364556) (lf 532533) (lf 532533)) (node (lf 2023647) (lf 93468018163726) (lf 2023647) (lf 2023647)) (lf 112434676543674628493180980)) (node (node (lf 12148056197) (lf 9150395787665754980368) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 14161330214) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 936842191719497770) (lf 1843423) (lf 1843423)) (lf 8389566573))))) (node (node (node (node (node (lf 90119) (lf 139105000128748) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1004417077522071594) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 107762877497392) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 3506497) (lf 110510650499205) (lf 110510650499205)) (node (lf 2886000655) (lf 138551351017536) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114897932) (lf 8781280757807751200776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196226605860044900) (lf 1062942977795948586) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 44531361898505) (lf 3473785) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9298276004821570879540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595529) (lf 936836692819181580) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 107764488110136) (lf 7584211023) (lf 7584211023))) (node (node (lf 14564139157) (lf 1080971123556745246) (lf 14564139157) (lf 14564139157)) (node (lf 1024045) (lf 950367282910494732) (lf 1024045) (lf 1024045)) (node (lf 9076798002143725928598) (lf 1071934784022118414) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104933028069))) (node (node (node (lf 1597587) (lf 1148553160883421374) (lf 1597587) (lf 1597587)) (node (lf 127555698213028) (lf 112160789856286) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120453701) (lf 129757338239024) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 1062963872007028816) (lf 1990885) (lf 1990885))) (node (node (lf 11476885643) (lf 3539277) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605713) (lf 139651667968076) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 10738532360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712081641) (lf 855781789896425520) (lf 16712081641) (lf 16712081641))) (node (node (lf 114908697043081) (lf 10939924496) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265082710607389065360) (lf 936825693676109836) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144045712696983758) (lf 130854635290686) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 34636696870935) (lf 1144021520621748288) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956063) (lf 1004407180038225934) (lf 69823350956063) (lf 69823350956063)) (node (lf 2040025) (lf 127552879132686) (lf 2040025) (lf 2040025)) (lf 2023543))) (node (node (node (lf 10000375941) (lf 3522833) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 131952938975276) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035269) (lf 1062972120760156228) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 936838887815643172) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 3391835) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 1071931485487235080) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 12751192112) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 8265096218100487585864) (lf 136901614297269) (lf 136901614297269)) (node (lf 134704738771093) (lf 8781587004781436207116) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488242360368) (lf 8781713156148537688168) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8191210140627843104910) (lf 1080980471888609364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650863194294) (lf 14966489108) (lf 139650863194294) (lf 139650863194294)) (node (lf 1810587) (lf 9932505108) (lf 1810587) (lf 1810587)) (lf 66528306077753))) (node (node (node (lf 11208417415) (lf 3457327) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303844) (lf 109963377180726) (lf 129753983303844) (lf 129753983303844)) (node (lf 15772262603) (lf 1071986467847127148) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3244397) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 8855364983772758523934) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434513) (lf 720654015100207116) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091597) (lf 1099009158747635760) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302679) (lf 16107724912) (lf 1302679) (lf 1302679)) (node (lf 2039993) (lf 1071979315988381704) (lf 2039993) (lf 2039993)) (node (lf 974871) (lf 10738581518) (lf 974871) (lf 974871)) (lf 16846348531)) (node (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1062972118612672548) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 801730904363253796) (lf 8389369933) (lf 8389369933)) (lf 2056315)))) (node (node (node (node (lf 1138821) (lf 139104597410012) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 7600977371862391160848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 14966669354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457315920) (lf 130852622024752) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490069641) (lf 3260741) (lf 13490069641) (lf 13490069641)) (node (lf 7449600039) (lf 116561655005256) (lf 7449600039) (lf 7449600039)) (node (lf 130305886871693) (lf 639585917098639368) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 104465013653546) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398541) (lf 3219847) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957927) (lf 8855301946572114755638) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595473) (lf 6272631652368769122316) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735787) (lf 8707908139066776682552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 828750302433935496) (lf 1080971124496269356) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8389042221) (lf 14161117196) (lf 8389042221) (lf 8389042221)) (node (lf 6510288969) (lf 7674701296663068655630) (lf 6510288969) (lf 6510288969)) (lf 136905641205941))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 127555698196616) (lf 131951999451166) (lf 127555698196616) (lf 127555698196616)) (node (lf 44535120437257) (lf 1728560) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 1071984265401319528) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333661712) (lf 136353267253326) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 61028197556239) (lf 90169080578056) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925227) (lf 1071954575231434800) (lf 1925227) (lf 1925227))) (node (node (lf 7674566190327676371080) (lf 878307490117713936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651826838) (lf 8855365002464456196160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609772716176) (lf 1098955282677366796) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 127556503011396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613777367054) (lf 1008916280780783688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516127) (lf 1071979316391034894) (lf 516127) (lf 516127)) (node (lf 761883) (lf 134149948997646) (lf 761883) (lf 761883)) (lf 8523800631))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 100067638165556) (lf 3288702989) (lf 3288702989)) (node (lf 128106595131529) (lf 1062972121565462608) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 6789203550022498926628) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3440993) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187621) (lf 139654620758136) (lf 3557187621) (lf 3557187621)) (node (lf 8781650092566125265038) (lf 8560145008904202862600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 13153894448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925139) (lf 13423108168) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 8265069198701746569292) (lf 1515703) (lf 1515703)) (node (lf 8117540287063797563540) (lf 9003074034455920082956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 130857722298476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12953329823) (lf 1144037463741677664) (lf 12953329823) (lf 12953329823)) (node (lf 139650796011678) (lf 122607895838776) (lf 139650796011678) (lf 139650796011678)) (node (lf 2056403) (lf 9002839851673342902292) (lf 2056403) (lf 2056403)) (lf 113643491687329514818043960))) (node (node (node (lf 1188959098322862084) (lf 3359031) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129753983254668) (lf 123157516910646) (lf 129753983254668) (lf 129753983254668)) (node (lf 8634004080183119200394) (lf 15839420524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 93469628776486) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 3408241) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 8265069181109560524844) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 7010402336126691033100) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 9002839868166017318962) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (node (lf 417819) (lf 950337596096102412) (lf 417819) (lf 417819)) (node (lf 1777863) (lf 7231862345302922264590) (lf 1777863) (lf 1777863)) (lf 2007157)) (node (node (lf 10773132750418740527108) (lf 139647641436176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1004396186532397094) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 1062939682751217700) (lf 14832804045) (lf 14832804045)) (lf 1040507)))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 9298113855443775946768) (lf 12416508041) (lf 12416508041)) (node (lf 13893181639) (lf 122608297689136) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976714764496) (lf 11946688562) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567661961230) (lf 138551887888456) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130306155323533) (lf 8781289765007005958152) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 8560226092389193351210) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605734408) (lf 3506557) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505339063) (lf 7527172407557188288576) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 8781388846397831544844) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 134152767569976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972878685320429704) (lf 900827140072210486) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 532543) (lf 950350790370050062) (lf 532543) (lf 532543)) (node (lf 14564368585) (lf 8560172033800502018062) (lf 14564368585) (lf 14564368585)) (lf 139104664330421))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575394) (lf 98967589650476) (lf 128654404575394) (lf 128654404575394)) (node (lf 99135164195684672269221896) (lf 1062965522885083192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 15839002732) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270329483268) (lf 3391829) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 100617462112403) (lf 131955623329876) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 8560054936911655288840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1062950674377408560) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155217544) (lf 1144021517400522768) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136309) (lf 9371954901322555981888) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990867) (lf 7674674273965792755724) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 8707908152260916215888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105014166282395) (lf 927853686511222860) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341879) (lf 950349691261059092) (lf 8523341879) (lf 8523341879)) (node (lf 1007691) (lf 9002749779680795328532) (lf 1007691) (lf 1007691)) (lf 16712130743))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 113261777895476) (lf 7315234853) (lf 7315234853)) (node (lf 7969930299079227113608) (lf 14966980688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 101166076067876) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080514063) (lf 3539297) (lf 2080514063) (lf 2080514063)) (node (lf 3825639461) (lf 7527136360068471586846) (lf 3825639461) (lf 3825639461)) (node (lf 53331750412365) (lf 7674728314962298044424) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 1098992666072973360) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295408773) (lf 13826023502) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 8855446074954330406990) (lf 12953526453) (lf 12953526453)) (node (lf 729159) (lf 747685508603494414) (lf 729159) (lf 729159)) (lf 1085498367919587536)) (node (node (lf 123708011454623) (lf 94567664025616) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543153) (lf 1728672) (lf 4362543153) (lf 4362543153)) (node (lf 2056347) (lf 8707908119275567382548) (lf 2056347) (lf 2056347)) (lf 136905641238713))) (node (node (node (lf 1188989885118226436) (lf 3277113) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449485355) (lf 139650191573046) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162573) (lf 16376291444) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 8781587019075087368230) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764490) (lf 3506545) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702322458773) (lf 7600923348458071916596) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 78074720927756) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 8707908135768241799218) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805764245) (lf 878300893987373086) (lf 10805764245) (lf 10805764245)) (node (lf 4228276267) (lf 1004392886252634124) (lf 4228276267) (lf 4228276267)) (node (lf 2023635) (lf 90169483231246) (lf 2023635) (lf 2023635)) (lf 66528305913909)) (node (node (lf 12148121765) (lf 7527046280379342618640) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 1004417077253636134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 11141382182) (lf 778319) (lf 778319)) (lf 17114816755)))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 1204363) (lf 1204363)) (node (lf 15637880997) (lf 98966650126366) (lf 15637880997) (lf 15637880997)) (node (lf 13893165191) (lf 122609505796144) (lf 13893165191) (lf 13893165191)) (node (lf 1013431976446263456) (lf 1071961175657136190) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624254603) (lf 3375437) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 123158993305676) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 855771899257929736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 127554758180906) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 88520417992841) (lf 3441023) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015642841239) (lf 8855337980866691924032) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 8707628891700623392780) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374758) (lf 8560226103384309628990) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671579283) (lf 1144021519950659638) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 122605076348942) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 8781587005880947834894) (lf 16711950553) (lf 16711950553)) (lf 9298276040563618382004))) (node (node (node (lf 9463472261) (lf 3375377) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1062972120357503038) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 7010528450110397169700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3408215) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177462849698) (lf 131956428636256) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131405666967751) (lf 882780298319101960) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1044939574134423600) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242404404) (lf 8855355999663247949896) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 102762974726248130400632900) (lf 104463000387596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 8781713142954398154832) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 105014032031887) (lf 1144026468625399884) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117047) (lf 1062965520469164052) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827037) (lf 936830091722620948) (lf 1827037) (lf 1827037)) (lf 17114783927))) (node (node (node (lf 13355786375) (lf 3260709) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 136351522422836) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1071984269629177960) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 8707800041680603316260) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497671) (lf 3260777) (lf 2080497671) (lf 2080497671)) (node (lf 64325255864341) (lf 8855301933377975222302) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434569) (lf 127552476479496) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 15570108464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 116007603929096) (lf 16711622837) (lf 16711622837)) (node (lf 679959) (lf 855771899660582926) (lf 679959) (lf 679959)) (lf 7852679219)) (node (node (lf 123708011454609) (lf 109960827043856) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953567416) (lf 116009482977316) (lf 12953567416) (lf 12953567416)) (node (lf 6510321741) (lf 130851816718356) (lf 6510321741) (lf 6510321741)) (lf 1121531563521802424))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 4228259855) (lf 116561118134336) (lf 4228259855) (lf 4228259855)) (node (lf 100344827939109294114947140) (lf 6789032397843495747592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3375481) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 9150449850652492824628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573325) (lf 738678309214519308) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007367613317292) (lf 130853829984306) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805747849) (lf 900827138461597726) (lf 10805747849) (lf 10805747849)) (node (lf 532525) (lf 122604942131212) (lf 532525) (lf 532525)) (node (lf 1826967) (lf 801718802353356814) (lf 1826967) (lf 1826967)) (lf 139104933028083)) (node (node (lf 15369412773) (lf 9297969740255699828752) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 14966636582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 1044928582776586282) (lf 1827023) (lf 1827023)) (lf 14020088513050675347548))))) (node (node (node (node (node (lf 155659) (lf 139105000128732) (lf 155659) (lf 155659)) (node (lf 12282290311) (lf 7600959357463881646096) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172896167502018) (lf 1071979318270083114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 114359947362352) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 7449436199) (lf 139650862661696) (lf 7449436199) (lf 7449436199)) (node (lf 114912724082829) (lf 76974940848136) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 11408900138) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44533509398543) (lf 3506553) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407757334) (lf 7379562420672666271798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858284177) (lf 1071944681640542220) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523735147) (lf 8707800052675719594040) (lf 8523735147) (lf 8523735147))) (node (node (lf 12416458889) (lf 1135014319085289502) (lf 12416458889) (lf 12416458889)) (node (lf 4362510381) (lf 1062965519932293132) (lf 4362510381) (lf 4362510381)) (node (lf 6510288981) (lf 9529851918) (lf 6510288981) (lf 6510288981)) (lf 139104933028053))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 113260301500446) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874311) (lf 130856044576816) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 1071971071261786192) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 116562057658446) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (node (lf 16175145161) (lf 936846584397054000) (lf 16175145161) (lf 16175145161))) (node (node (lf 114909770817677) (lf 13087408144) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 8855355995265201438784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855378520966094717072) (lf 1044912086343614476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 8560226106682844512324) (lf 1974385) (lf 1974385))) (node (node (lf 10551960965571011592206) (lf 918844288233209928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516151) (lf 1004417075643023374) (lf 516151) (lf 516151)) (node (lf 761939) (lf 8781713106670514438158) (lf 761939) (lf 761939)) (lf 8523817079))) (node (node (node (lf 11074117765) (lf 3227925) (lf 11074117765) (lf 11074117765)) (node (lf 7315234859) (lf 136350985551916) (lf 7315234859) (lf 7315234859)) (node (lf 114912455598217) (lf 14161576004) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 1062939679261065252) (lf 7047258149) (lf 7047258149))) (node (node (lf 918813498284261508) (lf 3318163) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825639475) (lf 138554572243056) (lf 3825639475) (lf 3825639475)) (node (lf 8781650092566125297862) (lf 9127198728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 936856480001851440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243022085866012676) (lf 13087719478) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526455) (lf 8855392028460266979400) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 114358605185036) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312604388730732592) (lf 129757942218856) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8191210140627843072142) (lf 1144030866671910996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1144019871287656606) (lf 122606687879206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827019) (lf 9002812830075578630164) (lf 1827019) (lf 1827019)) (lf 13872496543863466164312))) (node (node (node (lf 13356032135) (lf 3522863) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1071986468652433516) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 130852890460196) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431687) (lf 3342701) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716973740197) (lf 9371873817837565493278) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 6051171644292049518604) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 15972810800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237127) (lf 16643981347) (lf 1237127) (lf 1237127)) (node (lf 516147) (lf 1098994316682887176) (lf 516147) (lf 516147)) (node (lf 103367511432038938879508502) (lf 6125057700878335901710) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880243)) (node (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1071972720797663268) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 882795697656070180) (lf 15101305045) (lf 15101305045)) (lf 8523849851)))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 8855355968876922372112) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 116010422517808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 134151156957232) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 13490069641) (lf 3342661) (lf 13490069641) (lf 13490069641)) (node (lf 7449403407) (lf 123158724870216) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323589) (lf 7010402333927667777544) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 7674728333653995716650) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398537) (lf 3375485) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957911) (lf 9298023804341949300790) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 738667307924226060) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 8781695115361749106744) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972865490509791368) (lf 1135014320024813612) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1423205656265392172) (lf 14966423564) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 8120967257) (lf 9002866869972572291086) (lf 8120967257) (lf 8120967257)) (lf 136905641074869))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1826864) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 1099005863165591656) (lf 1892547) (lf 1892547))) (node (node (lf 9887652990688889487364) (lf 3490127) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 138552290541646) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 91268592222216) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 11945787440) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 900827137522073616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 9371873836529263165504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 9395634188) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 129755526299716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86441664369572064459407374) (lf 1080973874818842696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1040447) (lf 9530138638) (lf 1040447) (lf 1040447)) (node (lf 680011) (lf 10738630676) (lf 680011) (lf 680011)) (lf 16712130803))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (node (lf 128107668971721) (lf 1071972723750453328) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 9002812838871671652388) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 3473761) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187605) (lf 139654889193596) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092016033906830) (lf 8707718961494147710984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 1044949469739221040) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408787) (lf 13423370312) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 8855365009061525962828) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 129751768203276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 134156391448686) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15100813471) (lf 1135039060579942512) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 122608298491966) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 101165002326036) (lf 1728667) (lf 1728667)) (lf 13872496543862660726840))) (node (node (node (lf 9740205138888510980100) (lf 3424567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288686631) (lf 131953610063926) (lf 3288686631) (lf 3288686631)) (node (lf 1679437) (lf 15839518828) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 11140464678) (lf 16577798375) (lf 16577798375))) (node (node (lf 711647915559436422) (lf 3441009) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 7674485122781442850828) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 101167015591986) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546503) (lf 16912769148) (lf 10671546503) (lf 10671546503)) (node (lf 1007667) (lf 1004380791624548364) (lf 1007667) (lf 1007667)) (node (lf 2023641) (lf 7674584203072756809742) (lf 2023641) (lf 2023641)) (lf 66528306159669)) (node (node (lf 10773348927599370608674) (lf 6346391609265000529936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 116009617195046) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 1071946882005975076) (lf 16980353237) (lf 16980353237)) (lf 17114833147)))) (node (node (node (node (lf 1204359) (lf 14093884494345342271550) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 9298239956233342550032) (lf 15637880999) (lf 15637880999)) (node (lf 15503794375) (lf 116011630624816) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 855785095008075832) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661928462) (lf 139651399532616) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130305886822541) (lf 78074452492296) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 8781587021274110623786) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 7600959383852160712768) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 90169349013516) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 7674728344649111994430) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972878685320413320) (lf 954870335600754742) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362592287) (lf 1004393985898496014) (lf 4362592287) (lf 4362592287)) (node (lf 16711885013) (lf 8781532962685419290638) (lf 16711885013) (lf 16711885013)) (lf 134705544077493))) (node (node (node (lf 2483200005) (lf 3195149) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 100067101294636) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1071979319209607224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 15973220462) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3473749) (lf 95117487743115) (lf 95117487743115)) (node (lf 133602945179827) (lf 136353669906516) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 93467615510536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 1071957873766367280) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 10603487262) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 9298276011418640646208) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728659) (lf 8707691942095406694412) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 8781695128555888640080) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88521357582479) (lf 1008918479804039244) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 1004396185324437524) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 90169885884436) (lf 614427) (lf 614427)) (lf 17114783987))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1062977069569114216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 104464611000356) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 3162467) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639445) (lf 7600923336363444011038) (lf 3825639445) (lf 3825639445)) (node (lf 62127843434573) (lf 8707745983091911983112) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 13959299120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295670933) (lf 14228414548) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184565) (lf 1004379691844468744) (lf 136902151184565) (lf 136902151184565)) (node (lf 974937) (lf 765699907113009166) (lf 974937) (lf 974937)) (lf 132507124990160)) (node (node (lf 12953329809) (lf 98965710602256) (lf 12953329809) (lf 12953329809)) (node (lf 1441187619047669808) (lf 1826976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9224371956932425629850) (lf 8781695095570539806740) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136904835801273))) (node (node (node (lf 9731907719) (lf 3391803) (lf 9731907719) (lf 9731907719)) (node (lf 4228259879) (lf 109964048269376) (lf 4228259879) (lf 4228259879)) (node (lf 51132458639373) (lf 5239505895649074839560) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911047) (lf 114360350015526) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764486) (lf 3195253) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 828761849185206420) (lf 7822284277342989189172) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62127843385361) (lf 666609713886167052) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 8781695112063214223410) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416376981) (lf 819744752982736926) (lf 12416376981) (lf 12416376981)) (node (lf 8254808107) (lf 950350790235832332) (lf 8254808107) (lf 8254808107)) (node (lf 1728663) (lf 8707610878401625505806) (lf 1728663) (lf 1728663)) (lf 68727329169461)) (node (node (lf 11611185285) (lf 7600833256674315042832) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 1062965521677123622) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040479) (lf 93469226172458) (lf 1040479) (lf 1040479)) (lf 17114816747)))) (node (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 1335435) (lf 1335435)) (node (lf 15637717129) (lf 100066161770526) (lf 15637717129) (lf 15637717129)) (node (lf 15503777927) (lf 127557509644336) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 12751994942) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403045515) (lf 3391821) (lf 10403045515) (lf 10403045515)) (node (lf 4362477585) (lf 131955086458956) (lf 4362477585) (lf 4362477585)) (node (lf 8707800064226900869260) (lf 882793497022201864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016101) (lf 129753781469226) (lf 16712016101) (lf 16712016101))) (node (node (lf 114908697059465) (lf 3473791) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322675) (lf 9371846814931498893376) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178546321) (lf 93467883945996) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796814) (lf 8781587032269226901566) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956087) (lf 950357387439915022) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843417) (lf 114358739402766) (lf 1843417) (lf 1843417)) (lf 9150688575524852891828))) (node (node (node (lf 10000343173) (lf 3408145) (lf 10000343173) (lf 10000343173)) (node (lf 3288703019) (lf 113261241024556) (lf 3288703019) (lf 3288703019)) (node (lf 110514274869385) (lf 1071979319612260414) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 8707628904894762926116) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 136354475212896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858267791) (lf 936823494652854280) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 1062953972912341040) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 7822347338732888768584) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762089264516544363790356) (lf 8707745985290935238668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 9003074071839315427408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 105014031999119) (lf 1008919579315667022) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 1062972117538930708) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810643) (lf 1044916484390125588) (lf 1810643) (lf 1810643)) (lf 16577781943))) (node (node (node (lf 10134610055) (lf 3309861) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1099005866588143720) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 8781587017975575740452) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301854223) (lf 3342697) (lf 5301854223) (lf 5301854223)) (node (lf 3557072917) (lf 9150449838557864919070) (lf 3557072917) (lf 3557072917)) (node (lf 44535523123217) (lf 129751499767816) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091621) (lf 1071986461069115440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (node (lf 1581241) (lf 122604673695752) (lf 1581241) (lf 1581241)) (node (lf 778263) (lf 936836692953399310) (lf 778263) (lf 778263)) (lf 16577896691)) (node (node (lf 1008911880453079184) (lf 112159850332176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115624272032) (lf 122606552743972) (lf 106115624272032) (lf 106115624272032)) (node (lf 8389402717) (lf 134150351650836) (lf 8389402717) (lf 8389402717)) (lf 9187586568371679461560))) (node (node (node (lf 13490004103) (lf 3375425) (lf 13490004103) (lf 13490004103)) (node (lf 7449600049) (lf 123158187999296) (lf 7449600049) (lf 7449600049)) (node (lf 100344237589254090412032012) (lf 7010393326728413020168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 855777391849898026) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 3408249) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098979476296204436) (lf 9298023803242437673012) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132505178595533) (lf 765699906978791436) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 104465953177656) (lf 1957999) (lf 1957999))) (node (node (lf 12416458901) (lf 927828389891956766) (lf 12416458901) (lf 12416458901)) (node (lf 1024065) (lf 950357387305697292) (lf 1024065) (lf 1024065)) (node (lf 2023623) (lf 855761998687109134) (lf 2023623) (lf 2023623)) (lf 136905641320629)) (node (node (lf 99517413499013) (lf 7379562399781945344016) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 122606955397162) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 11409817642) (lf 2089183) (lf 2089183)) (lf 139105067245805))))))
set_option maxRecDepth 524288 in
private def p40671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a860c5f70772414285fc0ab022118162c684f30c0942f60748f80a17732a401350b98a1a133285bc561086d42d63f39052a16717a428a8614a1631a5c858863ca14f17dc3d690a6a1631b4c3f98802a15f18041dd90af00b2071a857c6010776419c80e819d004d42863f390a11a2142b62c684f50c0d41d62f7854e91a321fc442891911a6212c4689075035142ae3818744a00b14c4802485591122152854c5e90a2e185a853c3b510254296182886f920621ba851c7b30f5e18f2850c19720a5427e43f88851232234c42588d1035216b43045025a04a245a84ec29f1c21426e38a84c6a13317fc1df81c30baa2082834d0691095425e260871ea12b1fdc3fa863ca12714d43fa876aa12303a4264508f8a6217b42a7508d8a62153a845c3f70a95422628084630939421e0b0904ca10b194437a50839c2e0f5470150818a62152a83fc8d311a141f620c8584a0f717ac40350398d2e40e283cc5f901aa06b283bc6ff0e8941d62ac8608a0e71dfc3c6863ca0e30a841eb506f8f6217fc3be87850fde207c836c70d0e2218f2835c5a5032141062fb9040a0d3246446450678c020eec832c1710385410630488c91232212c48b9040a0c7169481b5061833e03840e0505f91a2234c44250438b421a8c3f048b5a08622d282ec8c920b7246448b50598be21b9440450578bee1eb41cf8812a0ab23247a950538bee1eb41db8812a0a31c0c40a503f8bf640fa827c41508b524464898910a09b17e41cb819b0351412e21c88b52093244c449503d8b4a0d8c81e50478a5e161c2a090459f1e3d4a821c913123541060d48565102540fe2ce9030a07b07340b28190a07719b440f4f899f12244281cc7b10bfe1a2c31e87f70e1a207a81bc169032140d63be87850c79214e4698852a0671ed43ee50318bd61862817c5830fb940b60358112a0571f2c814c8d111a6241a813c84b204b246443f502382d21ef419450218bfe1ec4410501f8542384237ec5fb0df940760cf81c283e300ec0f8501b8bda0fdc2a6501981363ef233dc67d0cf6161280bc6bd0e3940563de8820a02718cc31b814105813f9604d80c484731adc04d825f04713efe7df885890f719cc7f240cf814a175a065c0cb001a033a42dc87b10b5404635b8234a01f16943d887dea00f07a4803500d8cbe1e6a805c05f0b09184e2b6856f0c254026336871ca00f04f41778fc0a00b179c2a750038f6a40062d086a90fbd3e8e0f4831b05863e8c316801504193ffe05082368917175c654848b01993ff620b845a9ff719bc31e4fef8e523fba470c72911c13fe620c80269fef0f9429d83f29feb07a43158633041a005c1614ff383d2005400e820d0c5a0b0a7f8c1e10c9a0b840f74fef8d5e1b3a7f6c09501fe02ba7f5c7270de53fa62ca85849f2f01342a4815a8fc701347cb47db8fb615bc3f14fe78d621bd27f2c061041920de48688369fc717c44034fe18c661c72414c829001123ee32e86f490f723ec43d4fdf8d7e175a47bc8f7121a236a207c3e7092e103a7eec3e50c9614ec1fa4847908e23ec41c4fdb8ba21282470c6af0cce1b3c30f88e11216235a402c8050b8620327ecc0630b093f5e1f3840e9fab019c2c248f991d223e27dfc90d10d1239e0f18fbe905b20b44734fd387d2018c262867708413f463798fcf8d661ad42eb4fcd82e60cb27e5c6b7046d3f261f3804f0cc6102a252c3e7009e198c206449f894a170424f4fc78b46116a41dc8c71075222e41c88fb111523964728fc591f6216a7e1c6c1014e08e27e0c76305813efe33087630582003c1014fbd8d7a08da37ec5e70b26185a37cc6f90c461bf250cc83d142724644254a118caa1aaa507c65b100503de2b3884f120622fa07ac0f5002a03da506c76305da1e7a503ca07141e283427484d31421281e5098a0d1416135c5034a1394262cf426c8b42942713c42728b3893f727ec50987771431283e27b84eb09be2d3a506ca0d141e13745024fbb814e175a7dcc7630ca61e627dbc63d0e261bda7dac0a10d6e08ea7d9c6790d621c927d8c3d71f5f240448188828c2717ec309881f0ba2131a7d6c905112f23cc44b4fab8bf6166c28e86169f5317ec2ce86189f4f17ec27e846309913df62fe8f7c8893112421e85849f4b1af438f4c199832305c2c24fa3858618cc11d4fa18d7e08da7cfcf950e353e762c285d70eca18f43fb87c09f373da40e48f99833e009a22ec4170832083222bc45d0ada115a7cbc3e70a92197c2074f958d761ae42eb4f938b46064a7c8c5a303293e3e4658f8d922622d27c5c19f01513e2648988ca9f0f118423f48af88d6133a417c82f115d3e160ed8a209f070d640ab81928abf15942af88129f0317f420a846309f613227bfc5fb0a063df620a84cc9ef710542fd850309913de62fd850f0bd218527bbc46309353dd63b482c08e471af411d47218e4618ac3904f738f7a0f227b8c3511edf16940ca4f6d8bf2066c3f681ab1ed7204c0cbc85311a624820c6c1970ae206327b4c16b033a07227b3c6530d553d9636c86eb0c793d8e1be8a429ec31b6c376863c9ebf0ac41824f5d8afe15bc7adc09108b13d661ce8d109eaf022c0c74f5586b2064a7a9c5f30b0e176c3044d1182c206a2654c099013a175a640c1e103e100a60148033005a3202014cd11005232a27a8c045018d) (q (ReplayFast.packedGroup 6 0x6b62fc81ac902b17dc40a48118bee204240cc5f7103112e62fa84b8896f17d425b44b18bea12c225ac5f5096907b60f081ec917b234c45e489991a62262460c90d118121e6486887890b3243442c48c5921a238a450c8f31141210e47988428acf240c2b348c39206240245fc913117d227e489889e8b7724642dd48639232218a43ec87d11bd223e43e888e9067231c419487591d221d2424c8e91091187e485861e9053242c414461f91ae187a460c8d90c3d16ee46185ba917f23142dd4567917e159a45ec8c10acd20ae45e8566801320ac00451118fda066c88846058be618128dcc161035317e40d446078be6181a8dbc01d0581422e2ca85ed211546d60b281c2902f17dc40b4f598bf23d622a5c5ef0a9540ee2ff903aa15317ec85451578b4a455a8bac5a322e94076300901ca0c70d4483150318bfe40c27eec0391fb921ee0f2887a9fff079c7ff5003869e400a80cc1e720313ed60f38fb4941b19845064fc183d23f02473c2ed11cd11760f2845ca36719e47d24fa183ce3e82457c5fd115d3dd60f48f748e47079c391420383c6080a203c3e7080d10361f3840c8ed714d43b541438a6e050a106c1e5041908ce0f382328c3717ec30d46198bf6186230bc5fb0c2d18562fd86148aa714c42a9454d8a6215322a8c5310aa111b61f5846c88130f9c204440b87ce102a264c5fd099118762fd861c88430fa4210423b83ce08ea11ac1e7046908de0f38236899717f426544c78bfa131a266c5fd0999133e2fe84ce904f17fc413481f8bfe207a411c5ff10450b060f482c0858707a416142bf83d20afa15dc1e905750af60f482bc9ee305a47b841c78c02071a0e0c6010381070e30081c2838b18040e248218bfe2082412c5ff1049464e2cd9192a3631fbc8105103877a440a849c7b7212508e60f382389f87079c7e14f798b363de27b4c6011ed146be0b1818ea1631f743ed91230f5e42c281cc7f70fea1c4481c90730fb5072630081c8a35b105c2c251ab87de10d28d4c4150a0e116a8d3c6c71c69469623184a0a3471a8c3ec51a1a0c2009a870d0e10f9541961e090648a9714c43c8854aa0771eec81d519f8f221e04836519d8fde40528cdc6d321bd203636f8793101946662fe84150b0941863009060a32f0fb422a51958a7630aa8c9c5fb0bd2143c30b48a391a6228a8c8c889122942ce2fd90b2a093412444f518f8f620d743ee87e10efe40e28c6c0e101ca009a8c5c08d08a918262f98608a313073c0c8518791fe1f1a880c34302ae44028c2c4f30e89460e3c487dca04b40941eb5181828a06428bfc7f30fe218f28bec501093545ee2e285d5101522564818894a2ef1b7c8bb51798fde4162865c5eb219545de369863ca2eb05940e5808d031d45ce1cd83d6a2e317ac86d516f8bfe207c3a58808a2db1e0c3c9906ca2d71fb41cc91698f9e23f448bc9190bee245c40951678bf640c28b2c919122e456a8b1c8c91232245c8aec7ed22b945863728804a2bf1ed43c483450fb945761d790518bee41428adc7ed214d410682091598ab2155c7b551578f6a45561a887e0a2a70d743ed50cb8bf6074c86551518bfe1c5440f88230f7a0f0a8a7c58f0fda0ec482050918c0210542839090a29b1b1440450c78b32431a80ac601078240528a5c6010e2a03a440f857f217145264538890a21b1fb42fb910ca25b02fc013453f8a5e14fa425d12d109543d62fc90f4a28f1bfc7be5145882610da8a1c7471202240c477514183b23eaa89fc8fd0f9d41d62cb9074a27b078c17c513b8f621f7289cc3ef086544de3c390d2a18f1e548634fbd83ce3ef289ac6510c79153e29885ef0a9d34462fc83b71a2144ce29781450a81426e20a909aa2631154897c581031d22e66e2817f1d75222646988b8908b222442248a79232229a894c5f70f4e44a2893d1270e8944b648c88ea9f97079c7e5512b8bd643be2fd81cf21dd44a63818745102e449e82d88eaa0eb14c483a508b8a62422a80dc531203523c647988f0a05f15c481751258be21b9440151238f661a2c3ec51218be2200a2a5c3fd0a9544761ae8789100a44743ee50758f0e41d288fc28f1b0d431e29885ef218d44660b28601039607040ca819101c2446288ec6df0da6428a88dc5f1101144660a690e690cf222443351178a0a3df2432c8f310c9445629890c6a2271fb4888c3b11ed717dc7b5510fa1d21f2a0acc15902a2009a886c3af1025442e2f7880aa2131db4402510788c6175a882c5d3094543360a78026a057163c7a9877520550c9e2f985df0fce4332192c3250b060c9a85bd0b70f8d3dae7b581a8a2071ef486b510182d243fe2cc8190a1af17fc86b50fd86920f7a87dc52f0ee2150287cc6830e8943de231852ca1eb06a4813d02707ad43ce2fd90eea1e3130407a50ef8b3e1862832c5c50b7a4192876c08d1f2143ae2fd90caa1d33e3447f50e7810601dc01350e58eea1f2a43bc91310ed438e29783ef0a7921b648c886ca1c3416c47e48bb923222ec2b350df8f6e1eec31e50dd8b72414a2a7c5990a9d436e2fd851b0b361852443c889110d436648f88ad91e622b286bc7ef104143563ca90d38bde201a850c5f9076e4282868c35503193d7e3d483351ebd433e1aa83e2a19b204c82e8608a197148430d50c9874e387a863c1570a9d43162c890c38d06) (ReplayFast.packedGroup 6 0x28f29aac88f10c14d4e766853b1b894d4638c87170c794d3e8469081100605549a6c65b08154cde40f88210dfe0e4499b84b6a697009c9a4c19f01d607029a3c6830b221e9c2fb846108261c0425888ab115a4c8448f85b110214d162108584a40f05849035343921e1ff29a0c0d7249d48b629e922d09094cfe2f08f87245a14f299ec53d21d343a43e3533b8fd216ea939c8ab123a49ca990c8c3112a159c3e7843702ba0cc4990533986b2065299bc8b110aa06aa45ec8bd120d4cd60b090b50f5a159c48e52c9a592069a999c1a710a21c1445684b6a66318b43cd532f8cbe101a996c0d51b0d4cae483907f0c114ca63b0879aa64f035c6af5325812e0312991c3350f954c860358194a63f1054263531da2fe200a98dc07d02ce063a98cc5ed211e15343b683ed23a94c5e2da8482a62b230c44a91d4a62741fc305531180fa059c96b519b8dbe466a987c4610b754c362b78583031d4c2e37285190eb54c260248408a60f160c0c853058092197c206530381ae06aa980c41323954bfe2d286a525fb0d943f052fb8bb6161c27383ef244d4be60738026a5ef1a941b287daa46348c42a052f5881a196c25052f380c20832978c0d909654bbe94a880aa5db13fc7bb52eb8f621f82974d0690c0d4b9e1b292e581160632971c7ef25c31ec440f52df80d60cc40c652dd8116065296dc7ad24394b6634f863ca16f225446190b6a5af16941b281928f47104c3d152d58d4e147c22b822d009a4b4e3318fd6a5a30bdc7dc82fea59f160c0ca52cd915a233a965c16503294b262b184b2a58f13548e552c59eca202a961c7050e794b061d4819b23714afe3d782bca57b1a043e352bb8b6e069a95cc3ed0a7d4ade35886f6a15b164c85652b58b36146c30e52b387da1db4840527d8b2a17bc372851120360fdc93e52b18782070a957c6a50fb54ab62e8880a88ff0fb423f52ab915a247c40b52a98cda1c7a825c3ef0bc2412c29f52a781ae23ca952d10f0a814a8e024840aa54314f48c8d1910ff949ae935891ea53f12c486c8810a53b160c0e1529b8d4a454a94cc4830b6a1ff294bc3411c354a562e884a2a52708243df867ea5231ef41e08826a51f1aa434f840aa40f066c90352818f4e4a02946c821103e0e4437f81ad096a4a2e4568850a0fb017c83e5289a2fe175a943c495019144ce3b69132a50b1f9c40852838aca1f2a940c701102149fe2f58614a4fb126c24f8467008a031293dc8a720b649ca93ccf6524ef119424d52758f720adc3b55273896249c62da8810a4df16e440950dd9426416c688d0dd1a2149b631e88db88d21c3c26348c5918a236a935c8ad096949a63f392678f4e2042932c0d5077206b40cb8812905714bc22d845708220fb44158f8d0a7905b63168798828705b40a1526381423ef2829c3b7248a414a930c6c50e85497e3f6925d8f4e204a92dc70b102d130e7ca84c308d9496620a84c89b3b03646ce5257a24645fc403525587de48e2929c467093949463d38326a49f104c25948c18d0a230446d524d8086102285bc7710d0642da925c2a30225492604786a7026a04cc22b8049248f025c0664f8582e63e12922c9212487214c0d65241a2fe416291fc59d0c2948f650988c90c1148ee3f387fca473176c3b88f531f1f3e3c29e5235811e48d291bd05d0c1148d62d086a9235148ce29f92319f1a232c304522fa1b212c2916c8a1116d48ae2ed877523f548a625b90d91029489e29f8f8d244b232c303522389621cf4417c82f11e94126219904908f948860b58026a43f1e9c90ec7e71025486e1e281c6a4331b1c3a152178dfe12da8e4c5a10d52472422c52158d021f7a0a1c2b50285484e32f840aa42343a429e520f88c6131a906c413096d482e2f5861a8f471c1425b479d8f4618943ce52098b3a1872903c7ed07523daa7dfcc811f7e0ab2902c4610965480e2db84b2a40303440d351ff8c8e32028fec5db0ee247ee3038f8f0a8147e60b58142a3ef19e410651f581a212ca8f9c55323e33f2417f51ef8d8a20121b7c36f0b7547b63f78822a3d71c0c40b51e98f7a20828f3c59b0c29479632a840aa3c716548464fcd840e3f328f0c09b019947568ea87c6a3bf179c2c98614a3bb1b1c39e51db8d0610e28ecc04f0cc6080a8ebd0290c1947562b08432a3a71a0c3e851d19426232430651cf8e2a47363f7881ea33f467c40f51cb88c212c28e4c57f0fbd471e2bf87e0a38b013420551c388c613228e0c703076a205a8dfc3f7231d46f62f48614a3771c04258518f8d52115a8a8c7e72181453e32a8406a29707f40fd8fd6a1731ed43ef50af882a114a7dbc5971f6d42b62f38618a13f1db43fe509b807e010c2a6504782e6017602e8584a023100c8404fef8e0a1d0a7dbc5e70c293e6e3b686c50ff93e160b68026913b11f425888a711393e0e3588fb69edb16948c74919a2964542489c171215d24362f9909e91a317cc468490b8c023e6a481c19b229d24062ed904691e70ec47b648e98a0a426a471c5fd2171237e2f990ac83e3193c0f848d98c823fba46bc1e72021234e2cc8f82918f073c7c241ab8bf206aa306c5f30c190fc61f283f087e70f941f943f587ca0fd20f7c1e103dd07ce0f081f2896717d425945418a5e150229ec52f0a79182e2f9860a902717dc40941af8bf206ba0d3c5f9034d))) (q (ReplayFast.packedGroup 6 0x17bc2f88fd6a9d7108c35554e98cb6197c402522589ce489268bcd171c96094c6974d178492093468b54e785fe539609e82c29a27344c12282531c7d344e68e82431a25538e2c784ed27e1538601080130199537ea4388509c8739fc1218e42a9bb0d4c1ee54db86d63a32a18c6bd286153664df94d9135e13b44d354d989e6139c4dc49bf939226b426e89bea3f7161c8fd54d7908a2352a6ac1cd03854f2e2c393caa9a707341af83dea9a313f430a54cf83b6459aa66c35f07b9283e2f78791141e4202a65ce4b1a2e0944732437586ea37fa9f7d3ef0f9d532635e8234a98f021ca62c07d004d530e00e815aa98332a4a3480c4a97f01140ad54bd8022004c86f52f38cf24bcaa5dc58f0c1152e68b28608a33f1fbc2f7919ea96f12d4a5ac5a90c0d52ce41188250f764252a58c6a727bd52be2ee8606a95b0efc7cc54ab8bba13b430354a98b5e159aa53c0ed01d6009aa52c0492941528e0818d64a943025c063549f8136031aa4ec1e503c6089aa4dc68127255266025804f0a99525e31786350e3d5256311871ea92708343dd8679104d517e27f945ea92305843d4858f076e45949f58608a2cb459446453a7a74e1822a47c58f2735467e404919f100d5236288948b8dca1d6aa44ced7024e34ba8ebc58f09e6475c861548791e21d0a9fcd3f9119552162ef8606a9072144456884f0bf2035c20985670b5e12caa40c5b5096151fe3b186590f3551f67b08808a8f7147c353845aa8f345fc99454778016031aa3ac67b041951ce3f785d69ed33da40b781c91216174c20e84c882df16040b784c928e311ac013501b8b2a406aa37c6b508d951b62ca845aa8d708dc35e86b70ead51a602280490a9948be385841308c248bc40c54678d063d227ccd44b1f31467e3f7919b233d463611b8fc31fbd3e668c6944b038e07140b78f98a8cb1c2c7925463a1be20929fac04727e9518604b80f2a8bf1c542318759098e1a3c34d857f26f14c5e3fe80ad262d51760478132a8b71a1c43ec87d10c148961f785db1f0e227c91254598d4e1d62a2bc7ed27ed51562e8849aa8a7028439153938ae2160422c51b9a72646e2a28c41d01ce1322a27c6330f3d504e0479412a89b1eb4193544b833a05ac0e152318bb648c2a24d35507e147e60ce91f8a88f0af43b48763100d50761d48161283a066c4388853035d51162f894438de22022924c51f249151060ce85d6a87f1304294543d8f3e1984a1a543b807a031aa1cc4d5286f118425a543584ca50ce1369431813608eaa17c6e71011507ea0e941f258150b63808816a44305bc91051bb89d2118420991baa84717a4a11542b8f521e9c53a529da53a18642b78571213122f645e87cea853166c28e845aa53b17142e183bf253a509e1df8820a84b1dc488753e78bd24f9aa11c5170c353cce1f787711e65443e887853ca83b0584a0e54218c661bdaa0fc85310e148b62f083ef245950761d48f5e9ac7040c6b1541b8fee209aa0cc2331a1d505e7e28838a82b098c7da826ca8271a9c28f8456a8231b9c1364d0f9a1e092412182531a35343ea088d0f048a38eaa08c23f049a3432a07c62d0f3d5036025940b8cc2080aa04c7031e49501e3419128a80b1b9c1325403809a3f5aa00c5ab0c114ffe40b844fa0ba181a220c44f088216129fec6710cde16129fdc5db0a814fe644f8482a763194c9d84df183de216c1c74de59bca37c29fbd3cf0c0d37961688de4a7eb197413082029c2718042ff83cc9be337c470953f387de14fa4fec77513f9363e06a8d8ea1c31f9c8708812a7e31f2c9f7d0290c0d4cfe1f7933e9be30b346f84de585c237929f6c5090c354fae2d685ab1ed54fa62c587710bc64a929f3c5150c354f962cd8618a7c710bc71150a58f5a429448e53e199ca32240848d58a7bf1054282845aa7bb13e430553db81220d340b48f90a7b34e8c22953d78f2620129eac6e525d94dee0b0937aa7a7206437f8752a7a30d2c3da9042a79f245c46453cd8d161f6a9e5d06927314f262f886e509354f1e96684b6a78b1dc43e553c39192416c88653c18b421a8c22950398f62208481c8824a77f19cc10653bd922221329ddc7a72773035447953b78b3a40ce1a59032a2271eb488943d98bd616741ec5163a2c63d4a9dac047018942ae15190aaa767028401353b18ca2201247dc6b711f54ebe2e08614a75b0eec1ee53ab813608da9d4cf53274f437446453a589fe132a9d1c0431fad4e861f585d6a73b0eec9ce539f877a4e761a383dca7374ddc3045079877241e29ccc5db0c0d4e5e38a84c6a72b284c46488dea72741a47a953918f4e23ca1ecc7ef0f6246c440f83d922761f8440487850efa19b49b1538fa2ba292a9c6c69f0fb54e2e15180d502254e261de83dca70f0efc1ee53818f6a44ec1de9380a70b19b484a50a78fce429a9c1c58303914e063f088210f1a1a4c84a537f9042209489d87e10fee1fd49bec66d0ca618f29bdc3b320f14de684a881ea6ef0ea49bac19b1192284c8dc537383364dc61d681aaa6df21c443788531a232474688536d83360ec43f69040a6d7011c10153698f4e1f2a9b3c6950d4218f29b2c65926c71ac431e43f98d420fe42295361a0b645429afc7e70f4e1ff43e3872910214d7644583f0a577035c95d84b4a6b71aa43f05359877a425441053578d8e) (q (ReplayFast.packedGroup 6 0x2dd2570c253049a2f7a0f9c03303e52b662fd86010116077a569c591244925fe2be856b032521a6037885b9066217a42bc62b0ded20a65658a3115822b3ca488a728c3f29ac1d58aba856700cc04a81f3974a07ca148cad907de2b4a146c0d71721050e2ff83a7075e0e5458840d3829a050a036c5c90b7a50ba01bc28d052200dc055823d058a07d4136835304c6216c4348bb300da0a0463940af80aa01ba036cbeb2a82217c419883b10ae00cc614828f17e202bc5af80fd00aa01b2057cc29012a00cc0f085fd0bfe180410c8c210c8e199c05780d501b2034c7098ae712fe0c6c383882918220acc30f4869aa7e02845d18222851b0a4401b80ab03ea09b41a9826307b6216c14680a110d12b7e1ab918295bb1eb490348698bfa1804a9f8223023a55121b7c4230a450a4614881f5006e02ac2fe860104da098c4348b9706b20dbc42d808b00360084012822301f23e8c1464869979617fc30083c91f6a2f3c13e8b9086df1adc0f48b9706b2022c111822d0ca219cc31e82b71fe608ea146c28d06dd216eaac954904490a3642d827f0519216e5ac8c1486df2eb461f827d18510ab6a80881485232e240fa8037047a0b142fe85ff0bf62f5c5cb80fb10b62cd45958c2f17d6550442c8869055a1c9c380829086db0db41b7485b971217fc2fe885b165e00dc0fa8bd7172e03ec11e82c5185e2facaa0885910d20ab439387050521216e56e8bc7171207d401b823d058a2fac1c7885b2a812b7601b80ab03ea2f5c5cb826d0d8a2e242fe85790bfe17ec300856b15c62b6c56b8adf15c250443788add15aa1c0427085dd08c2182c46488cb119e229c44f88f1237611f439e8ad307da1a04047845895bf1f9c2ef8adf119624443fe876d06b20be256fc60b0c12544c7a984d109aa163c5698ad915aa2b7c04791be978f177c9b64b9986b24b725c4cb9917122efe1ca8c4297330d0c5cc4ba5a82e02ba5ccc57b0afa2e741944b978bf618040ef4b898bfe18041e54b7997960f545e64b6f8bb64db25b2c0df03552d8e1cb87ed0bbe41025adc3c906512d66140827b174a54fc5f94b578846102c311823a8c7f0eb41d78ae285231c846394037985e18fc01b81f5052201ac5ab95492aa2089a5abc63f18e50a4613282630bfa18045ab809701f203d40308119178e09bc5e440378c7e30bc0fa85fd0c0200dc132826316ae025c14880f916b601841378b5896af17f42ff8b571f662d8c5cc826f172d2d8e139954696af301c1398bac852317f4300829095cb03ec07a40378c7e30bc01b825f17122d5c2fe85ff0c023ecc5bc827916de02845b140378c7e30bcaab81f5047a0b142fe85fb04da026c01b885910d250c45b28c6717462eb413c827d17f230fc5df8ae50e4e1cdc39c8c5d18a21144092852a95cb09e45fc85fd0c020ab406a80d904321d4c5724bbf8bfe18041e783d507960c4461b4ba38bfa18045b1c05901f121ae2fe85ff0e4118fe6179557177e18fc435403783c207c40f681ef1fe200dc323864916c518fe12f82c50c7e08f42fe860104f60a0413f8ba3176603d407d811b17da0ab25d1c5ff0c020f3c6018b97174a0f541e583111745300e2fe860101ea0464a9f8bc697db1ccc3968c4c90d730bc4358bbe976f191c398866728b607ba435c5fd0c0209d413d828117da2e64030809701f1193607d80c68c7f078411e886b1f8a07c40f681ef005a00dc31f86470c9a19245b1825f04ea300c5db8c09092e1524a014b6396c631625dfcc2f03ea098c13d828116f254fc5b74b9d8bfe18041e44291822e03d2146c28d17e254fc1488b9c96c72d8c5df8c6b188a1524a8b555b86860652aacc5fd0bfe1d24390555783ea2faaaaac7272a3d554e36e863caa9317f42ff86bd2a9155462fe85ff0d7a19b4392554f8c1618342d48555096555363f087dd0d1641caa7bc3450f1e53da9ccc5872731552e3d68587064d552633c8724aa8f09e45f6554580b203c2aa1c7270e41550601981ecaa7f17f430080a100c203e2a9ec3ad03364742445c5a50fc102c601a83f1111602c2a9dc02d1901019e0338061099154e632495352a6f239436850978d6219e43a59096aa6b00cc64055339f92102c021822caa63167c854c1d92151474606b84e323a206aaa97c70b102954b620984db096554ae38284e1096954a62cf81db0321549e2c1881f104219e4190820caa4b1d8c15f5521807a045ca504b4faa422cf426d8b4e967313b459c552389ae137459d4b3989c213cc59c552189aa139c5a1551f8d621bcaa8ec5970bde1e1c840551b8e26106c26346e18bda118c27f86e12a33100c24d4f8b81d63e2a944c5f12511545e226865500861032a7bc5a502ae423ca7b8550a45b162491655158ca219643ec55138b1a136c30355118276027c013550f8b1a5212a86c58d0c19238632088e0a4f7163420984db0e16183493d88c8aa1715542b1860720d206a2a84c171077607440e355078b221a0c98a550589c21c04a8088110aae15843039503a59a12c2a80c91f124222b483f84b129ff155430354fd8b32020c0aa818ea9f7163427993f6a86750cc11a54f98d3e1f7aa7bc7b502d21f7c0c98e3380861954226840a9c5b1adc32e825d0ded38367198e0d0e6e38b2a7ac25b008e0332a79c9650d06253aa78c23b04c553be47888cea9db) (ReplayFast.packedGroup 6 0x1ea499155b987de3caa7c7c4e707de3e3c303479b8cc21e6aa0dc6592a3e506c37951f3a3e64232adbc659286947ce2ca91f2ab6b016c10653179222227c2f286cd262d56ce27794aea89f188ca2755b183c60bda815c7a9066a40aaad7c7750a8156b6340845aab570ec4a2b55a98b7206aaad3d09b031d56963419320ab471c14acf882f0e85568627887052b3e20bc5d6559f8e0a50daacec00b001a03baacdc59b0a06413aaccc0d50742409c0d6559788c2035c0d39595a51612ca8a1d1430f9d43d60cd839721e9245e3d383a507ae43d443f85b9122d40961cc90252a51564e509905b035616e492e48a389e202b436584850e8e228c47a510fa21e564c19a86831619564e2c885e107de1dd499e556188265582ac8c68f0d364252598ce4704863a12588c7a90f4e2c4257fcaff0ee61dc457b4aff95fe1dd45984c579846315c3988c64ab1f0fa42998584ab1b1b2c3a1558ba422135454555898bba1812ac3c5ff0a6217bc3f78ca8ab0b02dc05e8026a35f16640a791aea297452c116521189a6139c5544d2d8b16484267bcd2d0a7633da983c56f260d560e0b38068ab0307a40f2832aa25f15b4897557f883201a2abec45b08aa55ee32a8fd6aaf3168c048818ea1cb162c87255778a5e178445f557592ae25640134945928e25140134075a86e20bc3a2407382ae5592000c073000201d2aadc1692ab51f263e485570fa155ce82d9528aae31e9cab7c7012adb205c86c9436a42348443e8533b83364ceaab5c169011655a61a68194aacf162c3b8853d0fa2526e1f6949a9767162c5d9556586b24b924bcc2ff05ee1d8c161497792ee25e4013556382ce01fc0c7510f8b2217841f78775221d49662839258aac31e9c3f6955f8e024a7a911c6c70d0613a42308413244555762cd85030c2d55662f283ef2849555e1cc839314e9517628f945caaa3142c30b856d0ae213242e981c0aa7317849f9425784ae54e292ac58d24a9430e2c690c2a0a70584829522b8b1e48aa825c5892095474e2c691d2979b0d4c5e64b4f96722d3aa91c4e12a4547063d691c0a3f7176c8fd52398b0e48e296cc5ff25b12e4632f8b90aa931f9c82b54d18bd25342a6ac16529a9549e03295269f1711ac7c554f5813653d2aa3c0a104654ac62ce913a91d305c495841f18bfe23a20f0c1e103e155162c385db244d2e662c98b98a99f167ca67529d83aa4a72a06c2f5281954fe2f5923e8a9716542a555298fda54161cc925ca9c70d240b4952887b30f6481f54718e02520440a545b899a132c20e9470a863181427988cf11e21d1aa0bc1db21594fe63dd87b7212a41b44114fe98a623fa29e5c4db082612c29e4ca130bf21fa4826819b0aba16ea261c5d70146130a9e0c1690122234a44ec46111394dfe0e58165032a4184873530388c254b296cc53307d21694916c7b10b09420e3f695049c030e541d3899287a7420c1e883d31c0126ee2678522931f1e24402498b9316263c4dd86cb139d26363d694fa9317262c36386cd1319262e4dc86c91315489648d89110ff948662c985e7210131be1f5863507d218bc2858c6ea40f0f9c1f585e90a2e126a8fec3e707d2166c28e918aa37f0d8c3d8888aa377144c5ff519187ce18e431385990a9a42040ab879a97671dc45d950af86c6169489d4ff18fce177c2c787a727ed3ece0488c429e6b3cd4767872d1e6d3e8e3d3945698df1c742634c6b8e3a133a62ec5d5101131662ee94e2988b147c5ff4c4387ce0fa42d18458987f0ec461ec813186f15940d44c298a32300a612c1eb04aa344a60ac4eb245930462d183e707d21a9c7ad4c098bfe14cc1f48bdb8f7a2f6a603c3b1260526d627f8c02935313445f88c03136a135427389a8936b26d426d89a698070f9c1f593c89803177426a846127f24e625ffc3e707d202342d1845497f314345f9c3eb07d24e5a5f8c3e707d24f025f6c5a522bd2f460cd8bd097cb165c2a64bdf8b4a14cc1f487b517b705a42c24bd786c641aa5e8d3cb03512f3e0b8832c979b07d411649bd8f1216941ae913a936726f44d983ef138d2f2e0fa82f89793038c23584c8977f547c37986b3103d2ece2f191910a812eb62789218974714148574b998bce15325c8c54908192e0e34992d896e719b435c863c96bf16743d8937e95db1b243a14aeb8b3e40c2574c0df01aa27da571c58f23f92b860b081a693f317f42fd89f915c22bb426f8aea95c3138c27a8ae893f317f42fd89f913ee136c4f94ad990aa248c92d497f92fe08fc1248bda92ff2f7c1218bfe881f012432d840e828700dc59a8a3902862b844bf8bdf048609545ff8239184925fe01b8b351472050c570897f047e093c5ed823917c925fe01b8b35049228e22bdcbeb049230ba0a1c35916e6050c56c897e828700dc59a8a3905d6050c5cc8b9d046e2b8c35b8b5e828700dc59a8a390af615f45c88b9d0652050c5c18c009733026c46b8b5e96e700dc59a8a3917962dcc11f824f179208e45e84b91806e2cd451c8b9d15c715ec2be832902862b8c60a4b73979609345b94b83848a2e0a5c4c06b02292df6005800d01f12dd62be856b17312d7e5c7825918dd2d6648683d6966b0f3c2ff860107922efa597c1e7046e18d40134b2b80220332571c24f047e2b8a573c09b04652b8e61e823918012b865708b7d0492)))) (q (q (ReplayFast.packedGroup 6 0x54c0a689711572176c7a993db1192232c54a8a131f1a4fcc0d58aa301a2037c06a8aaf13d601e40458501017204b250ad6bb06fe0e5c0cd8343220240dc0c685a300d6559450a8f531192284c0d580d513d528561cb819b1692285406a829f09ea28660d58a1902255bbe03b958502615bb640783a51c3e0f3c0d183c8add7146424f52838eda4a0ab74c58f2d9a23544439661919221b45099660adcf0a7c08956e5872e0f0c70f56e388c614042504b598b1e0cdc1ce816116b15ae62cf96b89a5b0fb46965037868640da603c19b180d5b1e38296c688db32a423656e1951a134c55356dfa8d2031a028c3ff213651a4a4c80508c27184c38a85090b82170c263857f103d5b762699300adb7163cb6650fb8bc643eab6cc4dd0e895b5e060813496b30a845ac56d189fa185a438c7a902c20c14438907f10a65b42b6ac09702695b4eb3488fd120e284c83f96d19eb25b3e2d6860888071e742e885c32652100c32c849aad9b177c30455038b6a104c26d9502ad97163c9f856c98eea1f22b63c745105e12da941c55925055b1625e8584ad870dfc52f500d8a9a403484656618f520cdcb3056c1874206aab5fc51f0eb55af6341859111861f442b090c4ad770dfc1bd8a5ead73148430e56b389d25acab5bc3ed08ad59861ce81612cc1481626a9204ad6b0fbcb5756a9874a5aa2887cb0d15f62c743d4910e976705145d956b38bc20fbc34191d4acf31184b3c56b186b258c2b57c58b0bc214f2b56cd2f198e03f46c356ab812252c2b54c7a7122e15647d851ad8f7e46b2b41c0d708c25a0ab53c5350f721612af8c25b2be15a9684d8192ad47196c20351d58b224752b50c169069a064ab4fc7ef2d3b0f0c410569b882a141cabe569982d202441a68f92ad2f0d3497256958f261e0c31e56938b2217841f7853d0f8a10cab48c3ef1e095a3e81d86aa9ef71e9c2fc819b07621fb4479925d01a2246c7bd845f117d4cf62c5933cac6b1e9c1d887ed2c6a497448e88c305b21f1ab46c8a108f95a2e34096898eda1f1ab43c4e92271409e0cd8397204e06aab42c59b0a061852b3acfc92cea102ab41c1ad251659e28eac53d116e3e3444b88ff23a93ec67d887caad031b04236567f89b23e1ab3ec29f0221566614f833702c25662acbc3a5243d157606b84610bca17e40cd83970fd206acacb884d0aba22fab3dc7712c0159e626c84b2a68313ac2309340a00b164c80256778b36105428184549ff30fa47fc56758cb6099294cc89f12224a62452c845114959ce27882a32b4559568bf9654a7b3140c20a859b27b2566a959c83710611f4646188950fa24acc21956718d0208a27bfc6ff1efd184e38a850927da184c30a55978bf2565ab37d06d103d59b63de881eab2f118406b84d92b2e069c2ad88bf109959ae3b69218828f1a9c3aa4009801221240a356698f520cdc3e556678ca21aaab11c34103ea588ab32c4612aed01e603c8026acc70ee490f5661835a0c1c13c83d6acbf1e44376880a9efb141c7be565d8d0613a43a2565b8fde50bab2cc4d701be567a03ccf85040e01e4073841d00d1595e26b80df035e4a2cacf56559012201c3c08f60aca7023c22d565188c2229c2dd855b239557a638a95e8a6631884998564f85be394ab26c5cb099d592e106841b0cf2133ab24c6790455583e310960eac8f18bc31c87c12b1d5916313862f0d55590e9fe86aa90f7088c43d822c98d718bc1f4863507d631aab20c58b254958fe19683250f720b02b1ec35f07c5228e15488a2a5a7013c969563b8812101c7e480430caa08b2b1cc74b103d58dea748406ac6b1e9c3f683b122d14dbe9b783b7060958ce0688f7cac6307d417f54e7a9ce0be2b17c09701dd58b609e82c0ac571efc3dc8f60ac331a0cb0c56298b2640149098b98ac4f416c8e04f098e5a3c22b12c0a70475508631294209ccb0924732562380f258861038222ac3f078c0f38262890b08b49b3961a890312042d48484ac3b0b3c77751f38f2a47ca751c2cf1d45586e11682230ce63d9ab0cc2a32251585e0fa826ca3cb11148f2561581fe069a174c13d05d20afa87dc58b21f52ece3f48bb29e233ad478887331e0d584e32d86b50de5584635b86f2ac1f18ac379560d8d6e08eaa51cca529463842aefc5710ade0cacac095deac1710640408458ac13035c25956018fce58028f4c3bd23d1581e31186330f31581618d82c29e1b3ad478687311e2156d611295b504590c7e0248fd6863b0c7c18e8584ac0738dc70887311c614d0e3de8824a6771fa499d9342ac03489490f55ff8ad6175a9ded3bd0ff91e6e3b1879aabfb189431986f2a67717e499d4b458b1616445a255fb88c213543859501102d57e638580d9286d57de20c845aabeb1354a5752d5811e4b52af9c65d040557c604d80c8abdf038c97c55ed9f9a009aaf5c7711b5957a628684caabcf284c9bd4d11909e3442720ce8704923902af2c41d099d578e3f78808abc309943f994329fd317f420a8fe8abbf081c01355dd84623a1aaedc2df1cc1576606c8d9eabaf163c2ee87751f1d57563928758aba70ebc9fb55d183fe09b2ae7c6d70c7957361d8925eab970ef41ef55c99d32091c7a055c7847e37faae2c35307b5570e38a87ef103e466c40455c18d9a02b424155bf8fce4fdaadec65b280556ee20a8bc8a647) (q (ReplayFast.packedGroup 6 0x5340c7540380e655642fc971b0a5e162ca018a8114f229fc53b85e109da02342d194af2ab6232446588cd14c6229c7c688c302c21ea445d84112c665c72b8fc70114f558ce2d1808d0b1658cab8ed55900e602342d1955b14c61ea453c90c70f9e0cc447c969b2e2958ce34084592aca0fb40a2853ea80701ccaac971b0b16431ca018a870f4e29e453f8a77011a168c28f955b14c60584b1988fd11925c74a5793df8d0213549ef8a7aac670ee43d38a1320b6205c92e86ff0e1616e453d9633035d5c763e783312295500e03995590346431cb8e856f0afe29dc046851f08b61154986869928055c76b4f8169068643b453b571ba18e29f28b6c7ef086645b440f57198de20304b0b51478a0e451a48cc7ef12315c5e65480cca217023c88552798be2144c047908b07ee1e0422b869524f24d9a846c5671199154e84685530b2a3f22b8ad65914f54fe69fc8820adf30a74b7c571388c65142b88c4f309da2c52596c4db16595c3e32d8fd6ae1b37fc1238e34ae17556403990eb15015c262cc931b0a9a101401357078096056ab81d5671c355bee32481ee9ecf40ecb338f6710054be697c84c8adef2d2403c4b91809a2e42b72c37b14b55b5e442907f2a195ae653583ef14cd56b6279860caab3559caac55738ada1322ab3c3d51c21286647e8a19120d55660d18e1b069a5b92a2ed573119150a60b483c6a30b1a0c8c253e98a9a484c846532b8f4e45a43e785ab265545a63d39168a5e717c406086f12dc54b1693a92c4a5bf037cab840f981f24b7a900c58f24014b7e28f94130d4e04d4207875aa0fb0cdc19c8a4c80a3168c0aa805081f3147c29885ff0b460234a2e93e929625bcc83e958701f1480643f88851433416c83f8a1886db07a40f2832e860b0db418251f39ea629028f1d4ef0e8943ae2f590eaa3a70d0497951c38f8a1d1a8cbc3390b1e0e74b6982d110e144c69a88826a24b53a47eb510f86222082885c5132dad42de2f791e29f5b1e548854cd58bde47ca5d9c37b14a12b8e1d0907088671fbc892442988663eb486240738ef601cc542442580d605140c64073885254c4039858b0ee2178c3bd91c3084a2a045d98a7709e6181457188cd028a230c85b92df23a52ece2c587710bc617e4289808d0b464f6c53181610f5244c441583310d0243b499e8581232d10962149531238601cc3bd8519176629dc2128a4f011604d4060838d1471109628c894b12921dc42f185f919aa298c0b087a9084a1a0404583592aca04d4099822b11f2053405c8061004d10962c5852f0f8e4cf447e8907117641fc212860699ab480428c858b0ee2178c66a884d11fe232c3e3951314f6118c8875201868614644a58681011623e4ab2956b026a08b40a680b905d6577a887c565221e1e9caf48a86a21f066c9004cd58fd2178c7c689110a7a1ff41f686c5070a5bda5d9c4290a321dec039808d0b462ecc531955b2df52ece2d1858b0ee2178c2fc970280e701ccb834b538b3255aa586c6e904d92bfe1dc81aa88531dec53c956715fe1dec2fc85e52d725c2cb84852f0ee2162c5a9970d2d660fbc586910f0a7a05843d488b32ab24cf445d8331082610a4213808b11f22cb4204850b19a92d4e3b8859f0bca14740468b53161a1b1c5d9912f2b5a34b6897818d08aa0cc46964b53811a14742c5852f0b3e17e40b087a9105650a43408b52ae1b1dec53b570b95fe167cab55709aace5c1e3bd8a7cad735ae457f5429811a1f2c3e383310d0243b42c09428ae0b104c2698434aacf42b457fcaff23852d4e99e88fd07da22ec208845495ff1dec53c807315fe1dec2ef858f14fa2d4c540808d0b4613b43038ae3119623340a28f8d1186063c0c683312acd2bfe039877b15fe29e42ef858f0bf229f45a98a630ee2147c04685a32e0705843d486a710552bfe039877b14f21dec3e197030f3a2bfc71c57038ef605a41a190ed16a55c068d78026adff196c32c9080adfb1dcc99140738ef601ccb7dc383149d5be620980df2d8d069e4588855034d4cce26e841301be4ccab7bc49f018228e29f4c57f0ade1a9cb2951c38ef629fa70ac50123850dd61ba8e14a4ab135406f943688ff118423f4b5394fa495453b4b478c561bd259fcb3f09e6136c5a94b3f968e138459f51318b46177c2c793e9284a5b2c0a283ed09a244c2b7ac91d11861f1ab79c08b02695bc63d496caa1f7487c45a90faa297023c353914b2825402e031900aaddb0cfc1f156b7ad6e14fa9f9c059004d4f162c593c4a5eb1dc4b5952978a3204d287acadd14e5385e7a98ab88ef75bb43bd4bd595722a541f78aa29433500492e477b8ef60dfcb5d93f306b20e5c1e781a30786385a50ad2f509391dee1bf8acf142a0e5c0cd877b06fe5aec59a87bd0b3e05a4aad806b07aa4f6c045807d17aa2b1c54a89eb01aa13dc50c4bd58b3e43cc5ea861d0b861614284881f0e22108250ad2972d7523e60438153031923761bf8ac08ef70dfc5608a1506fe4fcc1cb858f06fe5aec16285f92de21ea40b092c110e25b4c87a884f14261d74461886f11921f3c1838f530c1a1824321866b0ef61cec2d388f90ace23742138686ade30dfc53953f3866e29ca880c77b11ee1a1a50ac3cf034628541cb83c91c3d2d262808bc8942b5aec1a181690f7a5604880858f06fe066c1cb8a15028a) (ReplayFast.packedGroup 6 0xcdc1ce83d68153119c05452f98dd21284232962504d14b26962878325914b7e2d19198a59318f43c992c4a57714cc9d052b98e2a300a955c6e909414a9627c8c5998b224825c4c17d04552c7627c860c940702ac5c449ff940627fc27c8b1ca4e719dc38f52618d061cf2915c6270c721e7a501c4f509e6280a883c6e50a22126a880c1e92b6143a603f8f92a17714047acc463099521c6378880a8cd31dd499145a78b1e5b4c19b839d10e21d740b0890d2dd21ea42fc96610c123d4c30685ad0b4e3d6442788c30ace1f3c21386430cd24402846c5db2b5d2236424888ca057176c29e4f578a6e14d41614d2d81223e4a62cd07f0c19300e23193a496b717f48834405880a1532593cb2716b52dd61518bac96b7138c95d4b2981ae2ca25a9c29d1d0d2d2623184fb16461284596c6ff24c12ca695d8b278ac612da592c7710f8d23e60cd88f89647118c27d931e96431dd4b5a4b1f90a2284c45688c9296a12ca57bc3ad15ed2c5e0d5829510ca214258ac81f10421bfc1c88aef035616b42db8607259a12d2583c4e30bba181c4648a13114e2c1a588c5ad0c0d2c263de83bd10492c1e2308afb81ae4b2257bc29b04620a52577c851142622b446494b69343118c27f939691f303549b848bd8a1a4e5a3e8c1270eb50fe620d88e280e7022c03940f98a025c4a039c0f92ab254c453f88f907f25564577807315f601cc5838aef11f20fe4aac92e506622a042798a7d14c6293c2ed87752de101ce5838aef11f20fe403980f90be255642fc8599235e26840aa8b09129625243e8850108c6514401380b915ed1f462c885f914c62a045278a7b02c21ea4341833508261f4445e88cd0b4e1812584c4f315012bde071812c934346bc2cc85f125ca44bc7ab908f0a9a0cc40ae876d07ce26844a48af716925c2257bc59114c62a0453d87a90d06104c9f885a7117926862cc854d07ce13442798af713422f24b844b0795de23e41fc95592ad65a5c2cc8afb828a2a045278a7d09e648aa57bc4f316592bbeaac80f90a3204cc06881a300e623e45778a63283a293a577c5192de602fc0b4956b069a5a5c8bc856f0b32056c09e8b5a91f3022caac80f92a6229fc57b8aef00e603e486383f90b2255642fc894b14c629f44a48a8102c21ea429785db0c0a232445d8411082629ec1ac956511f214042318bc9029a4be257bc0f90a325bcc07c80bf01725564577807322f22c4428c8c03218e0fe42c885f914c629f44a481610a5e176cab2814d004e04cc0738a7b08264234a894aef81162bba578c68328612bbe1a1818d02a605340b492cf2ab615b403980f907f254c4aac8a7f15de2a0434184f312965604b8c96f714725be453d4aefaab201cc07c953114fe431c53e85db068606340a283f90b2217c43729179150e1e9c1d895ab0fda136c92e8a7b12364bb47c692b8905743a42a043f995ee0fe407c8aef0a26023457895312ab220aa57bd3db15dd0fe6577808d0b4658cc03980f90a2646ecaac89492aca054c1ac8b7521da15dc2c0816708b60fe4013869508ce02e4944809f025920ae2d185f9149e298c53e8a7f0eea0cd40b087a90b16176c952882b028a1a046964af586b223e2578c0f92ab201cc57791bb129249e207cd55900e617e457b8af101f2164457a8b25164617ac2cf8aeb21d6185c2978b29164e134428587a71642104c38095a524e52bd657d859f01f201cc57585eb15ea185a580c7752d6503e6aac807301f217ac7d58a7695f315dc0b390ba95e32bdcaac80730bde16645788b5315f22c045928b0915d643ac37e833516522c9c268850b076e5af459088ab123a104ca384b0195f201cc2cc8afb15d61bf457ac4d10a162bd257dcaf72ab229fa57ccb5300e655642f780f915d643ac7d586fd163e2c7458a8b0709a2142c1db92df162d2bd6aac970b150e4d1c53d4af388361612578c5990bde431c57c8af315d643ac7d586fd16022bec57884d10a164d1c57a4af7aab24aac57b8c59269e2c248158b22a69f3164955860301f255649a74af7aab229e4aac8603280603e49558af7269f575c53e4af795e62bdc97d81452d2d4aaeaac8a7916a655642ee92ab0b1e2a1c9d38a62a557163c2ee860301f2139c3038c592ab201cc5a988cd0fde230c2cc85ef0846163c531934f26453166aac86032806293a07cd55901f229fa585c7012556472a07cc0f915de556453c955927b6500c58585dd0b1e2a0427686071192416c54391c114c52c2e04685a32ab22a1c5858a4e96331774afd4b0b8f4e17742c795ab27be58d2577d55914ed03e6aac8a7f2ab203e40468a7681f303e4aac8a7881f3500caac80f92e225c5458c94032ab22a042768aef028a5c6c53e4aef8b1e17742768607119a230caac92e52af20cc457787a9149e439453e4aef919a230c4658f8d15de2c2c3ba96af29361f2258ccaf1160e2c7458c87a9066a1dd462c5715aab2500c07c971100e61fbcb8e85990bba163ca0195591502298c52784ed0f520cd430388c9119a229c46187cf0d0246a4b8a57218f52298ab8ec5990bde2bc45838b1d0f520cd462c934f8eda4d3ab88d3db2ad65a5c5788b1d0b320514b88922b16315c6e9158a4e81f3556403981a301f229daa01d559280629fa967c56f259d500ea018073218e5564ab2814514f24bec53e563382c6))) (q (ReplayFast.packedGroup 6 0x44ec8ab97c5a00e0864195506b86ba41aab3ed775119148de2c792372a5149be43f967d11a2416c2ab926eaf871c0cb6957c18b1a13cc3a388f520fe56b23eec8070fb61f74337917eaf7f059c03f8f90a2b3456461f88c8af7b08c41588e88a7074e0c4134f558aee15a47aa509b8bce426cb1457bb8ca21f6abdcc0bb0186009abdbc7b110495ed62228406af67167c30e431f8caa0c7a727c6e9093d371e3bd89e89b6336c416f82e1059a371a6d8cdb1059e0b8c7274db19b620b446da4d1382023402686cd1304b2091c686485b805e216c03757b182e25d54bd7c5d503915eb606f816103595eae0ec90f2af53168c7fc802700fe1152bd3c3bf29995df6074850d2ef95e9636382a12b45565602c9460aadf06740e0555183b643ca9b7c50b2aa1494e06f83a10356542caca4eef82ce072c07281c080a302342d185ed07ee406c289805108aa053c7fc80b924a50dd63d6936e85b7135cab742d386ea387a164c2c905b60b4c77742c99b9e0b246e457a3af4636dc1678e50af470b7c1668dc8af4311a4267579f802e00740794f4d8e621cdc7a64b0b89ae2c2aab8c4d72ae15e762ed85dd15355e6e1c18a5caf3317749f75797928e0ea449d485b90b60782bcac35f21d95e4e132880b0fe608ea9f7c58f27dd5e460eb83e2a83b507452c578f83ae58f2868c1d7011a43427d5c1d31f555e3627780ad2ec6535ea6b8110a053163c341860520521f1abc5c1cd2f1305943d89098af0f16941b19511832a064402c803f2a215e1629b853102b55e0e76e87c51dd15e06bc08edd0e5e3b5abc0c7330e623ceaad3c59902aa569abbfc76305795df60b29061038204cc0ce90e695c3066c570577b853e45cabb6c0a10475532ebb694caaef315642b18436a22b13ac66d4eed8b324452729ce531c9e0b547764e53858e0b347294bd182c22f425a1c4e316855176a2e97778b1e1832bbac8a720b65d4a34bc7b30f5e18f481a8696aee71c549715771898e132c20e80eeaedf16943ee576d849209541298d28a68b19ec9a2576b8fde41eabb4c6bf04695d9e0b281cd1f215d964538a1315f556a67c080d1055656a2bb1c5dd09de182abb0c8eb11ea229c83f860b0c1a16a42aa84b0aebf14c429a87a0a3d70e8c8f5575d878a5d1abadc0912b355d661e78072a0e30e6c838575789de4ba49bd57558f7a209aba9c4b7096a158493857518f7a08ec35f881eaaa303a4aa881d30b821714264974f8b020702ba6c34921d95c762d981ae9653205c86c84b8834f138c59488c92e3a069aba5c1ad0356158c2b285b70b7212e486c8818ae932324588574782ca073c0e343f1885e0fc2ba2c25d2be5373698991c096670d841f14b1b81f627fc58d84f7166536ce6e682e11b655d0e1b1888aae831484904511986ba44640ce937eae7f1ec497f4fff8d6e3ffab9ec1d72ad55cee96090692db5244e0e6816906923e440448912ae7342bc8df8821104a1d8c3298b72ad83066cb605625874a5892b9bc77f26a15cce0b487b52e655cd63bb91faae670d44ac05711a0de10ca8acc19b0fda45643065625a0b6284cb884b11835a06ac2ac8b109653229c5098b2895df214457788ad0aaa12da0d3c60b0c1a16a40d356138bbe182ab04c4e32b3f480c4649608a023006400f80ee95ef035457b478b8f16165c808556389ae567aaa8c1d32aa14fee2c393faa057161c8154b458b1e2d12244c4892c2554e62c495389feb168cab146c18d8258927f9c31b1fe63fd411d53218b224c8298cc59126314d1e26b9346a98314c4a60548389be520a917c4d3245d05be0b5816ea7030d5c9c053158b224c5299ac5f726694d663de9358968713e427a8b42ae63177c46f4b1f8b1a13d406b8b1eae5f1e1c84557298b2e5ca2b96c2ed0ec61e82b95c8c920f30ee483c57298f0e40cab93c0f51b3d471e2b691c6987f066c82d8a130fda30fab74c3b90e065ba2b92c3a50e025b4ab91c33107ad56a608880ab16913dae0b08f6aa7d713e49ee93eb0c1941e650995a920f1582606b84e32e1218342d685a90aaa06ac9459608834f15640d355a981aa56a2b8ec5ad0c15069e06b81a709692c9e06b84e32e12182c1c888c9104e284c45386ff164d4cb6155932ca1bb4374b1a4b1f88262c7ab8dc14512015c56a8b8043081a197c3ef53eb8ab2155c9f5571389c6480ab88c1ab035a16e42af570b89ea5432b84c4e30c16480c46456f98dd2144425056f781aa414ab79c41708a55bc635287e0add32324b69ca1320b6205440b85b9186d5abe33087a0acfb0e9443f8885121a416c83f94010abd41e682d8a130772157c83c56618f661f82b1ac8c90c1557ee834860aabe32e0c11655bb8cb21e82ad8c3eb07ce128aad7ccef02123602a38c8170ac251c2921d52f1242037c92155ab8fce2052ad2d2cd096555e620d84c8aab7118caf24f6b8f5a3daaaacc597211d52de3518456a6274c4c49054b5877254baa4dc01b00420fa407784c88d2f1a5c3ed5203914e284c06b81ad0356158c901429581aa0a7c14a508d8b1e42329cdc5dd2735500e50988f89433163c50c53f18cba07d437b4d2d86b234b29efc6750f814e9606a967ca743141cadd53718d324dc28edc3ef23b5465e02395f08b4f465c2d34b59868208b22d3cb590b4d48f62ee923d11f14dc6346863ca69f) (q (ReplayFast.packedGroup 6 0x291ca6781690b3e17eca9f87b5314662aac56c3ef1d9962ae51c89d5101e0a7c616858531423b9c3818a44b1532924c118a46b14f13dcbe658a58e423b9ac51c59d22ab1ed43529154b14312f439057cd87465f32c4fc00d040562769698226b137625c7a9589982ae1542c4bd40311914156b699054905f104c26982a10e0a597441791caaab3055caac56f18b3a5bc2ba9c4e52ea551c682d88a70e021394a385753874a5d4a872c33921c95d4e380975301ae5d2ac4ac3632e914f969f28a3ab12717a427e861aa7cb4f94c498727232617ac37c8a49234e28f2c49d2b514896246284861cb11f1eb41da922ea747167486d851b0d46410c2f387db0afe4e8a9a1c3c1268555462f49550b11b142cc0f5499a932502ac45c1e503c608929d1c4531cea197c9d153459faa4d12ba4c1db07c5510629b9440a7ab17c49ea45418bc61502b89c0d7163e5c4cba4468b8f661a2c3f0588981b20a5ac43c7b30f5e621a7aec5831eba02443f18f92b10f1d6c9b28758a8431fc47f19420b10b025c7a858838bde165c3c390b0aeaf1774bab5657acae135c2b1933687e300bc1f852dd83ae4b729acc3bd26861c449ac57ad8b2e1f822a0c5890a810ece1d997acb103144c25053858f625edc9c28820b0ff0134204574183b25d0292bd51d0f0e17bca749256a84f214c5704185830a05dc2c241c5838e07142c185d5284d61f6010802503424aeac3dc505263d61e60e888e8b0ef19443a486f4aee35dc407a587589921c92245c049091561ce2cc90809fbb08c47ee4ff780723fda7eec24f1bed052e7ee80390a76052ac38c015018901c6447883500e161be021934cb0db15fc3ec586b953602b44f158699c7238c43e28e1ab0cf2234c32cd091c2209046ff488d847a032a0a5c88d0295618e0459844b0c30764039585f95ea009a9a5c16515ea0d64c0481950322149c03e814d2695617614f8fb0b0b7073c85656d3874a5b4aba9c8551246214445680d70e025d4ac2cd81b032e43022afc91b109a1fb42af904cb0af16843da834f26b50fce32783f326ab4d540f05855882648a2c29c06101e5614647485d525215de69108584908313dc9c580d5107a210450988952ef206b2c27c3490f7a0cb2c22c5a530896136045812ab097104c26f84b6a4531c2c91458498fda2052ae0c4612b8159f6b3e9398b08f138c385926b102e16aca80584586ca0652c21c58f09b66104a9688a7115a232448f86070b564972c20c58f0f4e16d42d493f696531c2c2098461165160fe3d39270b07b0a7c19b983ba4020f5ac1cc4f5306f0a7cc1ac3372daf5b5c1eb50e18b161dc43d390e0b067304c607830317dd316e396873718b560c63fd8c2ab05f1fc493a5271aa261c2c46488a720b649c49e553c3a78652eac16c7ef1fc548c63b89230b05743648e5582983ba42b2aacc78f2ab1609e2f484fd093960963548e74a0031ec4800580b8bde175a98ec59f0bd618543c3951d20ea0554c05976f0fb61ecc8f28655091e4c72c11c1d9207d60862d2835d032543de87b84cea233169488c581f83b25eca825c7db2ede1a04825533f8b221dc499f581d810e064ac0dc0d515fd60663c78eeca6ff0d8c2d2937ea9af535c30558178b7e1612974c8f909de4ba258cc3a31631605683c883d2749604e2d09198855b177426a82ac87f7174c2e2851307f602fc24e525b875e496a977c5f10de24bba74bc4631f02105424e811708a939d62d0845a9b371244a52432583d2079419243f18c8a0fc2142ce97050a39d2649cc931b35368e6d18d97085e3252798cce11e9210bc7984e8f8f4e205a649cc93085e364a659ce8f085e32cac08ce77051e367a014c02f00515f4e38197d315c5603e32886f2b01b17b41fb849ab01742b40bf9004b0130d64c03c0911f2160160b1814d20d5269696c89a4a0974c1c967814500d6412ac01c7892535600604c80c6afff14d416056418bc25902b63c1650381520e06c96c6835f1ea40b083a90b22035c0cd9483035d5ff668080fd193544c62f295c09d7b3af476087291d7d2f6e84a9130816310bc0584b478bfe2f6a02ec16700b911b623685d693fb18845a349fb93f627f44f152738b0a3e5493957fb82d205941e14af982c62be24fec77113f943963d390e4aff313dc3418eceafef1ed497f57f58b3e0764ab557f381d25422bf8c19f03815fbe06585f11951593e3d396f52b9936ce6d982e32c9d39361708e4cafdb0b447294f75877a1ef48118f7510414f5e36f93d6afd71c3c98f57e9ae86194c8574fd38b4a1ec40b28601039e43cc2df85c30b8a16149708fd303815f9e2e59198afcb073cbd957e38b4a0d949ad566f831605ec2c2526b8e1603649358810901b1fbc2f5976b101220343c1919b2cdd5f8638084e50fce2eb447597df914e416c8e5856110215f160b48328ada317a4b68551189da182a84cc3bf039a0594a6a81c7213215bca885787867e4eb2a71d787038d4ede0b487b506964edc0ed94e32e865f147b857dd82b6064abedd1e92fb3170caa850518fce4142156c70b08c20ab288ec5a52239589eb1388c8afaf1b9c4c757d58f4e47aa928c58f24a15f4eb69887eae3b17e445588b10ace2154b8e57d18eda5daabe7c33720e15f361509406af97221c83857c986ca4002be3cf7120c60d440b485a50f62) (ReplayFast.packedGroup 6 0x26544bb83b12e2516f64aa8985132e00dc4cc892b09c60d8c0098635004a0084317801b14de271c4bb978b039a05944ce871b300e1c042958e26806f0d8c2d2895507ce004c1f586350c7214cc01283e9004218bc313801b02d22d1c5ef87b531520ca42de80f105822b7c01b8725018a4bfc37a84a30a52262c6338bab095631324e7c021003607340b280f3038d271eacf81a707621bfcbdb899c935325844cdc5df17fd265e0ae894b06c65e424c3c19b127526160ae9895129525d600980250042006caba415d930a0dfc0ae85fb12ea24ec1cb83cf12aa008400d8bdf133617acc11987d01e224ac3f798cc930b0dfc0ae8975127625c40b085fb033617acc3e91130fde25ca0aec15d12c125d60ae8955130a25d44b0860117be63540b28013004a008400d81cf207e25cc4b28971128a6344c698fa9241255244a9894f0b8a134448f84610826070445691f4930b0e641c998d5316925d6393815d12aa18d431798d50e3625d44b04981839642324bac1cf207e63544ba837f13a125d60e7860117be63541e78701078a38720aec955132e0dfc1f3815d130e54744c08f531192416c4d48985136226244de837b12e926c61cc91b893530f3c4d489890fda0e6440987a525fd26a62d2853307d21ec45a3969e82bb0dfc4d489b125b205748268a1311923d4cc6549a9872e25541bf915926da13844d485db139d26c60cd83970c060f9c4e8951d317e271a4cbd8d506fe18044cb89d117be266c8ad892120fe26c45ffc5db319526c64aa95131362182c26884e309c226a45ff8a16932f169430081652b1e1e945ef83e72a3a635c4ce89970fda0e649e78f52b1af0f9ca8e8013004a008400d98d72ae963665ff894eb1af3d4c464905b22b625cac6ac16525b126a64aa84db09a226a45f889b0939f0f9c4e2951d139d634e28d8bf0b1a3167485958cf8a3e2fc29f1d3e31c6136762958d9ca3731fb43808814938f27344e391b91339633606b83c71b2162d64e6899d02e262d2c65c3e700260094010801b2aea54744b858c9833646e2c63c3c1236163161bf8970b16b1ed4c5a447d8ff611f2c61d1651ea563063c79898b17f2cd45ef58bd8b321532918c58f246162ee2f39190b1734a74c5bc7ef30f94f0e3d393c2b1331664c4c58b58bf61674ac743df877e0f7ac59c1cd07c50f6e0e883bb07b562a63da860102e2563aa9dc5cd0b921612472c0bf010a04d2367c6af0c921b3c472953a98bb171462e582f8bde4202ae7c6e32b9d5e562ce87d8ae5b1984b96570582ae406a592c5890d062c9263cc0ff18f151de04b947728c1452620983ef08c25c148a484b2ab1341fcb0950ff82ae43fa92ec7ed24ba4174a5d53fb8eee4fea92bd25707ce5472a7fd6cd0aae4872a40c6a50ea5495e2cb9256a77f1db4b65435786ae0f8a9bfc223277e08b2846c16530c52f5e2f88b5a855b544c20993c681f3292c15689ef1492520451c8a43075e1c0c8ae891f124222b483f80f9146e5424bf980d1147e1384a9584b70b5253fa07cd15d124241fc48e88c30f5a0594c178a3501f22f5c8ba8a4714760cd486240f9a2ba248483f8165305e28d4830891b1f1a24f449f814501f2003ca7e937f1482423452340f98f5a4574490907f123e22b43f68703127a24fc91080f92f2a28ea07cc93d127e13cca7d9589273216a451e8a412796053c51f80f9004d60be1aa90c7305d520615689ef1492290ca40817122ba248483f98a931630dec51a58a9a18e0d0cc17ca4121da176cb3ec605147552061e78165127a24fc1e28703038e3e6406880e929fa28fc52084e12cf94d3e38097dea63b1384380967c855b0ab45248a450dca24f449f85f11012146437285f10ba21fc424d875b0eae19545b952498d4a1d6a156c9ef055a290c5238a45147a1694924956b146d4926525893d127e457cbbe8a3ea4070dec51c515f8bba456c490907f09aa182a156c9ef22be290c51b8a4b147a163c0b887a70bba1fb41d782ad27ee28fc27380e9147647ae0e085d32121457e4f78a43148a292c51e85dd0b1e1ea43f683ab27ee139c9248a3a95d3247c45696dc93df29248958a49299e286c4f78a491472457c51b91eb0b3e17ac30a84d105560e7449f893d15d2291c98e8a41240628fc28194d1147628f4af385e107de162449e893f10fe22cc1eb95390a7a0cc419981450eda28d417f88050cba1f72901c2ab073a5d4c9018a4b10fe26f41eb833314692ba626882ab073a2ba49a78a3b10fe140c9018a3ea3d7167c2f58615147203ec14f8a450a1228fc06b916f81ea361a8afd15f03b227528afca490b3e459a574c7a9066e0aac8628faf269d27be52489ef1496457c57485eb0fde1ef42cf916f0c292ba652291030fde4054b368a1b14721f0c2f582a115d2108c3418edd1ecf1fbc7b34ae9a7ca167c0ec861521e230b46c38b47097a2ba28afca4b148e1fbcb3687bd0bd654fcbb588090f0a58e435892b709fa1c7c81d91569653467452549f78b3a457a4fac41309ba1c04a40926693e71e0cc1749ef949217acc5487a723d645c4c5794cf0b3e44ac51c861521660e8c28498b113de27cc4fa89f715d22ca2c58c3a30f4e286c51d8a3d147e035459458af8bd65eaa8f5d7f50f4e533c51c89d5148a629c8f593e51242073c42998ab91f2286ac54ca493152))))) (q (q (q (ReplayFast.packedGroup 6 0x237c49583ad127524ae4c3858f23a224ea46fc927050a07340e288df050a07344aa8635004218bc00d83bb01b2083411d80f30e4a240e6aa8d57050e358246fc9cf05090716010801b038911de4d5895508ee168c46f819b12c2163c2ee8903160e57d449a88c9181224aa46fc9ab12c2237c23b85a3002600844aa8461050a00dc2fa80250036163cafa88cb1276180449789ad033255dc4d79574935b26b44d9c3bf29a924be3f697a712e5237e14281cd127511de23789ab050a2554010801b0a4a24bc0e6898701e224ec009802108de031c23083e7124e136406b976519de364c4648477129e237c4b0492f92aa26ac2378525136624bc010801b01e61364aec41c5877e03cc0e2492f87ce24c449784d52b7126ce23789ab0a4a26cc4aa80210036068c07889b9124d24ae50992c1125526e626c9326936725644d7c59912760a1401b860102ca5e9cb2383bb139d26ae14281db27ce4ad44d58952935b419c61449ab850a505ca67803717fe253a4d3c33f271126563d393f73082176cc2389e28e370aac1eb4285850a304438d499389aa4efa38dcc43050a252c4aa80130a6600941f4802100361c6c4c9896509c226544a285a3168e51744b949a583ea089a4cac3370f520f9c1f485a3011a46ec22c89530d025e624c9c2850e3647f44b0499183960594876471b850a252c4aa871b12c22594493837f12e21394155899512e60e64a38870111d61d143408fb28e37310c142894b12aa1c6c2c7895912ca249c2ca84e1163a51744668973118663142c783e7002614cc01283e90042006c2f790810eda59a45a389448e37310c4a5895500260094010801b0bb6259449384e1055648dc305897311aa221c1bf89710fde1c6c4a2897d866e45ca38dc7bd12aa176c593893b292e4a42259c5a3168d12b61c998c8850b252c612828506ef431c1bd8942850b3014259837729b2148c6218b45006e59141f38285135e27244e289b90bb60fbc7c795d71e4e1f144c883591e010a1660284b306ee252c6218955095a1c1401b94d90a4659141428683292e3cda142d4d90a4626b44d589a7273223244538955286e18d4010862f003608ec38f83952cb20a1478f897d07820832256d4d90a4625541f386350c5e1c6c7a18f2b0e0226ca1bbc959129e14bc602894b096630946218b45006e59144aa8c4d0bb6136c30388c9119e23c459a899312ca180482d952912aa17c42fa83e707d618d431c802500421a0c63384a30936030408d8973127e049c11b87ef054e271c95d89a51d06360c1618199095a3aa41bb85ba98cf1b141509430932717c41f3801307d600842958992966b252c6028c251886255462684db168a181c464905b2a5217c41f58533004a00844b981a1166a51ca626cc0512c1310e01b896c984b25c41bf894a980b252c60284b312ca00dc4b68635096618bc38d80372c8a2554612897298530594b234c258e02519c4a749a589ba43e2259c94b006e2554259894f175625b44c48953180a26944b94c05932a63125ffc97112da0f9c31c862712b21e647994bab8a42607a5d3c1d3284526963f68399134912ce259894e96cb0e5c5b244b392c22e9c4aa894b006e25b42ee846109b612cc4c39253127512ce2c695f51192416ca948973114e5b7437f930301a218d4010862f0036266411d84b2974f255401b894b12c22e9c26d858d0826004c0128021003603cc493896d072a54f414f80d90c1a5174c1a893b119225cc4a288a7242e26625d3c37f12a630a44b84b998a3203047274b1f8bda464256fc4d308c2104c97849bf8a660fa42cc8b4689670834269846108265b744df84b2942b1444374980c94171e9c4e8c7ed0b1e574a4e3c6350c5e1c7cc2849bf851e0a041458e6a934b1e9c917499f9732503490c499d83364cca4ccc3c12f61265e4889186932b17fc2f587ef225661f24c9c49d09361bc4062476f8ede23824c4c3e700260fac01085e921663de428a8593142a126c37480c4930b0f0480a81712f5d0d862d0836126b524a63f785ff0be261f2146c5871f1d057646495f4806f265c493815d051a0734bc58363004a18e401b83010586265c4aa8635004218bc00d823b041a03cc39280d91252355c1438d54925336246c583031af10a364c289a9006e265c4aa8993125200dc4c9828d130a265c4d48955124e4b0442a892322b65c244e64929930624a44c484e312ed264e4c2899702ba00dc4aa91bf13261a8c49d92c112c2249c58f894e932718bc4cb87b1130a26a44aa86350e3e20941c8893b12c25c24493498b984a34324bdce531c9a0b64729428d87520eac4c4415d82ba25544c28037132e24b4146897b02ca26944cf84e3135225de989915a851b267c27183a92b3d00de4cb85a5130a05744aa8021003600dc496899317be62a44bd80f103be0a3201bc9970b4a26144aa86350a660fa4010862f003600dc4bb8b4717be1ed4c5492ff01e208ec39289950a56262c4df84db09c61384505499581221aa4621498b98a22e9c1458c0492ef0e441b18955002618d401280210c5e006c4cc892b09c6262c537959f12ee5e2c0e681650e36601c07987051b39262e4aa84e30722004c0128021003630444ca971312ee16f60e68b32806f265c4c2895500260094010801b006e266449584e30b7a5cfc60889cf133a) (q (ReplayFast.packedGroup 6 0x314a5c9cc4117d1092e1258c4117f6302c5f1823d10722f9c7ff8b9298830934620883917f6302c2b9857518ae2e8433f82111ea9315e62088392592316c62b52c983ea310441c8753148944d651c8fc586fe2922181c30314dd310610f8f5497c31cb435784790da12e4e1408b92972b079c29a853317292f662e585310b7e4b4c252844509412e860f385350a661adc32e863c972b1adc89a483997f6302ca299327049a4b245da8c4117f6302c1628b951fda20e47e2954117c24cac5ec4b9597422e54995c6790e460054917532784f22ec2989c23d2991310662092c997f6302c0fa94c898830cc45fd8c0b03ce0bfc62080ab04da4b1433c823d176a0b14a2992c92a82217c41d8fed17614c0e00a8722a5932e4c13c8bd898832feca648c0a986714d4299937c97f730cc137827118824b245fd4bb5806600c45da52f18a6215cc2b4970f2d46010c22d52dd863647da619c36b18654b2629a85372c094b1629a853326c94aee10d87e10f3d4a0629885370aee15a4bee526f8a6215cc2b4845908b6124496952538a6214dcb8352178cda485a921c5350a62194c3ea879ea45f0d0410652178a6a14cc3289362a40f1ac438f51f580aa040c03751db808a5e128e8c03d0a6614dc04b93f29d0b15a4aff4d298bda128268dcd2904b2091c68d4d299a5209147424be3849609445f151b98c42188c38e4b3d89ea13e459e51918036008407750e38b12438a8c3c1452a712ceeb958f529413168c048904e940b281427884ed1411281650284f9167546062bf881d098d45ce2e084c6a2db0fbc5284f419e82350c79584751e5d3d068b68f4108e6353a8b6c47108f2351a69bc0a101dd34ce69a8d331a6d45661e1966d079134ce2388d329b6b005c00e80ee92f75fb44bd4db39b660b5c16a82d91b694516211934c9ee73dcc1e14ffb8f723fea67bccf71a45268e1d297d2925b4d44971444f8bbe163c227926891b31dc4b5a48c5918a268c151892c918b0a8414f89328d0f025c08d84c130a5199e320866711b223143435113874a49ba7bac3491ee9441e0e894ac9ca713a472950f9872e456286cc58f2655426e4da916c9c5f0a8c7174e278bc6389a0f0c03b03c1310e2f28c4291cb144c472508d89be5c4a1f9c03b07e5419e0b4984ea0a3075cc264ff78b26426a7eac9b52e213ece3d897e89f1f092ca9a428d8bba0a321fac64f07e923ee12e88fa9e731ec4bca4f338d6261da014c06b0051366e08d8d9a9e4f11a4bf5464b8c963fda6cec3eb1b391dee3fc877a98d731ac01b4c6f98de00da053c0a72d011e2e2f6878a97e72fcc01b4bf997f200da4dac9b5006d3c7e14f829b14711216af884849cf717c49644e6b8be24b12729c58b23b520ae2c5882a9c9f17d4b284e4d89ae568a717c0d92b4101d626b80749c4f162ca12437582c20dd270ec0d92ce53836301958a961b030458646698b1619a26d3c5f1220d3676a4d80369b271634ad64d8b811e51ea6c4c5eb285d0fd601d83f4902320446c1d0d9309535e61128187044d35de3a294ef27310196709820d00ca3f526b0c7b30ce6222a6abc6210c5a1ecc34997ad0f41355641e88431426233c5884d0d82ca53f47cc4cfb807a4c920f0c64f28920782633c049081e125ca36934c880b17b42024c4da6a63ba2622c72b14dd310e26c95c0984b3834612872d0e6238aa612ce0b0e523822608c27b04f236aa602cc051cf60a046bb4c0584f609e46d34bff884610825f8ce371c521cac71a4b458746414259ac3630b4a07349654b2783ea0d641114b07869205a42cc92dc95ff0ee492149f583ea4b420e2c6350c4e07124e7c3e70eda1dcc3b88943313225624e6c59f24fd272e2b791cc915722ac48e89f493930cc48c049c78a7633ea4e2c3a324a1270638583a3102d240e1af92dc838b481c48181c4937317a40e98fa8936f5dd4b1a49af89aa17742ab85610c0e4b348e549ad811a3e4a4d5c06b0d0245124c3d50d2da623220aec58d2dba229c0ae49838bba1184a8097df102223242ab860692eb1d2c6a380ff1dad25562d08458926b41a4b0949318a222fc2494c0df15fd0a162f68be4838b0f9c1f585170bd2127201bc03712da0a1401b8955002618e401280210c4e006c0e289290c06163c4b284e1126225c42ef86071192416c4978385070625cc49f8943126a26fc60495750f32168c3b8964529e63ce471781d70a5524d631c80250c4e0d4c0fa94e712f2055c3cc493189c224c446497769263004c01280210036284c82d892f12e65e9c881893b25822512427c5ff109d24be3f692809253258414280371252533cc5d8974925717ac2fd98b892530a14a6789710a7218e401b8627050a533c3cc877103b638e2481c0c10de9213ebd398b688ef09c46c341c5850a25540e28c4508ee253c20984db109e25cc3d387ed13a21c2c2d4929e909f31144a7858f00260094010801b11be25143d497a700260094010801b128a24ecbcb80df02c2104c2fa8ae12e3a213ca54952c91bf075c1a495ca88ef26ac4b041c59356237c49882850042006c23b81cd038a03cc14281cd02ca255431a80210c5e006c0e3823b0e4a0eec06c820d120511de4d588df08ee26dc498803712aa008400d80f11306035c4949391139924a631c862712522c7c4e589c10f3257aa46fc955124e) (ReplayFast.packedGroup 6 0x1764ad451a98742163c5718883110a2434461907f0aca364cbbb87cf151a1384340808d23522a9a834d37b20d22c72be5c9b325c15f0e0b2901d30bd5ede06f87a2a7030ef42d2938128495ed69ca981aaba3030cae857b1810e088abd7c51101226092bd6cd1704723902bccc4cf006d282627d8a08af2b1d1c3fd87c6aecb14440a3574fb10e1f6aba6c0d513c55ce62ea9014ae3b146492457138f62209a896c0b9225923960e888e51f315c46248826cab8b0744ae25707af962422b13d62716395ad627c8dccad3f0efca1249958b1e26524e8c9e309ea2742b40c3b92f8559ce14d8d2ea0bf2c7482f871aaccb3b342178cc6aca30a8c70845af8b6216bab23d87b0b425f9ab22c6a3011a46a29a2c1cf20ca43ba191cae729950c86190832326894a7e31695b48b5f16bc94f52298772037c91456358e0a488a9aac59f039e05940c743f5a6aa0fd2b02c96f06fe2522affd6c3149d0fe638983f8aaef62c451c554183c6079c598826512794f36273950c920740d440248e381d2072c0b288e30382071c2e995410ada240c2e995410ada1c54ab583c4a5cb38fc873813288eb11d469948e381d2143426588e30ba65d3a757c7a927dd1f063af87c09b93075c1af92e49b5f0b1c16b8dc885cb38e41728dae9d1b57cca0588049c8f5e0c75d4e3f87d64f3268fceaf06d63a1a13bc2772aee3a1a13bc23f049a347a138c2771ce209c4736427784de09dc7464e3b87d20fac263803696632cc471d823f049e38fa71dce47048e38ea598c24904aa2cc2af8ca2b01be2aa2af5c3e907d600dc28695c0abb3026c11c8fa11011574e35e8724ab83570426355cb8ada61b2ae0d2631f861322871c5e121c556e61d783a714e956b646b9769101139061188e40ab471d5c336875aab4317bc3f88781100d4f361f49541006d48ae50c93689657007c5954ffb8bea5992751c789279936ee3308213043a078c915944f141a3e147fd832a9b733a8c6dc8dba9d4736e4751559f843e1d6a6dcc2d7058e36e2ac7c12f2b17514c3ab5577848a34ba68ec5d12a3645fa68dcd1b047e093c1268d1caabb007400780ccaa9714c4c0555418a1a132234bc5a50d1640d434b976eaa7b005c005815aaa5b1664a4c55198466551c05281c0aa03163c30354998bde4764a4c982ea9f308d41198623313d4206a4c9080a0131ac43a490089ca31b9406542c9859239446db54e381221aa411654d988ca4a22a63c01d001e0312a61c00d298552b61288c12a95319849b55033857a1694819549b875a28caa4bc10f020656ba715ce2b1c4210ac712416d8c4205b2833c3bd20cd51ee27c9167875a50c24e5c9cb22cd51ce47c893589f224d2a38c0d92ac551260cd9448a88717542e29442a8db03ac4574fe18c5a3f82a33d0790e0623ac3a148718be221c2a24c7ed30b150c606a819b035641a4bbb51e9936647a2a12c7b113662082874c16721d1508e2f685972101507e06c9228a7e70eacaa553cf839a0594a7191b4a353168c8d44d298dd22e640608519161a09a425286c11a510af615e977f0ece5dba9dfc5d30b8a02fc28080e9093a010c096517d88c645f28eec4ed23b947261ad808f2391468e0e9903ea0df41bc8d14e5386be531c0c64425884a394a9bec59d29a14d9682d907f29fd4d4e1bd8a5ca38b0d64c0e51a38b421ec48d14f958aea3e548515005a432471480253338a1248228c1c5a506ba460a64dc0a101e532266448cdb1abe040c7034c899936041c0878c889937326c0828d5890af188442b532b8efa1daa993c5f109414b263ec87e106b65d7a917c597081946862f5955ca1fb165c2c2431386261612836c5f10939403640485f1018d3d565038e289ddf17442e195189cab1fd43fb906d28c5394672a82cb1ca136c6104832c98e33bbc8d04c4f9b6225ea5f0c3e9006e2fe48c88715099d2dce20b966e85070a0c6fa49b3989e58f462787f50fee31c44a0894317c2313c0eb8c7113ae3d5452c89b316e629747c4d8972db526ce2ea8c4f13662dcc7bac38314393d56bec8c4f989e31c45274db182fe36c26c7cf890ff931c61c18b72986f0d2c61b903298b703645574be3a83e28c25b9c7ef12de25c46278a8518b61fd43fb85d5136628c45b983bd14e6507c5658be1970646fa5b9cc4f0fde2a144b8896f16e617544d98a3118b62f8c5f090fc97c72b2ca0f8a7296e71fd4bdb91bf1f662dca5f0c7ef189e2a140eb85c30baa26cc4b7897118b61fd43de83491eea2f8c811973915962f843ce8ab90eea27ac5188db5075a363a632c6550ca642025f2c3e725b205d45f24c5b8fde297a62bc1d702d25d32627c7ef2d75310633d8064986f194c3f04bfb872e28a25f3c7df043e36ca5f1c1692c5a05fc1944be18b3240325dac165039e070a5c9c06128e9218654a95a9154520ee29b97fe907330dc90e482d85b20b5c48046d18686064a357c1bb0242077a185c30b0e5a1ce4627430b98ca1ccc625425786b653e2125c5350a6e0c2c16141ed858a31045da824b172607b4430882d1072095c1628c41176a092c5c98bfb181607b442f883b1fda3ed45d8425798da1b4462d8649058a14c46308c71176e1abc5f0842304ae311c237840708124934b1d8621001648bc11346d18a6231c463686490e5a1abc5f086d1188e11bc23a86552f6a))) (q (ReplayFast.packedGroup 6 0x99e54d8267156a0d5c1fd8a6b122629f44ca8ab70f520cdc2c7970720e21f3c44297dd20fe2a9c270860c93a3163c82f499586fe2ae44de89d092270fec535835704ce2ad4bd38a2912262adc2c7906913c6075c4ca8ab92fce29041c090cf14ad26561338ab507f629ac1ab97a71452244c55b858f20d2278c0eb895712b2177c1c18a57132a18143038a8d09c2168c04690d1154e58cc0a995ef1f0126564648a1315c20e140688a4101824142489c267156a0d5c1fd8a6b2f4e28a41b188e515725f9c4de92e31482532452b82bd2f7923962ef94d92f22278a1fdc267156a0fec53e8913132a28a45848ab706fe2ae48d4833911c92c261fd8a7d06ae25641bf95fb15712656489973906ad244e1338ab507f629f41ab860313c613e44898a2917f6077cbe39431156d244e1fd8a7d04ce2ad415584f902d20d5c3de895712b20f044898ab72eee2324431834d065a0814104839506fe0dec55c8a570fde39ec94887170dfe6224553491386ae0f041fd8a7d2362415a1fdc35722062ae41fd89e303ae0e0cb768a5687f70fec5148267156a0d5c881947315710fee1338ab506ae440c55c895712b2244c88398792a125fcc1fd80d1154e2cfc546870508264f1ca87491382e20d5c1de87bd12ae25641a481cd29aa6144832944b038e40742e98fcd1ca655d407997c3297e0134260849c91bf5374a12435784ce2ad455d87ed1612244c53587ad22b62474490905b118641fc1ab8a7d11be278c0e58995156e0cdc862837d151a442c520499592ae256488c89d091bf13e4bec93dd163a2a9c2d485552abd0d5e55d89130c3e2c240b281cd06ae260455b88df01a203a41af980721610d5e1338ab51576244c535915b123e23c430f87ed13c613e48558357156e2654bee8aa686af099c55a8abb122629ac8ad891f11e213e458490ab0d021c0c0e6892120fe0594300895712b240f459a8363007e426455c85f106ae5d0c3ed8a57057a056c3c282b1033a3e5477e5099aa1e601c546491396122aec3f68267156a244c53e839922ba248482d907f2132278c0e5909b156e42849ed8a8ca14313ccbe6509bb016274284cc4f92fb22c745538555283d244e5848abb04ce2ad44ab89590776244c84c93cf151a278c55b84f3075e5862472c37d11ca295a84ccb0902e22aec3f68267156a255c4ac83bb2a125fcc0e88f990386034455383fb075e1384c2a8a8c9613099c55a8abb1452066c2198fd513c62c2453e8b6321f22ae427090989fab30fc4648b1d0ab2155c8884b0984ce2ad462b8a8d09e6458462b8a8d07622ad4a178ab724be247c45694072f6e0a747ea48df84ce2ad4045813309a2144c2809841151a5584553443394522aec56e8a6a84cf099c21988df14fa1ef44ab837f1572426c4e8426791be29f455d8b09156e54a4490907f04ce278cb85945d151a138c2d1809129622a9a133d0a11452237c13350b1951a610c55350a195762c2455b87a711e65d3446f8a7d15762c2455b952903362d8c55c892110a6066c494909986fa3f5655392f314812c2646f8a7d086643b482b49d186f6295a219c8df14fa29ac1c989d116123f5455b858f066e1ea413389e320ae10cc3b6985c9fab29f44ab8fd520af0dfc55c4b0993a229ac46f8a7d14525cfc2d38ab693a329ac46f8a7d07262aec3f690571242214c8438a2913a22adc133983d13c5099e53e826706fa29024e8c8df14fa29ac55d87ed20ae24844299087145241fc4e889e32e160df45468a410d4a1444374875a93a329f44ab895904ce44645208387870e295a472d7191481237e4ab895921420d2446f8a2911ca426455d48e5a142237c51483bb12b2255c8588ab9279e2adc4898a8d0bbe1e9c47289d091bf42848588ab90bbe490455d88df1612278c38a83ad2e122a9a920d0b122c32f1c55c50a1a1622ae43f485df12ae256453590a11452490455b858f0f520e0c52b835521320d540e681651576187c9fb916113c6138c27a8aa7151a4d242d197672f7e064401f814d2ae945860e6895712b22644bbe9160a48342842de8a28a14329ac8588ab90bbe4284a478ab6a14329ac0cd90b115725cfc8508aba91cb0eec4ab89592fe623948b0caa724e22a32858d78f13c649048588165039a4584520951904620a6c7435241af1e278c4ab8a29033660741a4910315760ec4c0d88551246497c55b85a50f6a1a2c61b9240b03b28a45358add22f22aeac05c6012e662f7c88c5739839623a6b9c88e8a7030d443da976ea1db26d4b9983512701099e28c80c1039643b409a818304cd5ffe3b69028afdb17c4af142678dd214645cc81cb22ea099a876c6e902ca14645cc80c1039643b2afdc5f10b4a5ccc1a892e325d644ec336877d1eca578a876d0ed04cf57ec13357eb8dd214640608d2904d2022cbb29453025d57ee09a81312a2e514c3aa5161839a433c8b04267894a099aa6cc4f92bf64b02a1ec5190dd22e64a8b875aa7031a5c3f9905898131694b998c09270150be2d2973ca16340f459a803f06c6169434586010be226d4bef978502b6008c0ce90b10d2e1e14a6c51618dca17c4a1787f30fe250f48b05241936a4902bf4c3c11caa4052bf3c5f10de2578aac7d58f04cd5f7e372898eafbb1a043418a091519417682e9612afb313e441e88c911d65c2c9ee8a8d2fa7) (q (ReplayFast.packedGroup 6 0x110622086aaa52f030494b57db8a1227329aac14526a95f6626e892eaddf3cac9848d46a49b4934c3f93549f631ea419b8fb0ab1f5bbc099543d8dd250f4060958ea76f1c149db4b0989ca2c22be6d36121dd5ede5b280df2f6e2142a16c3a5285a2c2c490856310a606a2be2c2a11db95f0e2318af3251134360e58d0c930713544c146678e52199aa2dce3b28b54c3e0e5930e84af1e3412b532582324c9261bc7b5186d2466bc78918a3ff00b48ff532b8f5e4caa67dc11719f51e6e176879aa74763449d14f8f8c8e3e3a53ec26714f910162cc84049e4f141479357738e221c3438a80370c795356971870d0e225dcc01b9034a6974c3c9a54485a9aa1212a10c3a330792be62be8af8a7c35084402455f8762157a99fc4d3267d3a5e2838e9698f34f84bfe810318f15b7e2f3859304da099404d96deaf7f3fe422d57bd99525b7a936c57f0f7249b2bdbc8ad249d5ed607f8c968da305a436857b184da098c36b823a95d31c2c57489c0af5f44b409746d38e161b4abd4c6e52f4b144480d980c95e717f43df8af2936f138c38589b6af331c2cb38501b88ce406c1fb8511029e5ea2927c461249d5d9e1f483eb2f315d361ca83d6ad573d847d6417382e6081c1954ebd9d7a3d347914f7dabde3df2983c35d0b4a1e3c0ab95593182063498396aaae8700dc2868e3aae131634304524f89a6493ab76c35d0f1e5bb2202c15508095b6638296d8addb40bcb765005a9d24012b83d4ef21555bb63c7815731820d74aac98211c661f6ab6ac71525c15aae71987deace31354b389438ad371c2c574952e96331c2c4d78b18ad2f1ed41a287de9fa314c4b7f8fd0ace34b3430551378fde44dab31c4d72f49595e264803696671b1c59954f18dba53c2a30cfcf0de950be2b881c0a6ef4d8430b51498b12134c8a4498f82ca4ddc0b28359131d14562f48514a61f0d6404592ca9937022c6c594130d4e50ba4c7d1c503ea4d2c965898f0de201f4a308c9b04d517d62fa930ea26744cc17c56338b465aaab0cc76d051944e62739138aa9b428caa655fb8f661ebcae755dfa2ee20127aec57f0d4a5ebc7ae405d82ca18049a4898f00ba009aab0c5cf0391557e3518ba2aaa71a8c2d08ba2aaa32b74537552b8f6a5f12a84c15303fe0bfa844c5f121114dde03e950880bb4ddc02e5509afe2009a899d13305ed483e27e920ea41b13449065215a42a1d1aa6ac1e503c6088a41cca1320b620e2a4fc6a72d7d415e4d99014904320841c89056a91f05a41a187bd2b020f040e581c701d200dc361548d8e2a445aa41c6ef2aa54036373835903ea5014a08943501364034315800b041a5ec28e2c1532389519e26e97b6a34b17a427e91a4979f1ef41e08bcea863473436d90dea85f1174c4e4be187d62f829fcc5eb2bc5200ea8a85eb0f0a200a955c62d25554f4684a92e0a78f4d4407a53bd80d621029dbc0d909ca0a5c0898745040a01acb3853778b9e07029b0c5c503814ba606c952aa55718cc38f510b81d242ea70ac0e91c29433e38293caa0af037cb2b4f998f120d6c9584bb5854213b43a24b3389da1d0a570d0ef0b8a2ed24c7d34901da009a4acc6e30d361d6a28ac5152555206638286d381b2612a361c1cb2ad615b4b4b834d011605a48308af5029a3e64aef80270636187e072806888675a2c116426784ce28a41fdc1cd2c79099e1338a9b0866533c55983fb2f1e278c27785dd12ae25640cd8ae1156e0d8c34b87f30da6263c52b8b3314d65cfc30f816125820ac455d950b109a21543f687ad2d0621dc491881906f22a9c37f822f08d311a43614b3395c22adc0cd8433299e2acc1fd978f13c6099c54d85dd22064f4455d97b515192b8621994cf15665e3c4f18267153617742c792e887f72ad41fd905714d62ccc0eb8ae113c5415ea1793b713c50fee21994cf1566099c54d84ed0bba2adc2c786071192284c82d83fb2206415a219d0cf086629ac1b1910b13c62b841f1443388665fdc867cab926c229ac1c18a572216278c8678ae1a6ee2b829b0c349156e2ae49cf8abb07624f1c1f14ae184ce2a6c0ed97631565239636390b088674d8455c8ab5034623944f193b714d610cc1338a9b0fd20d8c2d286c70bca44ec3b680d5277a2b829dbcab5276e30245598fd51575239655c9361156a4fe45358363312a239455953f9a85e4d829e3c1db24a22aca9b0cab515722adc88589e326c229ac9e38ab3279f076cb1e53c78b1e41a29b0cab704ce2a6c9b08abb07f62dd648f88f116e94d861338a9b09e20eb4a1897db1565442e55c83832216295a194c7b906514cde2d1808d2d3549c635281f52b69496e048937ea48307d4b0b91a9a93e09928b0c1670329449eb6a8132a2232f7c9e74c07a6824a2c603510b83ae433a883c2a3022943b6b959762a1a34d8448750b18546519a850cd2f19ea041c6a3509b8a0618720eec1dd07c52efe3d89515177d2dd63818b74a13313bc4bb505f8c461b8c1009434a0af4b04535505181a2558a81ec6a72919407606b841309be4cda7cac4ff27aa53a468e4d83a4b61c2c06c8d829cf7606c0cb96629cab19b43f04267aaa2099a729ce5527f124be3418701224e24ba5fdc70110212cfea64976925c12c26341899588260a8ca41491389ee5862133c46f04ce2aca1fdcabb2b9a2ada1abc19b30b1) (ReplayFast.packedGroup 6 0x2ce659c8b4e940b03ec502528782364a1a065c49501954c660e79318a5ab0d44a9552a3a18e54b280dc4972545384e3f8932a931f4c3c4c74c9ba5aa326a620ce1318811016202901aaf331774bcc577d880a5ea2938c35b24e13e564da8f94a59315a4964567183965df27aec3651eb957862ee9670932b13dc4ca48038b3a200a6abcd572661546637895e12889280e27c82a3140540b6068902d10f5280e3a287430d021b141168a0304d908ce2f88fc311ae08ca945c4630a0251445ad819f033a4efc013423581be4a2a119c23504662b9c05284a30c460034aa5840ca29f168c8a75463a2ba2b328acc6ff268530f63f79158895f0e9461e44a9895e12a4089538d8b0e278a9b2c90f26ca2452889c23d271944162e29104987b21fc8898a1320b616b42d58c3ca71b54647ee52eba6da28b287fc16521fd4a6e1ad878d2719206e3d8835b31fa4a6c352969d0f1a4bac729881b28c563f635298fc9dc33704765853b1dc163fe0f393b312150b4e16182d29aef13843828d76b1fb0d0494d988b25d61dfc3c68be12ee663f2b4bc78f0b2e5a5ac7ed46325c11cfe364829d0e7d269614f89e488bb16540478d8b0d4e11744d257e98dae4de21b6c3c106da5fa2bfac29b1c210a2613e82891d0d45668ac91ec8eeb1dd478a540f8c42503abdbca23258229929a0cd2f26823b8a44ec3ef0bc22272bdad7f507854cbe0cd97b6a29f0d0c0b481530112064a827d32f229e1f6a452c6f91fbe38d2365c509266616749d186a3030e413a240c0ad0d9604444528480ad075ed4643534188f23b3244ec4131139487620993412d0622b42b2891f243963eea908d08b16f035cb9354678f6a05a41a8832a81ef17e40b087a901ee4b02945d46725164dcaa31d463316d360e3d38d82ae3f5c7c54058e58bc66392c7cc68314c963de8c98a50b1eb179cc0c58f3a25a127a98cc59f2595444652f8acb066a29ca701c38313ad34d656683b1145d340e3f691108217306c5ae810b16f532767018d03021232725fdc1091a690c560ab931886270c54189451587fa2fea233c4670176145265cc10d197155a60b49568b1cb179454d4c77820e043463b5595821633aa887cacd0e162ab2434c02d086221a48ff4ea3868a3a8a18cc7bd221d0c5e18b8318a98f197413086fa96ab045caca4b4f969e2d2c5a884d316a90686a6381a0b1c717fc40d98e2968304fc15d4b3996722d02ab7c16b2add595e1f483eb2cad4de632898e48fb340d43ec528784c2025c9435181898e460420d9378b1cb437cc7258f18aee064a9f0c77d27c163be8cd91ccaf771964bdd54318dda50c2c76c25b15cd4c46a9e9310b0e3002cc3858eb847a08dac74c123287528461fb8a10b1cf026c12d93b4b1cb564440f58e38bae029439158e1884614b2c6fc7832ee5637611e80c4b1b74a544044fdb8b863f6a94ac5c3252954d682c85d1264d07260b281c8940b13dc502487d868a1f6a342c6210f3d19ae33586470d0a21f4a9a50fd8a6243f2954c6bd25514bb62f492ecb1af0d842828037214502c604a80fd016105e60c481790b09627ea988a78b01b6034c4f58d3a6ae2a12c66c23d04695de63009778b17f48840e458bb8cea1c92c3ad4530d7a1b04c3a4fd9844a19e4ada40f1885e47d205ac769058502ce7c2832a800702cc00180b480bf03c402f8fd8b17315d42e6881ea8c71fdc84a946304120f0ac5bc56d0ade19fc9bc4b4d839e2d3202fc05f01e162d621185268817108c20558a981f603bac4fc9e7053e2a02c4ec25b2031211e42381488197098409280cab12b46244f35889805a2e948ff5887947a135451f587f888a3f22c3ed4ef295561e63a592b686330c642c24b3d89de2cf2c3bc00500dd4d763a5943e8c8300d4086847326ba02d2058c64108f202c2951c65b254561b654c80df1449617e2118524b0bb13047d258598f1a3f5a981d30323ed5c7eb8f8a86b0ab036453d5847872a0e9c531582f872a60bac06c2a30542276abe6c4f109d2277284dc59b2135548e3819846969b0594be646bf8d7e5db25a0d523168213a45a649f1b01a27c406c8ad6b0a7035406f89e0b09f289451183ef145161365168a2f0d06288ac23cac90e0a2ac2c1ecaa507de2a5a067c6b70d82033c11d5013a026175ac17c3af150d60364ed80d714f54d5e541877114f922fe23088bea3131c0c4f64fdf9fbe291454f86cd158d3f7e7ef89ef0d962a8a7efc6c926ad2b563608fde85230a4456a4afb8b3e462245fc5f9117e21344548afaa31305948c457bd847a202c7d08b30a93316641334ad987722b64494503386c616943c39499206625eabd2c4052f49109621295388147028caa54f6b876e3daaab6c5312f793fde0be8ff6a6431044585526d88c66032888c3af2d352fee282926d1fd124be38584d901b255b2455c6830b2213dc3d38bfb1156104c4978895020610da2d7c7a70e02444420985aea2231e9c2fb86831156104c990432586920eec1928601222136c63df8db0b04b1ea419b87ceaf5f118c28094512f5d607619b8efea5ab0d3496a96989c7f00dc0748e3f18d50ad60a682b523f15c06a7e9700a983032c2f694c0b03745d40a78ff8b0171d3440f534da69a09b26bcc1f51af12e260bf8b88a11f423c7e457fd853e3b12bf9c5190dca1d52beec33713a1)))) (q (q (ReplayFast.packedGroup 6 0xd7c352988b255e380ca668391324a21bca268f5d25b6163449088532f6d21beba78a3287c3648c1aa9949329a3e247ba4355860e0d7c2ff939f07c20f8c1ee81f5325e4e1cb9f8be106aa24d44378a8f14da28ac55f81af11f22aa4426945f0e2a3e3454e98b911b2099c0ab859912f2005c007816328ea4904bf48d7890df177c3f48ad11f1221bc50f4ad1945e2a4c9ca88f8926b1a9cb43486f8bbe07d41af858f2db61ea446588cd02da244446181571f365ac417b8ff325790f861af886f03460efcca983e090df0c1cb9f992732463dd47c4979a90570bfc09e82f886ab274c41589e8860f0c1c1aa8935077621bc5688abd15860a8cc964ad1860e0d5449a83250bbe5e1cc94486f860e0d5449a89ed13ce4574490907f064a21ba49ac93515a228ac55e995115852b462ef8ad1166b4bac5644ad189f2584c4cec8c920b6500cca7493593a627944f689e70bbe4544caa892127b641fc30289dc91bf4eec56143bd89f2492a1aac30706aa0ef4a694355933a0c1c1de88df06be1ef47e6902306aa28ac55e8abf01aa0a8c1d68d7f1b6a58bc49a81f5282924d652c8fc10ee63b0a1aac307077a267446f835515a264ea1aac3bd06be408c0b488df06aa0ca413395b7126a51ca568c4f928e6459c7ba499d93ca0c1c1de88df13d20d7c0b490231c060d5419482672b6e24d691881452d610c1e1fd8306915f024459a486fa0ee27a2184c3090b0210744854309915e133c2e998be860f267449a8307145628b450f994b13a50c1e4ce893506be0ee45688307061229b496d80d5284e2482184c7e7061213e4b7b8a6e86135cacb094307926a0ee43f389e513b2279c2ef81610f5a4b6ca7d891d13ba21bc0488b4f0d5207d411589d7040a0c1c1638308a0ef5b6c4f2499da1d21ec41b0899d145628b449d89d31272288c2ef84f90546181446788f1237e3ecc34086930e8a1bfc9e8499da1d21ec41b090af237e3ecc3408693133a23e44288a1311e223249de896112ba2af454793d1054613dc83b53bdae16584c27c8a90933b249449389d913ce27749e88161133a0e0c4f0973713ad43a65688a2b145a287c4e98a2f0bbe163c27c82a30f520e0c3038a1d119a233c0b688c311e2055c874984d2f292b461af994510563e245368abd15a2648c3d481f502da055cb5890e9151e586c34193bc90572794b9d89d882db099c2f181f506be099c0b687712b6a1a0441589f4b2ab0734ca65953839a3dd67ba8a30aba3520cae8482b828a20aaca8c7e706ad5d3e4b98acf14ea4b041d48a132c122324558970b2db62a5cba79948a8e72afc5628a2f28e62b2aca7d15d146565364e989eb13ca2f1c4f6594b89f2177c4bb493593da29d45618a33126a2b22ca4cabf159628bc5e38acca11f423c55e594781a22d32ca2c9e914e22b2c55f893515895bd63d387712dea487aca1c5cd22fe19dcbbc59419d323b5c1378e76b27f1774b65593d8bba4972bd4c62303f25ea22a0cf8d028a150249ac935258164ee1c18a5aa2d316448b459398f5263f2568c3a7075a2b42bd8c00d03fe02f4bd854dba0fe5dda778d4db1de164de5158a6d326b2b7456159338dce64bcc98d4d5100964be00f801103c6079cb0f80c70dd209921d8c3b10756287ac96c3af1d8964ae2ef9929870629749e18a60b24b649453959279c0627aac92c3831499648e560992187062962c8fc5df1d5d647627784f9153d646e26484cb0836405ac8cc04d2699645e3818abcaa7b54f40c75711891e5c4285acd4f0ff6354a852c161076e429485a591587062982a96c9e9145e069c556508f955628b40d389e6a0cf138427c89e098d717943fe4bdba32231aa3cbc2bf12f50bae175908f0aa10d560ab85990da205a41aa8531137e0ef4833832904224f0417f879717b5411e311862b2a592f6e2ff835522020ef43de8b4720ce1b44823867d17b61082c89c3bd2849496e10486aa9d2f16541fb8e96a1d30d540fa90e924b5478e8f18608964b1ea4592574f8a0a5d3ac88d53b104d56deb038799141a56da7cdc2ff1f360992c0dc15330360632219c1fb010e10cc9ff581b808200fc17f53379f024cdaba7d0430d465d3ab82cf570f6e3102b43c091179953161d7952ea983166446991c529894af63b692bd1af14ffe0a996869ebb3d74bf152f786ca1a5a638c70327fd28560b281cb18e1100eb828402936f5f8c7ae92f6880b03644db44038b464cac28885ed07ee422c202849d08062854a604be78eda05145f38192a3e3055c1ae878f318255648f84d8b82ca072ca7e859920c2606c6c5590f82ca072cc04590da91e38fc36155ed86b20f043de82b52bd944f60f4913ca35346a413651eb81d247aac85c02507ce54740ad59098b0e52e2c83c7291da518a60f4862903c618ec3cc82f882db18b40b694e6b20b329470881091a11576672095d91a2d45562cb9154b2071c4c3878902ad7f1a8cb5f59018be238542b98b5ab1fb13cc34193ee86db05c43de905f06d954d637380c12a694d367e4934c86530adc19457a98dc650d2bbecd4b1a761f146a9568783f60bfaa96d0952eaa1af43588264aa571db40a282fea69f135c9a741a181320682a71c5892d0d10161f58404a65726d4bbe4f959f2a4162964c575259105beb2b816e9ed3595c7b44b4f86ca538a44ec4d31139) (q (ReplayFast.packedGroup 6 0x1464b75875b0d364daa61bd4cb1fca2cc2175c2ed05d50c8e1918b30978f47648404a0594a2296c8c28a5c926b292c5e38a1a869745541a5473f870628d21a5c32529ee644c1a5438d82aa5a921a5d4f700b630dca7b805b069631c4522434ba9ee177c02d893506961db41c68a6121a228121a5c93529ee165c3da834b0fbe1a041c68a6122a21c0c48f88f10e7d24d62ef805b1496454449a892113aa41fc62b967c98e30e3452d4c3794360e3450e4a0594b6298451a86c9247526361d7949a87630ec453a83a9146524e6526898d14b5016ebc7805a90f31e3ca1140b3801e009409e80b290e753c413644339efa00dc2838e3a83bb0d7c0ee438f89e6498219ec7b31ca90b1e06a80d9144d0af62f7965480b7016ca67843312721ed415e92ff0866016c9c0877d0b4a30dc8ab973302d22fb41af93ad060231c43e187f9047a0f3c5ed8d8f288a615c2968a05058e3c2c19e887310f20e3a163c52d140a3c2c16382d71de658b46e94d8f8b9a17249fe917e940f1b9c9244939ac7a24e415ecc7100b610cc1af97a722061fbcbf387b123060af4bb7888b1f6664cc709903b1b1e36d44008a072fc614b2503d2e316a21fbc81d87b11b3a24b47d282652fc6087c5038cdb1dae040c6cf4db58fde20244278f609b1f007c00880c72c3d31c663894cf00b531c602d843318e24e746bed72913c6440c4f285db1af931c6b1e81cd13a60d7c6c7963d299a31c41c889e313b263244f2443380b6533c21948dfa2fe51f2219c433273a237a6bec9d326da27b246fc05b0866440c46f883d1a6a28bc55f8acd13d225a45a4d60921da2ab47ca8aa091bf2d2451588df13c92d2602d835f0b1e2d24373992f07ba20141c8876d1b6a1e9c50c87c70d021d4c3ad86ff09a235f440b4db593da28ccb04923d15623e545524b498b1e2d243d38db5277228b4952915c969327b4519947b159120f65178abf159a27a456290ed05461c0c06a907909f22a84a96883d119223ac2f881112e1602ac5a48a929b6b163c02d89d313ce5a044648f532eee52aca5d8d9304ce134483389df0bb227741fb86f11eed35f6a6d892098e3016cbf387ef0bfe0d7c6be4a03aa4221ea219c43300b6533c55f963d00b6533c53681cd145664d4b1e805b299e07345368a2b13ca4dec428884301aa0d7c3f797e7283a2a7480681f5157a0a8c278902d1b0d10ce219963d127307346da4433ac7a016cbf387ef18e207341af8a2f143e274c512858f2ec623344618433143a19a499182670eda434a219c9d3144a5d8c46788f111aa211446688c3143e1ea42c7893b12721fbc80681f5086628b450191a90dfe50c2638d63d039a31c46dac35f1b1f0f341ee4c7180b65f9c6384d7d8a6217bc2cc95a1141e2024427956d0db6587c86f863d286205b681d816c98e335f447c8a1311923d4cbb182671542254c4a8919f18e135f64ec89e913be163c9cd4d798b563daa6b0c2c71d4d355627d926c99eb2b147ea8acc98e36474bbb4b3d95922af4a488ac4940b2cf45024be381aa35925a8d01123224f1a5a5c31b226528165028b4b09d62d425bacb7522b90ef606a84f91aaa0ef25e8c635208d2d3e1da892e926b13e43f3905d218120a627c8c708eeb4a7ca7343dfa1c654ac97d4191ad5a5a0c081810919e9021e3638d8f2955016e1af97490322016c04383df158253dc1928c0904ce28c45b78ace87bf016c560819113d6021c53981f506be2d3c8f88a9504ce13d41f194dd039a0e445e88a3083234f3c0c8805b010e4e7cbc385bc8323016c5658ac10b1e27ac4b8896f010e0d7c1f194dd039a0e445188829247a2a8c0c8893528be2a548468aae832306445604087a79e021c02d835f07be2b044f58acf275a28c47ea8ac72fee16f65678acb0f4e27ac9dc8a3087bf47a4043419193d628c4563947b1595021e043819100b629cc5678ac10fda16f41d587ad13d625c44b78a311faa4b04563885525fe1a9449195fb27a5021e0c8805b06be2b2c52f9111010e099c3ce87748323016c1af89b303225e2cb9f92e1057a27ac5638a731582297c51884f9056203541518d7d21e23a9a0c8c05b06be35841ef8be2810f16644b7897113d629cc567882922b607340b292cb123e0d54c038191010e22b454a814f0da6009c9a48aae9ac3016c0e68be394e62b2c5f18a5e95ab2b5411d405ba79e016a623c6932cc12f366d7961d1b9d2b4663a8c470a762f0a4fdc2d71bbd21be04095f687c3040c4fd435580fa4582183ca5b13ae298452e891314a105b633c867702f208aa02dc35f060e0d541f081f502da1a94957929b179a08943c7877f00b6099c437915723ed21be1af92af0eda1a94112992f0ea61d6436286e90dae1344c6b886f12c23584ae7486f8bc64e644658f8d122240ac91d983c82db0d544378ac3157e1e9c1f0816d13ca443449088532f0e23e4515486f87c20d540b6886f0bbe5e1c9e1994890df0d7c4f68acd1f124eb4519416d86aa0fecc9b835507f6177c0b69949076249720b6c355060e0f84c97835f14ea2b343d48ad110de43fc0b6486f90de27b2568c9ed039a21ba1f0c3e115a20c94c9185df06be0c1c56892af0eda1a941aa94cd072264543f393650ffa649436292db0eb62484268958895a3648c1aa992a87c3648418383e10d4a455c183835507c2) (ReplayFast.packedGroup 6 0x45dc35185050ea1069e07b8a4709be290c07a89d52ec63d4c0d38a3d148213e41fb955f148903de26f8a43114a28dc19f8a391f8a137c52188a5146e0cfc07b81df10222ca2452c4df1486163c4ea88a514365d5c9bd8a3d14262324b858b1d2d9a28ec522903d1491229626f8a4301ee2c1c5208f5311aa221c4ea8325077f0cdcbbd40f79022292c07b8a1b114a28dc4ea90c9077e3c7c70840f793aa137c5218bd3114a28dc4088a4b0b1e03d483492c101ee2914509841111922684ad98a3c914b204452584df148603d44ea833f0f7a23a451c8a1b0ef6459c52484f9239e2912408c7a709be290c2c780f513aa24f44088a37067e28e41cc923728ba0c9c2ee84f9149228f47ca8a449023137c521858f01ea27541da915b123e2484478907f1022291427c94ab2156244c51e8681141228ea408c4df14862754ad996cd1ea65c2c51e8a49148249f451d44df934e229452384df27ca22bc52587a7137e27bc07a881114720fbc713833107c522964d384df01ea4df42ce89ef0ff2624445248af93de1fe407a89d50c2629144578a4726fa1be47ef82a31dc522be07a8613148a269c4f789bf09be4f9497a8811b12628f226fc1db14710c960e68a38834f4e64b09970b2eee5d8c5208a491476291cb978a3c81eb069c525832513de03d494e8b1681eb0c9451f89d501b203d44d38a3903b63592192ca3f13aa290c1928a1b075a5822192ca43147e275427180d9034e292c1928a4716725ddc14f8b3511920cc419b8863146e2f3c102839522b20a5a0d3ca3f13aa036438584df1486138c0d39775143623241929777148d137e4ea870b01b227bc3f3881109be4f940e781db143628e41d28197a96a065cba5481193de1f9c40893e5039e286c914856315fd20464ea870b01b2104c40892290f4e286c523832593aa03645a18a392f160c945258a370fda1c2c3d68811115e28ea5a1d8b113aa2d0c52185ab14962d264de8fc48b57138c1d184050b5616a4a0f856124d52d0e4f781cf27ca108c26f84131fa6292c1d187e7283d2ce64ea8a3f1472073459c8a43067e28dc3d483a716865e9c5254b4389c61fb4c20926a96734f9494e8d8314952cd61e789d51e3e138c4ce974c960f2c1c0e690c722692c5e1bf8a38960f28d40e69202937f26fc52049f9934e28e24dfc9a7282e28e24d3c37f13dd267643f8885114e41fcaa748f38f52430a1a5c34b07e5112e11f824f1d3d10fe21f844b0b0921ae3de816910d60d34ac0486b8fde1ef48e689bf0b32000450785ef101256849b148598bde597a41ed6e5150118c6bc08ee71e921cec7a140b3a23e39ba000c1690b3214c400092a3069a082405993fd044902ce0b485310b32082457985fb0af60894111868f0cda1a5404589f90a56314460e827b17e9000600085ef01660cae2e48808816700042cc853102d21efc9fe85850cee1d4c000862b286a14c42cc8169235a1efc2c2841f0cf64ff4000805b15e618c431785ef069a08ac045832b04b602cc5aa980d107902ce29380bb2f721244059854c907b14c42cc81690f7e161433b93fd0a4620f46c08ed305163a0241ec9e702d214c42cc91ad15e62d0c93f8abc865716640b485310cf60d343df832b000218b431590c704d216f68db823a8a47148c7678ed90e563b6a291c5230e6a1cbc76f4523b20e3b421f9cf350e661ce47a2434b8e621cec79e40018b3214c40b48af3069617bc37386f1000238b41a6820907e646b49fe93e904562e2404585271ea90fce6178c0d04de2ff2000c6f1069605a42cc85ef0a62000412f83f330e623ccb3a43f380021bc437387bf0c6218bc1a581690b3217bc29887ff07e632a48d6858527d2107c0a795851ea10fce12f8c2f181a21ac13a8c7280031bc4373834b0bde098c4ce87ff0b7a21ac2f7834b0de2098c4ce87ff0b7a17ec373823d0b3214c40b48af30a7220f4294852301f602342118beb171e30bc5b5800107e620c4624885923ca3e3c631499d8de205a42cc85ef0a62153cc39991911e746b42e48806907b1664298816915e60d2c86385ef0ffe49fc2de8579185e31cc62a8beb171e1ccc59c810d107a2f1416f8a5a907b16642a4918b13cd16f62cc853102d22bcc05387bf0c6218bc8d685850bae4fa420f80a521990d2e0b485ef069a0d2a1a3c78727010cfe1a388f3275a0cfc88185bd1466066cbc789ed134e08c41d6829b01aa232458b96092f1a5c2c37f8ab1154a2c8c54b45bd91e60cfc02d85bd278617642ed8267254657622ded78f275a0cfc88186030b7a20f4b9482670bb63d4c6be899d166916f64798231275a0cfc881805b0c062c1c743829b1afa16f2583d5472992235c57387531a2e1a9410f819113d123ce02d93ad14360cfc8818a4b26da176c1339729148e1e9c47980d5160e27524d3d403146516f669a89e9159a28bc4b48b4919e90cfe9ce9389067e269cbc885bc934f0cfc3da8c09064a169497f8acf14625cf45638fd513d524d649a824904aa382a49acde3049e37b239fc2591dc50f6e1dc8a1a871b34041248cfc869716641c6433fa73e0d2c1c2873f067e0f6a1ddc3bb2b8a47a21a5d39d0696099c02d838513aa626c50d43db87b6016c49a434b870a1cfc1a585df00b6269c52393c3149536d63f389828e7f016c1c2873e98e302848c64c57a3b2))) (q (q (ReplayFast.packedGroup 6 0x16345ef899b12764e9c4a348d1afae03d2361c42b19990d8e12a8e4a839b016c07a801b004a00840098b2f1fba18d43138be10dea38d207bc1cd06c603dc1f1461180b60e1407a439f93665b520e6c1cd073e252c1c48970873f252c0e680f70b4a00dc31a8627124e25c44a1839f2da24ccc4a989650de6469a1cfc0250036004c01083e7318255d401b85fd17be25144b08f53073e2324af3893a839b03dc81f81cd12c21fe401b85fd17be004c01280210036249c4a2894b1276632c1ce93a912e61ec48e789bd12ca0c944a141cd81ee40fc4b089a90ff200dc2fe8bdf00260094010801b31aa2514308897281ef00dc2fe8bdf00260094010801b01ee63540e781cd135225844a2894b12e60e7c308d90931950e7e0098021003600dc2fe8bdf004a2514c6a8973073e0f9ca2683890b0e250cc60957481ef03dc0098635004a008400d861100b62cbc46886c3237e2f84842826891a318440ed896107ce547413380370bfa2f7c00980250042006c4a2893b2f2e6322361c61103b603dc48986c311a1244e4d480370bfa2f7c1f38013004a008400d98c104ce25cc4b08587128a4e9c49d48d18c4e016c31a86fb0026080c45246118c22077a457d5b1093a13fc37a48a58c6a008411b826a8c2303dc01b85fd17be0fac31a83e9004218bc313801b0fb203bc6ce84cf0a12184438e92d917ca05ec0ba88a5137a1bcc45781f5118b08dc13448af804a25e2452d2d9205e0fac31a86390a66189c3d094252bc6638c37b80f7006e17f45ef80130c720094131836503ea0afcc8588c51b72250a134cd1b04d203d23ecc03707ce0facc13444b88963a1c1238ee2876b5e7430540f78fb200dc2fe8bdf002618d41f480210c5e031c07b871d241e0ed44b040f787d2169401b85fd0a661b0c0b285850f4a2f7cc6880f712c11f6601b85fd17be004c01283e90042006cc6a8be101de031c7d389a912c2249c4b2894529b224ea1dac013004a008400d89a912e6249c4b296b5128903de00980250042006c4da893112e6249c4a78971128a0ed427a858d01ed1b0e01b8bdb09fe367226fc8c500b603d414d829d12650f6e12f91e0877712548de426b84d6262c07a43a78a3e52da1b0c58f1f450c962c385db0c12235444382ab034d075e27391aa834f20b41eb40878b0e176c04340f99b5a1fec6d440f581f203d452581a714720f6c9ce95b8834f03d4525839901f103d607a8a1b075a03e207ac0f901ea0e9c1ca8a37077628e207cc0f901ea075c07c83e306be03e607c89f9148503e651c81a701f2291c361832514360d8452284ed09e628f451d8f8101a20dfcb608a4914265cbc46491f286c30c9450d86c31f8a24f426f925714963e54bce936c864b1b0c07a893f127a0c940748a4507f20d841bf8a4909be495c5258f95147a5e7427394b9147628dc2d086a31e4e1ed43ec46c3947e621c26d84e114762914351837f01ea4c2c524436181ea1634b228a3a81f3069c51c8361146e0dfc07a85a714360c945228a4901f2137e07a891922f2621a1b0ca39034e137c50d86c302d203d404583611482234cc5843618336176c7a9923711a223241bf8a4b07ae284c52487bd06c25b02361c16901ea0ce451a808b11a629042ed8f53246e23245258a132d820dfc06880df149228fc48c8751148a13cc51d44df81ea24fc49e84df06721b0c51a44df864a29142688fc50b1e03d449f893d233a292c50c925f24ba43649b4891f0bb216a42ee85db0d021db44568a3d14821b94bf9908b10161bfc51d8eef2796347451f432581ea138427684f3147e28f485e8a3a834f069c5258a3931620c9426f48118eda1fec90a44df9692291a192cfc5064a286cbbb88c9142603d42d38a37209a158cb6080d1119e23c446a8887119a22544658f8d218e290426f83d701be28fc48c8a450ea228ecb499185147a1bfc85d4751a29e4cda26fc7bd06c30a8406f8a45239e28fa192c0f5127e24f488c948f321e291c51b8a3b0f520cdc1bf8a49218e29042ed98fd148a45e4b1b8a3d06b25a420d3c0f5127e24f44079577034e286c07c91191fe2291a0d3d0f9147103e60e580f881ef177cadf40f581ea292c4ea84df1486069c51d84f506c228dc3d6858d076a0c941b08a3701ea292c1da87ad13aa137c52181a7147613d42c694570ea2291426f8a4301ee291c49e85df24ae29223a8c361146e03d452589d509be290c0d38a3b0b1a589a192ca410bb6515a07ac9d501ea29141518361146e137c52181a7147613d42c680f7148e0e9c8348a1b064a28d43a8969f14711d4619996d6864b137c52181a7147616344ea8361146e03d45229069143603dc5238b4901ee291c51c83252f1103d607b8a4701ea24fc49e87151eda5f2a1b0c36109be290c19f8a3901ee291c49f893d06fe0dec5248a351d461e244f995de86c3069c51d89d509be290cb8588c920b629149c783611436137c521833f147203dc52398c71f890d860d38a3b13aa137c52198972e15069e07b8a4713aa16840d388c9142662ac1b089d51e3e03dc52385a101ea10543a885fd02ca30b42c2436181ee291c1b0875181ee291c3d88a4b0f6a28dc26f8a4313aa1d4451d91652e151d4607b8a470f62292c3da8a37076a1ecc3d787a50ade03d449f893d034e232482d92db102e470452486ff148a) (ReplayFast.packedGroup 6 0x41ba51fc0131ca528f60098d0c925b004c4964a3b8026573a51cc0132ce128de0099176946b004cc414a1b80264d2a504c01327092806009919e93ff004c9ac49fd802657ba4fcc0132d2927be009922093ab004c88c49cf80262be24e3c01322392036009880c937f004c9b849b5802639aa4d4c01324f101e60098078890b004c24249a78026570a4d0c0132c55267e00995909337004cac2498b80263e124c4c01317050f6600983d892e7004c5af497180264a224b6c01328f12596009936692c3004c81c49538026466a4a7c01326a1252e0098f6c928f004c8bf4943802641ca4a0c01321cd24fe009903482b3004c0ac493d8026437a49dc013212924e60098f829267004c7ce490b8026242a498c0131ec924ae0098f608c7b004c31e40278026009a493c5e32cf5244e863805b2065231611c8cb4916b3b6412c8d26915f004cc7948a580b60c8c07a423784d609b411b46cd94621b34512484f93fe2c6c50047dd8b4a1f7a3eccc17232a2ee23b4cd53138e350a120cc2d04822e32141c2831c3d1bce41d90128dcf004c4fe86f50c6e1ac49e846359be6090c6ff462f900a0fae37380f4804718bc1f540198046004400f80190c6a251231cc58f074a48aa31ad73312d118be1bd89408c4f501407a432f8f7a07940f483c102e20cba299d44301e90fae1f5894889bf079c0f1961f1a1e03d2132c265166203d2213c1e703c639021f5c05b01ea0e044a043e980261ac433a917f0c7a1d7c40343e78f5a2d3a1d5c62129290dde2e1945483ab004c0f393b2839b016c46b41c5a00e58b43b4880a81ef29642f598230b3e0764575953121d6185c8a0850b14c229745288a5514a64d1c52d40c980262014bdd85eb0b3a1f72062c05b01ea0e14563403780b60e0407a4025949a29443f683ab1271006e538915b1599004e01b85fd01ee006c00985ef004a533c4278961067e031449d8599185103160128013299e258419f8947003617bc42789732922109a012c01b00260ddc4a5402180b609dc07a401392e20dfc4a580130192016c31a86270df653844b0801b07ce267c45240138192016c00d801300420094062982912c103264b8833f084e163c02d86350c4e251c06480250df6254c0e2896509da52ac46588cd11865bf44a1805b01ea109c00d89cf02ae4c5c6e48926838b177c213858f00b603d401b81d509a2143430389271196273c98b4025803600dc1f383eb0c6a189c01240c9803603dc58f94e0804b17b4457401b803618e407b8627039a1e6431783e912da009435594f31e9500960e6801b01ee0fa406486390c4e1e648fe84df1dd1006e06481c512a61bcc01b80c90a1238ec37f81c50c2614cc07b8013004a008400d896d129e254c4b988b52ae907163ec93e7038a262245ad2690e3b22d446c46f3806e03242848e3b2cae11bc1f386272cee4f64a9087491e81032606486f312951bdec3e8b328de70734c62442781ee25b21f4c1cd01ee004c0128021003625c44b687712ae903264b0805b0c6a189c0e680c90dea016c07a8635004208dc22540c98a66016c31381cd006e004c31a802507d2008400d84270de6268406486fb165e09a2379c33f04ce25cc9f98946884f14cc07b8bf92e861bfc71f86f3067e099c4b9896d1276251c2978587089e0ee499a96f52376109c4a746f380b657ac0e689308a6707344b841d587ce3d020e6c53303aa073407b8013004a008400d897312da55d449d89610de60cfca4889468de72cec49380f712da252c03990550dfe38ec09097668a6707342998c6f03aa2f6a299d7db006d07560e6853304ce07544b98e3f00b6004c01080c512c20cfc4a389270de645949cc46f387ce0fac26884ef20da254a0eac53300b603d401b80130c6a00940108627003617ac0ea93ed0c362cbc27e86f72e1914ce299912b12c114ce0e68013004a008400d89732aea176c07b896d246e252a0e6c0f7006e004c1f5802507d2008400d86f3039a25b4aba896112961c747a988d5119e221c42288f10a6622f40f88bf3233a249c4a784d1128e3804c1b45339296258407b896d006e0fa44b288c50dfe14cc4a982a10be238548c28927129e13e4ad448c592ca252c07b896d26865f3c4a3453392ca03dc4b6853307d21bfcbe78bb5128e12cca79471d839a258437980250036004c01095751ea6233c47888c9142624ec4a580f712da00dc1f5853307d212b4b60894701a22f8426784b312ca1bfc4a782a123090736313862f006e184c07b81cd0d561bcc4b2896d129653ccbe246f3925653341c897a72206004c0128021003655d44a3893b319225820e6c5eb2d09071609381192cad03de0e2805b01ee538448986350c4e1bdc01088c481ef071402d891301ee00dc1f3863507d218bc31385011c2a595c71d871d0de61bd424f811903991bce2f8884e838b244c07b80370de61404499953f038924ce4a580f7006e1bcc280891312ca0a844b08ed709e66362379c91301ee00dc1f3893312c21bcc3fc894b12ca254cc6584ed05423b3476b83ef0a0e253a379c627122618d4379894b12ca254c4b882a10d8e3b8a499c91301ee00dc31a86270a1654fcb2b8e3b0de6482408c945304d1244e07b9741122524c602d86350c4e538437d8268922703dcc67894f01ee2fe44b9803701ee2fe471f85fd12c2)) (q (ReplayFast.packedGroup 6 0x384072851903c61ae462b81f503fa07ec693802704d20b9c67d8f550e4a18f449e893b22f20ae43cd876a9eab1a3cb244c578a323034ad18c0d0a321ae462b81f901d2078c392875b147e087c0dd8f549f873034b8e46bb9c06126a35cc0e101ca1aec35c82f098530df41c28a84981b038459ec6e91ca62cf45fed3f504ed2cf607080e503c607ec0138b3d02322f925f6ca83150a249c5434be5829a559259ec0e10dd2394c13b479b85ea1e6c8fc449d85ea5cb48fc42f18c025104175c1e3004e2914027849c82b3078c0ac82eb23f10b9e17882e723f12b26ae38e10936b5bfc37d4913a08a40aa25fc5372f3e12fc59447af8f5e1ecc1fdc9471256202a1dbc5a50fba42e495f43278f162f9419f8a6f15920c9c13383fb275228b2193c78b064e0fec51643278f162f944da8a5b067e29bc56487ad0c060edc59e978f13ce244c56387e70bbe0c9c86e960920a61634c8e8aab01a23e0454849b58f162f9419f8a6f0c0626d451696ed167926d61fd878b95022b244b18bed13ce2d34b728c0d17f9165e3c5878f0b2e14c40b8969700264ff44da4c0d93aa28b49b685d90bb6606455a4bfd95922fb41d18b4d158a2ff45648bed169a5b946068ac497fb49445634bed98522ff45f68a5b06660ce45378ac507122b1c1a3882d15692fb656483a318522b245f68ac524a22b1c606d0c7156a176c91b4bed98522b245f68a6f2dda630c55a4bed86fe2fb45634bfd98522b2407d83a31f862b145fe8c0c9f8703ec9008c0c97fb21fc442905b20fe2ff4a7f8ac698532af4564837f158e3f0c5378add18513f0e1bf8ac7159230a441e89f727762b1211ec23d275531c611e8fe68dcf08f43734859847a31c2191c23d064503d642c80f49f7b08f4a0c42bd857a03d262bc23d18ad281e50380f490e721cc07a4bc7847a2f1a61bc23d186d3eceb7c80f4978b2f1407a4fa7af5203d27d2d92f01e93e8ebd880f49f43505407a4bd197a203d25b5cb6b01e93e768d480f49f375c4407a405b80b603d27c4d34d01e93e1682f80f49f07585c07a4b3f847a2cfa7bec23d2bb13ddea8c80f486db0db407a4233847a08ca7bad53501e9117622e80f488cf119c07a4f6d847a61c2728c23d1ca13d9611e93e0834308f40d04f63afce03d27b0c23d25453d7611e98789eab4a5c07a4f51ad6203d257fcaff01e92be657c80f49e975b7c07a4f45a87a03d279ed27101e9263e4c780f49493292407a4f35847a5182799d50901e92f2e5e580f4948f291c07a495992b203d278fd44501e93bce11e97169ddf08f49234e8d847a3a32770c23d2ab92cae11e8b2a9dbf5fac07a4ed9847a56b2769c23d2b81215e11e88569d4708f4bf74e9f847a52a274dc23d27693a0e11e94f899f708f467d4e7fa5e603d2694cd2901e939aeb1880f495cf08f45734e55847a4c92729c23d1f9527d64fa80f4964f2c9c07a4a3b947603d271fc23d1ffd2e665cc80f49c7708f495b4e27847a3cca245c23d0915380e11e91d89c034bbc07a4ded847a4daa6e4c23d2ed136b6bc980f4961b2c3407a4d9d847a502a6c7d2f901e93626b8c80f49afb588c07a4d4d9b1203d26a4d65b01e934d611e95f291af08f446b49a1934203d24cdc99b01e901b603680f49a4f08f49314d1d847a3ef268dc23d28d5343e11e95469a1b08f4a064cfda82203d267cc23d203133de11e8fc2927308f449c48e7847a239a67ac23d1f4124ae49580f48dbb1b7407a46db8db603d2130c26101e907de0fb80f483ff07fc07a4203847a080a12dc25b01e9097e12f80f48187030c07a425d84ba03d2639c23d1ec502ee05d80f483eb07d407a46d78dae03d2374c6e901e91be611e86f88df708f437d40cd847a0332136c26d01e91bbe37780f48ddb1bb407a41f983f203d2371c6e301e9080610080f484c7098c07a46f5847a1bd205bc0b701e902f605e80f490e321c407a46f18de203d2637d8170c29318e0b891ac91bf237c07a4c51a9d21e4490c4c498f0e4014a8e4b4d969a2af46288ac913ce31248d18a2d06f6296c4fb955098a32f945404c4986fe2b1a5a6c9e7169a2af40ec8c488183030407a4c4997ca2af45628073185344ac5164b4d97ca2af456389e7158a2b240ec807318525ecc5168ae1169a0e4408f935521f530a68568ab497cb2af4a6780c48aa3016c07a855117c93036c0683d6834f235444381a698135fc40134bfd9ea65d8cb858ab5153e5cbc5484bf994861f7a5facab5156e1a0c5464bdd981608fc1218bdc97e7093c6a44beb848e39fa5efcbeb17be3b625f5c23f049e3a6a5f2c26717c32f84126824f1a7e353429d8cf897c33b8412c8cf697bf091c7414bdb828225e415d4bd38d7a18f2009c0131b1d0af600982bc91bf004c46f4bc580265742184c01306112ed600999429707004caf64a15802628525b5c0132f712d7e00994a6969f004ca604b4980264bda5a1c0133205206e009881a9677004cc7f4b3980264a2a1b6c01306d914560098514966b004c9bc4b3380264602598c01331dd2cbe00994b29653004cbbc4b1f80264f4258ec0132a992c6e0099700962f004cbd74b0780265e9257fc0132b1d2be600996aa9497004cbe1405d802601724c7c013131d29260099482948f004ca184a45802644b2481c01312051a5e00986969487004c8514a418026) (ReplayFast.packedGroup 6 0x3aac2644295afb6018c08282951f3a0034136943b008a3d2c07785090c26079c2b685810afe106c74586bd0c2a170c34d86a503260cc431e91c52d421e743b582af150e28846068375161d30368528a62852b142430990091ba904166ed8c3680c7018c8cb80ef0a121a9c10f8294817f02fc66d8c7702090a5653c8a7713b602fc88a40638a12028403140ef852a14241c680a11756018e077806318191c7638e921e9d5b5dc4755c5c11bbb167c30a4c0d91b65db214ac29519ee1424322d31309950a566068613052a119e1bf8ace852b0e341ca8ddd082a3034284822f08ce19148ef8dd50dfe3a3c48d891f1f1a219414a8a31144a28a446c8a22852b477c14a981f13d6277c4ee88d913c519161ca8645181a32361bf8aca820b041464644679806119c39146458a1248fc2e08ddd0f8610741c683cf0c261c9cc5186a524920f2cb25825d04721912754c3c91d893a2e2848dd49ce307dc1364e5783b2275a6eec5090d821322606c5090c2649fc6ea856d0e2661d24e4d8a31e7916ee87089c921f50e3628497e4834b16443d387e70bee179429788d91166416c2dd88bb034a487a12ac2551da102fe05f8c0c84ab0954722425384a609341c64253871a094c6f14c37a99630dc446804925d9376e35b86510df52c761ae8b1c9baf106c347929297db2fb453e4dd5899a132c2b693ae9b871bc424f4c7798ee525c66d4dc1866629c2610cc1f1842175a684cd091c6a09447084b81970252b461a4dbf8ad263c263bd49718ed2f4e3368bd29b6b134c7954d8f8f6a1f726afc339066b0cd45314c819c7e04ba638ca131192214445695f50aaa481223bc0df2bc10b2e23b8c711d6a3aac1658dc098e331c464082cb1b861ca46df4c819d661ca475b4c719d5a1ca4754447788ee1cb439b8dd71dee0b2c78744779e1a11dc1658dd50e62376a23bcef50e623bea144c28908ee35ea1dbc365076d318e1b287dc8c8b395c3228f228cd7180463146459ce219ac69e4641885619143204c57950e2a1453c8a7f1b6a29ea082c107020231ea05fc105017d3036ad7810f2b292cd63a48b34974b2e946404283850637fa5f5c93b0bad2ed62fe96c4974f15ac2be818e85cb0b946f94b999c0e341407f8d5e967b13b42708a989493053c01349a98dfe227221fc65f2e2a5d7c21f46ab93621c0448f88ad2795187e7a98a5687d3415c530419da412426c35540bfa92e56bc07e8d24815302a475f823f1d1502a61278bea80070fa4001819d03c626a435880310be21fbc05f871f262619dc33c88070152343447391f9148a25040f181fb13de187c0134a4587020df452749a980065fb461483e88153038405443e983ea0fa4457d5ff2d760e0c54245ed94f60a8455543e99ec6000a178ca5b14a20a84b6b41d1823209a20cfc8af158102fe231850128a2000c2f887ef3202067c1784003833a0c9c00186ff2216548a018c65d18e1000e0ce8327174e07440018ac3150e0a84018850108c6424454b84f31dad00c619382a13149000e05f819d064e2e9c0e8800303c60fa44d48a7f00621c8453d84e10bda3d0c2c6851314ed00c65d38a7f064e14040748f5908c6646c84891b9006229dc06084f318e257222f6c5df0fce13842f6860693530dfc05f43e987d22e9c457c37f14fd17b6464905b305e20521f4c5ed0bb217143f38327039605948da81c10722034407488150e42246c4908f8d20fe18141f48a8d154e144c423c4e11e850fa698e8a8b22ea643c0a293fb14a902fe0ce8327174e07440018ac1159e2a1405f85ed15721c0c1d182eb9ea6232482d9848817f000c0e88a85017e0df406040bf800606740e8832703c600c45678a850e060a8477340318e4246e47f08e152dc6106c6388a4880072e9c001837d03a229fc0e88a870fda00c40e8819d03c6000c70182eb017e3a32175d089115e05664c08a828007000c06086f104d100c60e88a870fda056437880c11e3e00c4402415983a20bac54180030be206740f181fb03fa22bc28080e91eb2118c70a94510ada15fc0ac8f8b108d056670a856d08c64244280945103c602e41f48a4502b21292457c58f150e0c9cb8f8a7b24ce138448f8921115a41fc9cc860714fa16a44d493cb14ed0fa62f881e30a0203a47ac84631c2a51448be83e90ada211e5da82f085d717c40ce81e30f123d9440387f3026f0d6c4c487da806317442f887ff0f2a128cc4084a4800717c40ce80fb08de0bac37880c11cfe201419387211e3e1b043f892950fe662045c8823b094a007429c87950582548c6a88efd1bba000c09b8031059e211a175c5f11db107460ce82eb0e42074442cc3272a4638da175c1d1033a140407484631c2a5144c8d956f01520bac2c093608f372a5c3808a8a8d731ae455484dd151d1ae627984e11515148e3a394ef0c190fce4f781c08697148c1a5873707e50b9e315846512e10ae652190fc833b072c0ce81e3057102a605c819f01510ae628c8131017255bc972419d81c22cf40ce85ed05720b9c08c96eb04d21294693976485cf146415c87571a4e5c3215cc19d0bda2e64a4f84a4833b0384072851903c630340ce8027009e22ba0cecc0d0a320ae43aa8657033a003c10180c11b1d067607280e1181a07d40fd81e3004e0674300853710b207d413481192e190ae67e18c0d01d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29640e18a4d0736008c52882f1306a0cc452e85a52d761456971913b067a1c5c49f4307838629340e7859f060e298457596ba860f0a841cd91c1123e22b4478830714aa0f9c40c98f714a50c1e381880f01f61c9cb688a53175a297c8d0903f060d0fe60b281cb26de47ac52c86e114a100963808a4d22b6248483f87ed0e4e008c27089832732294c52b8051004a29442d486aa87d341f44e841c3a0ae070c52d83e913ae145452c84f914c2517452e81710f6a0fe496a883b09f2517452e915d0b56248452a907f3026364c5284515839e1454530919d2d7514561ca817107f2071c068944b0386296c1f489d705564574381891f124621944438297040a5c8cb1f43e98386296c1fc817120ae29841cc81cb038e03a415087030e423b020e1c3e907f2070c5708a588387145452a83f903860e54a3241c38a2a29541fc81710cd617540e181cb0f1519ae37f851514aa0f3caff87ed20b2260c52945158cd61454530466b93661c5494845158746238c4eb97fd07f305c40118391078229841fc8a510da62964423866b14aa3c9c4b8892120fe3d4c52b85310b2a3fa457987b90a2a26fc5d149718fda204c40a95290f4a1bfcb238a5c8cd705c41c883c107f229443698a5914c21fb4a97892120fe187c1e08a610fda0e440b883f914a21b4c52c870b1306294c42380230a62165433596bb0a970fdc8458da70a961e04232863c908f05c41c883c107f229443698a5914c21fb4193915d0e06248483f89711d56295439088469d5705c41c883c107f229443698a5914c24574490907f123e23c44218415146a294c70a89d709f25f4c9ee4a358bba54424b8c97114aa141c27d89d72ec6294a4b8c98314a6144c3c5c5ab13ad1b4e53083cf0fda1b4c52a952f123e22b42b3878b12e2147428789d728e2294a4b8c7ed2a5e247c456859b039e464c9bb905114a51b4e0e791a12d850fe61e0839108460fe43698a5526de073c4b889b98a125eca4b8c9d714c20f3c3c583070b3a40fcb688a5f16ea294a369ca610fda0f3c681952f14a6247c31488ad0f161b4c15089d72fb226e452e43f9878229843f6839102e229641fc897114aa1c2ca97891f124222b483f93cb0b52544a4b8c3cf14c2008c37088c920b654a48ae8a5d064e238c4eb84f5053e0df4b6b95ff07d60cc451a88051f2a295c3b6828d14a51b869a480232e164f344eb8a5301d2140423181c12ade51449df802687f329642c683c114c21fb41c88601004606d40dd8c5914aa3aacb66970b1ea64f346c98a5f13ae295c529832707f214c4370846312e13aae1e08a611192416ca94915d14ba5fdc1934c5989b63164a974e9b951e2acc85b8ac09d17163489c42e78c460b9a5fccd8d17f12f160088bc49cf714647ba448185521202738d43304c9370619c8dc09ca3076452c47a389ba1e8a6edd78f30c125b6011896c9baf0464c424bd383ce2f4a6dac35927fd36b602392869b1b44f40114d59a202008a69bc1e90ec618f24c7caf5131d344e15193b6949717f452548bf89b222fa688ce5107d533debde8dac890313c42404b3396662cba64dc5a319353126a91832693935a8c969930904d922861d1941e8bef5bbc79580ab2d4617da345c27704c517de969826a8acf0dfc95a851b22e20f443148aa32c662abc26c85670bee0e8c79045f78376316c6cf4567955e03ecc5b8a308abf22dc45088b3114e0fbc2f0967f01fa493a1e8cbab139214244f0851b13ba104c2af862907a20d741a889d713b2159c1c489ea8acf27748958c4913a6278c0b085890acd0f465d589250abe167434583d113d617ac2fb877d0f0a16ca1e8cbab1392146c4ee850913c218a44ef855f0fce0e244eb98f513c6413c1f78f0507a25a6a4e4c55f247e17045d583a32a7e27ac3f3862913be33dc4ee969b13c2546c1c583891392275a67bcbab0abe54fc4f593a307120d6c4eb4ce595362a9c54696e1260116ee1f78db4832f037c38581968abf2eac2af4237ad464b4c98484070c4608da2afc55f13a627a42cf912b21de2b840b281cf13d6179c1c885bb13c5157e5d587ed0336157c1bd89d70d9618a44ef90c72fb6278c7fd89e099c745c46464a378e26375a2fbc59d20f6201489187f1146d16ce51b89471011159e2b385b30b623daa2b3c5f70f5a159c688426da99609b265cd3fd1ff931f61e78c2898ef3d543924c37981608fc1238c22981b030c7384b9999b632e463e4b0f84d23a6c132479d868607d403e96208ed703ec163916e8d970dfc4f546298b3e42ca29ec069004d0e361bf8a94834b18a4011410599c61fec66f40ef871a018e28480630bd23772031c61301de04140318a8714424eec4ed406380c60414077850915063edc53e4063820a03bc0d280630d962a0a031c10501de29e408280ef0c262a1c08280ef13b604140778a210a720694082806301de142430980d507722a0c53b84eb07de455c1e58d8d1e2e567420441a5820a5f6c0778a850b3e041403180ef0c262a1c4ed8a210fce1e9c3b8853931ca162c83c8e7b24ca22cc2db85630a7a29e40d283ed174629da322c5c12ae50dd65cc837519ca04346ac4375820e344a14ac56d0c390416284810480c71424031810580b633dc769841d1a6e1912031d7db0a12184c0318105052a0284ace8f9d20123ab214ac509052a) (q (ReplayFast.packedGroup 6 0x16c68082591c15076e2d9861f03b60d241f1461f8b660cfc52c45f78e9e09b22f9c6ff28b5156e2ad85b3804a293a2adc9d72c7a016c2ad8e830b532ff4225455b80b65eb402d826504da049c04d8d1a84a7094c49a8239159114561c28a5e87f318ac31985b2814f029ca378264879f03ec446439f8c522232183c3eb29010c1623084d50742037c63881ad1622158cad240f78d8a2272012c0f713ae009450e80d5053e03bc4d988f906fe0df481388511426297c47888c9060a21ac52b8f5314b217ac6a689cd101259b452d84d116590c160778025079e0f0c83e91b114b903de182830714a2009450e80f714b603bc01180d101be295430995e9257229642e0845f14a6269c2ee93cd14be4f24464430781ee296c0778025143a0c1406880df291a2952182c025143a0c1452e83cf00e639442d38a4d01ee296c07789b32cda1bfc38a8a5506fa578476f8a52860b009407b8a5b01de2874011839f0f62295406f830514a22904b61430581ee296c07789b3004a28745d58a5909b6163458a40f7860a0dfc07b8a5e860b0f3caff80ef004a28741838a5d0b4e29343de8169060a1bfc393886b14ae3d4c46488cf114e23c41be83f914a60a8492a8a05185a4b7c52a43f99ec603ba183c30714a60f3c077837d1ec657fa183c3f914ae176c0778305004a0c1c46488a714261bfc50e802309da0e5c0cd92c106fe542c5268a5f258e16941a8851514a90fe607791372d850c1e0118f531b2628d452b8a5100a2294a182c02501f603bc4d98a1d060a29649708a5d1cae5d62182c02501de26cc50e830514ba169cb368a4c860b5f2c077c025143a29840778a5b060a0c1c52884f30e06261a183c025060a03bc52d8a61143a0c1c4eb96e9074a4faa183c305060e232430f80ef14b60c1418388c9146a294c0118050860f00940778a5b14c22874b1297252da603448a38a54860b03bc52d8025143a29841d28a59060a297c1838a5d2b2e1dec48f89231cae23c4443859f2ea60aac38d8a5529a2294c36385e509e2470cb00430794b203bc52d8a61004a28742ce830707f229343da855b2ea629542818169302616fc30a455b860e29841828a5f0fce009450e83a513ae48d40cb8a5487f30fe45298a61060a297caa4891f11e21eb418387e714b203bc52d8025143a0e9482980d10ab6275cba982ab175a3dfc52a455b8d52147491a808f14aa4c8473a43f9860e29841828a5f0fce29640778a5b004a28748c9905301a23e0452a97531cad0c1e183802514b203bc52d8a61143a275cba98a5507f2294427b855b0d8a469405598148ab703bc52d8a61004a42c450e43f9804a287418389d714c20c1452f80ef14b6294427b88e514a50c1e0778a5b14c21c0c07d8a5114c20c1452f87e714b203bc52d8025143a0e9440a891f115a23c472b953114a61b1c27496dd0e8629541ea850b06ca3862182c0ef14b6009450e8a6101ee51244eb40ef94c2009450e8023033603bc52c90f9187e4db45b188c90bba176c52f8a5314ae4cac52884db2e1629544eb82f186fa39fa077c025143a18a41e8856701de294c52897db180e2952077c3d10ace29443148a5309d6009450e80fb074a297c90e8a5501de14248ef8a5722da17da0e1d6cd29fe1564922402587f229641838a5d0b1e5b0c0128a5b038629341e782f114c2456c48e88c32cd21db418242f183860c1c52e907d149a1ea4b6183f914b20bc40128a5b004624648bc8a0114aa294cbce84d52d961db4402837d07d50c1eb6183f914b2009452d81c3149a008c1e7925714ae3d4c464905b22b60c1c53043f985e200945d58a5a860f5354182ca450c5d0bc64eb8305060e296414f81c3149a0e6c0128a5b00460bc453096bb07d628044028a570eda53542c38fb114b90bc61838a59004a296c1fc8a530dd20bc21fcc1c3149a0c1c52c85dd21310c1e89596ba860b0c1452c912b0716297a182c30514a6275c14f81c3149a0e6c0128a5b00460e2cbb1978d14be235406880d9110e29544be83d714ba0cc45a486a50e1e471cbd0430593ae009452d862914b20e2c52f91790dca2984178c1c3149a456c490907f004a296c01197632e163d4c5298a51160e295a012c16505420bc44eb81cb004a296407b936f2a62297c52a8a532cc61b1c38284d70bca03443a181c111d606643f48e4e804b0bc44eb802509da13cc2708a5314a242f452a4025804a29844d9816505e2275c0e590610542008c1828a5507f203a48f588cb119e0704ab78a511f1a23c42e285cf0ba625041838b390dfe294c267912f083a051458d953914ad0c1617889d7004a29842f981650396418415081c3149a0e6c01187050b52168c046899122ea0cc40a286ab14a617744d78305273257d452b858f0a6253f48d78a5d1ff21ec4594430588c2232443688a72396158c2ad83048d570234011851300a2295c2c385db273235dc46586811f1a5ada2d4c70514a20c1c1f4c8eb11ea229c83f90cf0b521812183c72730c62812012c2f113ae070c52691c1124241fc1fc802514a90bc60e18a4d060e296427c82f114c25ad4b1391c10b5617642ee858d123e29545298a51108623c4ad442f1838629341cd830714b20fa452e84f905421c9c1e796bb25c60bc437f8a5501b257845228f6314a50bc601182f10b4619ae1b2851485e3) (ReplayFast.packedGroup 6 0x90429b8f970072111c2bb8f92848300e429892d30cc617342b9856904360bcc10e845b2ebe123c88d407f80fe087401c807f04820d647014241807201fc29892d30b9a21c410d80390a624b4c2e585bf24de3ecc01c853125a615cc2b4845b0a26123c9378c6118da30b45b48b8d0e6e042450b407f858215d42b487df00fe17342df880b048230ec6308c750f8a0b640fa8b04848300e429892d304a230dcc73804a80ff00e403f88d7048101fe03f81f510750b0603f85350a6e0b0417d81f5060700e4423824085f700e45ec98ed0a6e01fc29a82c1051f30dc0fa42418a62302c61b840f048109462b985690a26594a03fcc3b0a6200e496985cd04a221c402d807f07aa2a12128c07f03da052e127814a83db00e429892d30ae615a4207848f0482302c5d0869502e7024422d414b8072013c29892d30cc6078c29a85370aea15a461a8c31186e0a3c5c384910136009c0b9886f0d4e084c5e98bf706160c0a03fc03900fe052c70182c5084614c46158c13181e308c3ae840f0482302c5d086650d2a307c3e286430d1223dc3bc414b981e1ee4611407f987601fc057c0390d8a013c29892d30cc6078c29a85370aea15a461b828f16f6124404d8c1b004e05cc43786a704262f4cc198c45184d01fe2e685bf0d8a202c03f80af05f65aea057c5310072013c29b81f502b501fe02d85cd0b7e202c01c8c0f015e01fc5ec40af985615d42b487df183e1f1459b407f84b60daa01cc251007207d2025c28f170e093c5bd40398aea15a4128803903da15cc2298459015e0904605804b00fe14dc0fe960b042207540a5828f0c962e82147c24d04b2308a0f6c0af0482302c03f85730ad2087c22a82dd0e7d02be01c804b00fe078c2b98569015e30dc8cb809b0e36046c092853d04261162057c03900fe15cc2b480af08b2114c0be8125232e619a057c07f03c615cc2b4821f242e1a9c10984551c5a36b4605823f184e2fbc1478b9a8073094401c82ed015e0f841c381ec87c30f842b485730aa2115422c80af00fe2dec120825918160b7461141ed83da302a2a8c0af04a200e41768551181e1e2c3dcc25d06d70dac605478b807202bc2a8866100fe15cc2ba8569043e08442298bef1eba309c33f8ba1050e302a2a8c0af07c2308c61b8259070e2dea1f0c1f504a107b61b58c0e815f094401c82ed0aa20f8460580af03c647441b58273173d02be128803905da0f8460581ed015d0f862a8825103da00e4330807f0ae615d42b4838707c22e1c5d0825d043e114c108864b9eba19fa1f0c3e104a1154612881ed00fe15cc2b4845908aa15441c382dd170e0f8612781f485bb1d3c71640af86d62dfa01cc03905ba0e1c60583e1185500e616e807f08461ee43ec8bb9182e192c01c888f106a1e2c44680fb0e36023c08d8b5d015e2e6a3c5c5cd0a6216fc130880b0f16308a3dcc2dd070e154660583e184a208fc0fa438780fe53d216ec251070e1f6416e81ed17150e1e2988a7d06fa07d216ec7d903da2dc429d8b8484a315a41f09253070e01044718d9d1a6a086c12885510b6509465c087b904a22dc416e8b8a91c70e1c10f85350a6215d42b488e30cc24aea471d25300b60e1c10d88e4870f0e1c02d88e2870f15a42b984590cae494c1f0807f0a6a14c412086a70d52302c3cf8e2d17c20e1c53e48e38ad215cc22c865703c614d429885bf11c65d7c3cf869111bd238e92988e311cb16cc4728bc105ae30e2472c2d905c62eea471c5690ae6116492985cd0b7e490c40392432d7614c45688a7c8f732e045de82dd18d10946362825117022ee416e8c2a87c3476c9fa804700fe078c2b985690122116422a865704261aa46f683e1023602dc29e43e1a94214c429a879f0f7217342df880b11c614c46348ba907c22d82471c53118ea2b443c5489d90125d7a3dcc5cd0b7e202c2988bb9184660c43ec8c2b05c62c0a03fc07f0b9615cc2df85690f72128c7ad82411816211e34a8ba08f7301fc38d8513092a639c61b473f98da093c616414b96f62ddc13c8b6c80ff01fc02581f52f0901fe38d851300b6172c2df807f094614d4378851108de14c439f95bb301a2ee460b8c2b05c6052a39fcc2d03da2e3203fc1e30a6e15cc2bb856916d601fc22c873f043a3e4a3c5c7fb15711cfe298853703ea52fa38dc5730ad2115410f84528d77093472341cd89da13e44ef40218d7607340104701801a394a09ec071105604f44bd81da8dc31b8454484f513bd1b8627784e713b90d4e02d8353040502ce370823f01663b9a370ce6d1af60a3c75046bb80b65e3c446430f8fae16141878b408d5734d435d43f182ae62f2038c2ff1b66076a017c42f07e200bc03845a98b52419c2728aa88b53419c4f2453d8aee15cc29b853c8ab70034c7545158d6e197437d424591ae09da121d70d04860934124823f1bc24fd467f42439bee09141218d0127ea378a14dc5a91c81076e355829b03b6156c07d85151a221a2a28ac5b30a2a016a355c1db0b6616a402d4349847e092471e429b83b616cc02d85a904c9076e2d9835f0b66016c3558e0303b6156c14d86d30dc2367410186210c461a6cc75801501360834115870102fa0d22380c05b17c252642a846e18b66016c35586d30ab60a6c023861e8da7394c00697448d5716cc02d88d71149187e39f8d2e8693))) (q (ReplayFast.packedGroup 6 0x23c41d1980d23121b2c81f85eb13d2186c3d3965d13ba0d3c9ed89e12eba034416d489d968a5f544f5903f13d1223e1bd85b290df167c2f496d12326186c4f0920d13b90b3672282cd1d4d1b7e29a8bdd03ce1adc31e448b8bde552c7428143178e25fa1a4c6e507d6011c06680990cce4fd40a1888d03c61b7c01c86a72826023c28f94ed18ce122c20b894684870d247214203808e080c311823d0485052e4bd814a827b539c09e484799923ae40848d38906b1664a3489ce900724f48e647f789e213bc55e47d9885e3a723ead2cd27991f06bbb8a928ebf1d7c3cf47b98ea61cb419347378e723842396c7371e923d1c3968edc8f4300cc5d2479994f22a0c5908a7c8f2f1d6c3ab895917a51e36bb9894f23651cde7a68ee30e521cdc773478b8c5a18944a38870869f142c28189dc84c70d3c3c593b104c51e2e1a782408ef318a47704081810209a23bbcc47127d1bd635b86f4890f29fc2438a808ec32adc5358a291566169c53e475d86fa2a0a30fc3e10c3d1cfe78a82e31b9d1c6ec7c8a6e826f1b647b28789026d1b0e3618cdb1e2e10bc78e46c38d86332c2188f188d8710b436146e78f021e4431e469f849a320a349c24f04b231ea344c1550b320d5223ac0411a6911ce699847308ea3c0a342c3511b1d199e37280208b5b43742d68d788ccb1c9c325c7211e85152e2ca854b07ee1a34b79459d910e5f3a214c6830b2210a22a8c19b144105560aa8a488a7b2b0c55f8a8f0fda45a225dc1652851128651584ed14490cd66e083351505121e5318a83327229da210c2a1158d107e0ed8a5a87c309341278d4e87b30f444f642f787ee554a164c2f70592296a1ddc7c10ebe1a12052c027014a3eea1dcc7910f02000431e43878b4a0d94623436b9e3e1bc494a42638bd6167462380c90efa237a067c263019e09b219ec00510b50c3e1688ea4861733443338cce86072a0453c84d714f50bee55784dd1529095612a824f04923972179c6b11279065e1dc819685831db431742bb93e624aa147c2c905ee076a128c76112da092e000879e815b276c0568a7884831ed42ce87e0827b04f43cb81da83bb24f440f41a1883e560a0c1c5a51639052e17c81da815f011c1a9405f86b64d6a025c1dd029602bcb9f87b10b3a06840c193f90096170c2f492e100be1dfc3c6894f05da0bcc0cc87e1255209a4a3b980d1b0e316c1bf985483331b2c4ed405f83064fe40d088ae8097060c02582ed0306012c132826d01364b843fb823a809716743d892fd029619840258fa90b3a18540c193f903420774057973f0f6217fc50482410d261aa458f893b049609a40238ca904a2149c24385d7033206d402f828f004a0e2454a8aaf146240744f5428f93e260346c34251a9a2031a125d2a90976638a120c14b0faa02bc330877f0b3a06840c1804b05ea090431e8a090bfe092a120c62b0fee2c7c10f8bd304d2011c4e781928097060c9fc814b015e14d4c5c804b0ca630cc5e9975f051e07b2025c18302961ec42ce87e104820bcc0254241b1720bb40c1c1830b3a1ec4a8a814b015e5cfca688bbf0efa24b20c1c1830b3a1ec4a8a81a1015e17fc1b287e112e6090449d824baff64ff2120c3650b3a1ec43f0973f25c240ec903418384a216743d8951503ba052c057973f0b7e14c429a98b9258a18544a7833d03060bccb5782c11ec6149a0c1d8b90b3a052c05792c5067a173481087b12a2a19e490b825103425cfc12582bb177e1e24113818304810aee37892c884a316743d89515029602bcb9f86e725c61df471d893106ca0cf20d0c0af2e7e1ec42ce805b07b20684a8a86e68343016c057859d167e4a740ee814b0f6217fc4528269186e2c3c330835f111a068404e87e10d2617a45f541dd8576077412842bb8bce5eaa128c59d2e7e42a41288bbf02961ec415d81d326de3ea42e192e125560eac3d082ed05e61f84954844b03e90bb60f68e7085775ed42ce973f215209445df814b015e40844b994250fee0bcc73842518b3a42a40a580af2e7e1ec43f785eb07b2200c8d892e30efa468caf18e3b11be0cf41a783c284835e8c2d9421188c2037c26b928c82e722b425c414ba5623ce4bb580af2e7e1ec42ce85ff02e60d6c10e86930d3e0d3c58f81ed131214d484982bb061e005c00e84210e4653440a541ed8d7a1ac413241738d523ce20a5cbbf04c902be01181e703c65cfc2ce8f9909be09941dd8bbe81031af43a9407f8f6a0d440b485a50bb6161c7a988cb1f1a40ac5f3853e809717342df8661113900e604080390436087493781ed009500e60fa8039009e198c040835300fe1fe429892d30b9614d42b985bf0ad2380c3d0821d04360944937845b1f66123c61680af0b661ddc6348b8b16ce317c084873713cd02be4f18ab5055629f2040c081015e1cfa040c0af0072013c29892d303c607d494085cb0a6e16fc223808116d61282057c0af007214c496981e30a6a07b436e8965012208aa057c53100724b4c2b985690426084422d848f009e36fcbc2873f03e901fe29880390cc614d42bb807f02e6545c05782fb0f421e6417a9820815f00e41208e0306060bb40a580af18450bee01c853125a6173478f417385f615cc2b4817285f701fc12085310072198c29a85750ad20bec3f0879885f714c401c92d3091e173488d42c18072) (q (ReplayFast.packedGroup 6 0x1e324d2c7c10c0619c44d8835706662a4c5328b6f21f21694ab589a51519275e1bf87c0938b00841e249b1871a1f024c1c7890193363406443578f82260c3388a9306fe0df45d98a9506ae234454849838f82073c0ec8a2313ba2b74532837f17662a544fb93bb15250d5e3f68983039e0764511835713b9260e5478983218e458c546498397661f060108a768f37188c37682011ce119c65478671152a0e6492e837b0bb600943c6d0c7151919c64e28a8e8b2f1a941ad83ab83ea08b21b9c3a3034f3d4c14f81a686e30e8c14f983a865b253454a8a9715260df4338429395162a442cb88c913622a5c465886306fe2a549a186ff0fde0f043de8a91129a05c4545837d176627cc1a081f507560cb46d882a1072a08143c68af9052626a4546837306e23fec5444597951e14f41c68a910f824e64546894d0c022a2cc638a970f361fb44c18a890b2e2eca4d8d05b1361152e46489d7158a147c55f89692d9a3d4c3048acb156e17742a58aa093af2afca558aa10c1a3d4c30484e1156e176474b8aac937f0084863888e935b00840d181df074a203c1e58e1e934b13e40e6972f13b9250e3d887170e32250cbb7494b92960e02493c2a11fdd245e0108a849227008454048dd92861f6a401c8dd1005239e73c842f1ce51cfe39f82d913f5237617082df1bbd200e73482e31b6d1f861bd81da8703076c0118701070219c2380c021115d1bd636082688ce30facc9846678dae020231cc16902c60afa318c02114f118460b1814d0325175e27684f3151114f635c8a911556136c55e44678042223a077c80f08ce008453f895d06720cdc077990d14d9119e0108a7f15861f0c29e85d70d020e8ca948923110e31cc23383d68baf00843d3916b14fd14f655f87a712ba15542c5859115662a3c0e58a3d02ca362c02891eb07222af454e8b0b1551119e0108abf14fe18440108ac30f4e29fc23385190a1a147c54e8aa915d22a3a233c0210eb60fac0cf42f9853200842eb807305f22b0c23386310b660ce429e86108c6307d430883eb0c5e33f43138783024e1e5a308c2a11579119e46e82f98bae0f8c17c84671cf60fac402876d0c210be61f182f90bad18462d3837b01de431cbce923714ea2aec1a181691202244c0a289ad3079175e01081a303be0a64b8195670ef626941f185d7159e52441a68a728baf0fac402876d0c720a7c4f6453d85320e9404582f906f603bc1ac81f5045a1a04353853c8933008403984990bae3aecb5488b906860b8c2d945d7893205a4198833901de0be404581f511a62c34559914b153a2a3cb1d98ac8933126419b82f914d912661d283d7122e12bc0b08a6c879700841e442f9874a2864a4892510f4e48042c781a305f20f5431c876d079618bc53943cb80420d341e48efe85f3022c76283d707960cc419c80ef03ea2c9c116831b0d025a2417c43cb80420f2c76243e38742008419381a305423aa21eec27711ae187a1e6c1e303ce26a21b1c7170e3227e2187c30f1d850d7e4a3880686a700841e1433f9e023c1c23c8d3284cf118497441a1851a0b8c97d4183af5a0c8a0bcd40f03420552018c0311cc905b63ed87e10f66250a010d3cf004103161f08d2e8167175c3ff8f34815f26245218c6280b706045c481750cf500de3498cc28063093c1b140218042016c2258ae70c3d008601b805b11ae016c720827700421254059816d015e00c431880c4816705b402d8e2702f209dc72080472c7a084c72a80b282f319440b6805b0472394c37a8d1701421d3c10f812f017e18444f540af8cba016c3ac817906a602bc0068d1d04ed05e601086d503b619740b686c500b6235c13b8497093205e4a098611125a2a520bcc05b07c609dc0238e5507ba1d640f18f6d31660fc4133818323ee27fc0bc418380b62e240c1823f1a3e239c62641839af639b413c8e8682f30e441e6833f03060fc45608abf1586249c133416d804217c402d8f7d02da3a34380829a82db00842f8805b1efa078c37586d90cce04dc46b8277092a123402d827702f217c47be81e3140a0d7cb1e88e3047e30b4338816d0c62200c193416d80b619e41158cfb02da26fc39046718c5a2594338866d1ece131c35c832682f326a40fe835f03c617c460589d722f21b9482c963d1f2a0fe450285c90d1e1d4cc5d867702f231da502c5f1128e24c43c1880693af26a41af8c0b2c7a05b41938b5300b524c64a38931223505b60fe81e30be217fc3f795e3100e1b643c1893d0c7a05b440f49d195061a0c53b49cf86b24c624dfc4632af126be345849504c926a6720898684971884316824a932347ec53e49878de209924bfc76d0f2a240455b497391c625c6472842d196e08fc663492d91c6239421588f79dba08fc74e48e59d9a08fc74948e39dae08fc74c43d98c524f3c1ec861311c645c49fc89dd0d8a277c49289e114022cc44d489e287b30f644ed48e38d964f3c4ed48a58c3e6274225489d84da0994176809b2ea121be2e892908c931924a9b96fa8d0f19e4343985d04d518662118b90869f194c69b43218c2a049c30c42db93da0f443018b4d0b3e17ec0e79189301a227448f88ad11e20b6c4ef85e92da2464c437861b13c2277406884d12db216bcb6397472eba1a044f485cf0642418ca3390070d090b6e4f683d10c062d340e7889d123e) (ReplayFast.packedGroup 6 0xb0407489db0546213c00c89170fd2017411986c500420d5c48b42338042244c16080e913b60a8c4278019122e1fa402e823306af067c45785df2e622bc446588cf1506244447887b106b61ff42d288108467008416080190466067c01089490032245c2ef89130d8e18c402e88af0ff60d5c54193432e4240a21abc16501d603b407487b12ab2169412b91c5081a009c1ab84bf06ee209a119c021058203a407582331226276c151884f01a2006448b805d28a6067c457973103ea23541358845217d0b0601080d10032245c489805d0a7a106c3d188a71192543c0cf42b1922614f4961841a8467343c587415986b21092056c7a90ab9006601080ad0fde017480a8019226e17bc86a82c10b66511c1bd802114c6244c54182b10d063be200cc021015a44ac3f787f90bfe181400c81591226276c15186870c623d8c11995dc8d0f0084427805d08de58dc29686871e55181601087ef202a02b4895805d0f861b8430286830e362fd419b877b2c6e2a7c1f78f0506b220f23bdc7ef22360df437846058f860b0402e859106fa3d8cb1b8f2d2d726094483907f0ef62a7454f979d0c091dee1f793cd15651b8605687c305821fbc2ff805d12261a0c370911b0de208cc47b46e180ba58dc3188f2d0d0f0fbc53e42c18fde4ec4b47415980421fe400c815881ef00844a440ad8fde017407b90cb1a9a0df401093f90d8a5dac3b687ef1a9a0f640d09179015a29f460a8a7881ef00843fc80f700322a0cc01838081ef03dc0d0c7ef21aa008c50040f78d0e46748bc805d2f3a068427380f714fa29ac1be87a9066e18bc3b6993e83431a1c8ce91790c622544533837b06fa1ea419b802507d618bc9eb876d0f065b2cbb984d10ead03de07b837d05820a3207bc02101ee06842d940f78042252437086ff0e221c3438a89f9083603dc40246e18042252459886b9ac322012343c02100ba46745368a7f0f5225745009179153a164419b8ab306f600949eb837d07d618bc3b6878321c65dcc7c688ff0f9a1a043a9455d866e475a20dc02114f50ef60ff826c800700842ef8605119e23c427986ff0b1a1bdc57687430c621b14060800304d90e3684b868684630dfc00cc01904622b2c8958abe8463012c20d8ac080330064565846700ba46741ca87ef0bfe08c41be81f5071908c63f7896922f228045508ab709ce0a343b688050c5e254cb1c82310532235c740438d94e201742c68ac5071a13cc6c982a11542232446596d71352229c7c683310466362443890c713d225fc55b8819028a176c8998aad17b63d5c5eb438d8bba1634273860711aa221c4658f8d158a41c419890c707be2ada00cc05d071a00641de841b937a119a1dec94b02ca16943d88ac714e6364cb9c83c106a223244f588a710322abcb5d82b51f9a47145af890a871b1ec41c683811296460c4b7438d804205942d2839306021ec402e858d0bfe0a4c210896f158e13cc6c996d71192232c1988333114e3e342d9837d261e07d48f8825713d62ae440c85db22662abc7ab858508360cb21abc1bb300a2d7a196c943163d0a4e4de829306660092149c0210fde0e4c1bd85b30f12201c2ec860911aa221c1eb8981301901763e0805d06ae0a4c3e1837f06590a4e54987c1071a1f041ab894d077a2804546855d1446467453283370f5245e454485e105260dec20f880d27ae2a3c1be8d490c5e17043b687832d965dcc2688b331c1915761498a9100421b8435c855d03460ef43e0894d03be2a544a5877b15251b8635c87c10aba2a3c1de805d0ff245e437089dd22ce0cb235cc9b10f82157454783bd22f224645458305151115765d583d9077a184c54586290f821ae454a855d15111ae601087c107b20ef43098a8b01ae5b04428886503461fbc61e8d4d0dfe2bda1dec05d152d0d5e548829386ae27743c68a8f0f820a4c532839b2fba2a4c35c838c85271f043c683bd1446017454b89b10fde4a4437f83c123622a4c1ab89dd151e13e4bbb88c910c61c9c14987190e2e05c43de82ab129a0d345e78fcd040a0e541be8297176603444fc8f3312150ef6010835713ba1e3454784f90f82068c0ef87e115261ae454a96131192284c9bd83a1077a29940358f708fc31e341ab89dd28f62a3a3c6c78d0f82017454b804b15260d5c4ee82ab2b32035453289d7152a1fbc2f595e3139a59b436284d10dfe537cb60478d9446275c8958a9486af26c41ab8a930d731f0402e8a97137a2eca1abc7c113ae2a541ab8a230f861c9c0458ddb151e169c1be8a65069a2ecc0fa8b270f36496c11643578f8226c45d981cb06ae2a3c02e8a970fde25343c686b90bae17c470a857316711e363e08357151e017454b87ef0f1a1b147d68a8d27322334461858f129a523c53296690eda2bd45f2917b14291e361ab8a8f0f82017454b894d0f1a2a2c074956f218e0594a478a8d20c229942ed8941066e1ea49f7868106b20df41d5478d86ae2a3c3e090c7151a4e64a77892686af17ac0e990f280bb26c402e8a8f0bd60d5c879467186f6107a02ec05d0f82180c33889b1129a2a4c54889c70fc101763e0878d14462ecc3e086030ce22a4c2d283990fda253439389b106ae431cc02835d0f12275454692cb303627742ed858709f252e49fb8a650f4a0174149478d8f821e344d289a28f1b00844d885b316de)))) (q (q (ReplayFast.packedGroup 6 0x68456596cd1192177caf4845f2791065e29683a1028e2ab482a96d3156e23240cb892110a606b406a89e9046a01742c693cd2d9a0bc655082f1159508d60a38aad0b320234a5841ad835a06ac2ac96ce832f205c40a85572801051e29684a7028e08d455f8357158a0bec0cb43578742037c270870515de06b45b28b110ac616dcad242fb8a5a08d455f8147060a2a848bc8c8c855b136c15642358a5a051c1ab8235158a146c314805d265e2a8211ac357028e0bec550850f04690bee25489e9028e0becb2c44a986ae051c28e8234832f443c5668173832e16e40b94357b03e0d5c0a380df0346129cb93435786ae2b143148aa109b22eac4f4435789ca135c26e89e9154201742f49140828f129c2968a2f06ae443c3828019158a338c2538a2f06ae443c00c8705158a12a437f89690dc22b2c598814689532afc29683570e0a2b1451784a7221e006437f84d10a3e14444f48aa1053e03644ce9763119223544538845240a12a40358c8d0a5a0a7c4b48b310fde47b45008805103e0e4455b876d0ade160c1eb8901066205140c94357945e16ec2a583570c962b121abc4d10c0a2afc3868513154214b41ca82a1146a0d5cbb088d50e8a221c34083d726a60cc404783aa8e1b14b4393871b09a22afc25389e90a5217c42d597610e1a2b32325c605157e147c28889e90f1a2a822a5c5bb157e14b451784a70a962b14270864b191a2afc302871115421dd44f4878d81b257823bac52d321e4d4a388c52d0be21384bb0870d924e1b14af1454b8b762afc2a587751542135438d852d12d23d0c1be93530e221c343bfc9f90c5d1dd68bc871b95961b861bf852c8a9714b451785bb0c0a2b341d19849124241fc82d852d157e2b3458c8aa10c021b8427189e9157e18044b48403156e161c2a546e192d24e6455b840380a2100a302cabf0a5a01740ac84db0b1a2b341d186048d0f163426d860598b2540c30645bb945e5f9426885bb0c0a27a406c984b286e01742878aa08b7728bc343851b046218a42dd805c8d0f22b448f88a711d613442968a2f158a18144f486870a1e01740ac8413159a22844938b450fca1b1488d8aca8d0f27a45628aa10a5a0364b318acb115a247c45388eb124e1b149fc94628c0b14b4517851d0a2e01740ac85bb9542340c566417381be065c4948ad90b6a21442b081728abb037c6389372846b08d402e453d9ef20172296c021150512fe5668b6f145d121ea448e1088534c7c02e435789da5634a778a3480e7008403942fb9162215447c423383ea22ba00cc02102b2006454282311502000c0258a8300ba164434189490b3e05940e7934514c61ea41198a7b26de5b449a489db301a29e427b86c725ea450c53e83310d122bea119c02116121c144ed9223313d08c601080030c2618a40ac804b003201745428a7914f6616c010935714fa438c45988a7328e493a0acc37f02b2000c00c934514e5056600181cf004200641bf8233157208c43d4833700ba000c4578357158e1a0c86288ff120a3e3444b82fb13d6167c4ca8aaf2da2056455142fb80ba1ea49b78aaf05f6104c214953117a90d5e0108019115e0dfc1198ab900060174314861315462abc1ab83d90a4227242dd4357955e316c8a4806b139d08cec2d80038042006400185b304660ac61c1891684670084447800380420ac40018019185258141ab823288c70f7c53e443794063e821abc1f506b24c3c04581cb0ade08b443d8be515fe267cc05423386b2008400180192c0a0d5c2318233056210dc1bf8a730726607221bc021086d118e1ad896086af00841ab843793b600640019605086e252c1194437804200640cf805d122e5cc446688c3119624442ef87e90562298c61480031f4e16340fa96050f861ea41ac84371ce21b143748b350ffa54cc3b6989931a510de31586332b6a5a2c09e435780420e4402e8019033e0ac4118837f14e660e44f54329845a05f403842b18006006415842c183ea28ec13242b180420f041978171185222bc1a08db103ea3e141948bd10c7908ce0108231150502b67d383411b6224ea001c02100320174001823106fe067c56384f30d0602b453993430dfe364c46788f108421d12001c0210466006448b891300ba0e140cf88af0b1a177c2799485119e23c4001980d06ae0b044cc82b106620d6c24342c180421bfc4c0838f15050ac6010805d122600640cf84f3122e1634a4288cb1222177c3f48385115e08cc001980d06ae1ff43b681f5119e23c44cc94e70c5a18ccada8e710d02603c88582b08007008400c88af122e0e1402e8233033e07d448984f30b1a521446788f1119624442ef87e90582276c001899906ae1d1c3fe868113a21db41ad877486af1b143638f83018218c2160c02100ba006448b8233033e244c279858d290a233c47888c9114e177cb0288af070a17fc07d881908360d5c4cc84370ada16042bf8573083a51d425f82c10ff62bc42318a82897f017448984f3122e1634318852d30221bda231c35b102110de87b84cc86af008427986ff0e2e1c648c2874515061a041ad88dc8583008402e84f30032245c2c694851192229c40c841b119a22542b6857f0822107416084370d0227441ad82570fbe1dfc4a7835b08c607d44cc964b04490b062c0856d00d60d644698193028a2642119c0211226) (q (ReplayFast.packedGroup 6 0x16de0108f728ab30084357455780425fea2a5c0212d39050e010814283bf00840ef452d80422b5a270c02114fd136e0108a62893b00844ed43c980422bf21e3c02114410f160108ada873f00841e340718a1201043ab40678232031a031c02117d90106031829500e201043a485090b82131c2c080670c1e064c1ac8021052a17ac457406397560084314850900821d246ea80671bae0a542f597e500c622bc010868b185207d2038c0410e9214242f5806723be05f410f822100e21a94110821f1f720a3a0ffcf1b085a3c8208bc021305d019e30e861b0ada45ca020c0410a121d6408b82950b8207fc113806723ee0c4411641ff80420a542f585c30082527408b85090eb21c4c358862923be184c32e94c70c7a1bec1e483c5115e4dbc93a81ff093a0f645af80be852b14246ee41178c520104acd850923be5a8c02e86c30042184cc1740418082142426d811703c609841cf87791282048c14a8bc889b700f428486290dc60e7c091861d019a15b45e4404180821b5c37184db0a12167cbd98615030e05f42e08071051e546c69b44db80820fac119c0210465010628486290a5a136c0f180410eb21ac4389893909c21bea26dc52d0c52152c35884db0d15152e28487588a5b1974bd644e183c60fac74687f10bd627e440344db8df60ca646b83ea856f1e9c3b885e30fce4894942424181b6017208bc5090482045c091861d0c8a186a120c509073e0fac36b87590e265ecc0c38fa502fa3f64194863d051e090415b947e833300840cc44bf897e1b5424b98cd04ed12fe30f84bf04ca124467c8756897f124445287568953008461444a582ce2d3a240c6bb2ef911f62d0922e886b14c401c84a4840724d41018d088103234401183eb0d4a02045a443c386ba4b3c8c1436380422a1a184c02124350bc6046805c85c7161c9134237b1be18ba0cbc45700b905b613b861f11f6345a0a3c5c10ba2202206ec93f100d036e7188e290856388a06ac35b02d900ae3de8171233100260048147155a62340048147155a14b44f4829f005614243098629159a2a842b3805d09d63b5a015c147155a002406d8503158a03540048a2f0032073c0158acc81ab2b1429689e9265a008429689e9158a036c06a81a3028e2ab414f84c1185a3b9c3818acd078600242cf8147155a14b40b487bd176a0dfc8e68aca81ab14b406a83a11b2214b41d08147155a13047928703159a47b464640db8012167c0a38aad29a2036c562852d13d20a7c004859f028e2ab42fe8aa109e2306c70381cf145e03546c0959d032e017406e83ef156e179c632962902ea590a0cbc52d13d20a7c56280db0d022a8427880091c0e073c51783a1032e01ac06a8d812b3a167c0a38aad082a477cabe4197908232fc0afc09100b9036e562852d13d20a7c004859f028e2ab4bad805d09ee3b3c70381cf145e03546c0959d01b62a8406e83ef085e2adc7fb8cbe81bb017427b8d8109023b1ca528f8881b700240a394d1155900ae8ae8021028e2ab40b293490012036c2f5861b234201742cf96d1154200ac4b4891b1f1a286c2d980dd156e569cb148689029e0d345af975c81bb54e417190e281b7051c55680090b3e5b44550852d00562b14566870305422b2c5a286c72136623448f97cd290d00ae004814713722ab200dc0010579002600d8ac5157e051c556852d12d6259c38d8197145e0df49a9837b218e2adc2c38f53095a23244668a711426225447c9373209a27a406880db01ba158c0af8e7f0ea22a8402e85d707de4bec21a802b0011065e010801b158a2afc0a38aad0eba065c566915d124241fc51a8d931ea62a8402e8ab70de235520cbc0210a5a2afc00d8ac526a61d741ca82a1028e2ab44b480190fde10540cb88cb11aa233c7c6888711e20f5c19882351542177411b934328da07d40b285a30122431c3088d2d238a2adc5af80270b0e44cc184957f2e0a539211bcabf00362b1455084ed028e2ab429682a112d21bfc38c87170e8627e48f742358fde2c8c1b18870832f28d478f8aa0803700842968395032e28bc0a38aad046e03a44f4829f157e08d455b89691ea60dfc46488cb11aa2b2c3ae935320b63e3444383d706620bec566801b309244340b889f30dfe1e9423e805d05e22a8415a8a37178a2d7a23ec147155a61ec2e592de85f700648e78f2727ae24f2178c1f507bd08de55f8235156e065c5178147155a06b45668f53119a2254464905b0a5a0e8c3938147155a25ac4b39849221a1bfc38387090ac21eac88b8c0300ba2a841468e8b0c86230211ac0210a5a1d749a9837f15961e5431741ada91a00620cbc52d032e2adc0d681a1191906b655f852d159a26b49b68147155a14b42ef85dd05e1065e0d18abf097e2afc7a988cb113e232450985db0b0e065c37f8147155a06b4565937301a2035495c948d13d22a8402e95e909ce0fbc146845f08f906b60a38aad12d21fbc8bc91cf134e59b4550857f0b8229c445e975713d1065e55f8147155a065c5668715035a523459180d115424dcc50988c91ea65d8c55b823513d106b655f8197159a06b455f8197159a2adc7a988c914264dcc55b805d028e2ab438a80d101aa4ae44f48aa10a1a57a427383ef08d608dc79441ad957e01742c681a115965b344648a1326e6034406a89e9028e2ab4296805d0b1a) (ReplayFast.packedGroup 6 0x5d844ce874507ae1a041988333201e02442d9876d0f1e3e4cb8d8ab885df245c1cd97dd00121ec427c860301f6077c0ac85a302ca3fa48cc8ab900720c949cc85870bb616cc465835d1f1a400489982ef1a59035e48b896f0006072c51885a70012252c5638357155e48d402e8d931192284c84340d388c2068c5d5859f0006136406b96c110a222b4b3c924f096a104402e86ff21b662e42e18b470a9616dc411407980122b041cb80030b4e29cc0698079155e0df406f896f2d82284c63888c915463d4c3748d29160e2ae203ccac108ba01e402e80d12d82284c1be88c91a524f3455140d3872e000c0048acf05f20df424c407992de57a42e9846b06fa1c047d180d300f10e5e56083972c122abca0188c92e1658cc02e45258546000a1fcc4192b050ca667382791a150c1e6518d631c1d020604083290fa64bfa040c7c101021b4c1948787060e5afc02e93050d4a49243e881250f310c1e1fc85f10f821b4c194878900461a94183875b168626dc29243f986521e24011878507f21a5a3e0c6d306521e240c18e9f0c3d1b4e194878907d61f040c186d304ed1f061f587c12f590ca640283eb03061f0413b832910091f06c0193f4848726341e582428f57078c0f386268f4b07d473847a38b4601723cdc2ed0ea507fe0ff8cd28f334f8c652478d9c2238a439d8e308ef70d747b747379c521cdc71a4779852a01cc25047758ae600e44dd4247886210ac66b824719611d9622b805d192610c42158c908d871b0c0cb475d8b1e162c559475192aa017238dc5db246509d613982751b451c4664b8d99085e3692386c8e7195d1b2e763842f1d9d1ace4b287650891122e37c8857128e122a22cc45900b9135e59e8a9d09ae2aa2355c2391351171e2e381430d5519664a391208c5f060c309d4f50895175e2e186b3128e26d22d4c51100b91676b42805c8acb32ec69080fd1afd158e1368659045d0dd609883750005155e1368fb50d1504ae0958c79000512b60b28344893b005404b834487b327bc1a2439980460d746c643798a3e01721a2d56f18110c2e1858ccc85b7173456a41fb804e07ec4bc42af8b4a155c2c242939f8e0172117c26d2c221a2a0d4d59b00b9066e29b8b28804b105402e4003893a0a4c001802505b6274a012c29313da000c1bd802506fe27ac1a289f7001254a44908853123a225448d88770f4e0df43f6839907b211cc0cd90c70686278c297858b035206ac2b181f5095a593c3b68bcb055e0de4117898713be50b42f094e313c23dec02e44ad8332614a1a2c29313da27641a28add13a50d1600182db0527249400183d908e6012c004837f06fa0dec4f58f63004a0bccbb593f90fde277c86a87930f060e443b686c5148e278c4a7858b0bae2784726985313a63ec48ce89d8846b012c00441998d021a0cbad805c8007066424e8467046a000c4f290c713c627b414997df22c611ca149c003093a279486389e30bb627b491b8008846b000c24e89df13ca431c4f185870bb627b43f683991ea652e492e88c9119a2764004905b112a1e2440a88130ac208d402e8e8b0d0221f211ac3450f6a000c82198948007127400181df13a624944f28235129600246e385a722f21fbc4ec966d13be1c5418289e0846b279400181df13a611cc11a805d1b2623245098293210e2762149c05d2f8e364c46688951186232c7c688c9142600246e386830fde21ac4f185db052600941a18425209a277c1be85652ffe21c2149c3392d9108d611a93db13b108d62d3800906fe12b44f5913713c5000e0cc87ef202a12744ec81990c2611cc4f2892500060a4c2ce85a9039a0dec012837d04690a4e24e9137271a0a4a2cec49d13b20024bbb859d11a9184e24e861313c606843654613893a279449280030bb606648bc919d1482277c4ec8009066e1ea41bd802506fa0bec317899313c1166e2cd805c8a13479c02e4473852a279a22ec71530f610542e584b2867f006414a833f08ba643c20f445d8706245c8bc81a119350cfe14a867106fa3e147d1851f282607d422e8f451fad0a564898473157a0cfc193850923622b142c78295153e17743f789630c12232450988a70c265d5437f870d145a41341bd8563083e4b1c4f98aab129e0df43cd470d864e0cfc8ce861388e62af419f83270a1246c4562891314de0dec2d38613083d142634483270a12184e516990f0031142648981a306fa0d4c14a8a9f08e62af42ee833f064e431c4de8343156a2b142c58f5311963e3404581f516962c9a239d8af067d0bce9fc976b0cb2435c17991ec867f2b1c1bf8912852b244c193837f0ef62b1a080d0a1052a04040868d86852b25d46cf40a988e60cfa038c5fb18dd0106038804101521c3c73840a997560f6414a80a90a12010405f958b04d10a5602085092b3d02a6386862929ea0a549b785eb0082184c1e5898d015208ca386c629111a0a542f582328e13073c30d402180422e72383c0210f310b6e01082da8917008424545518042154225dc02109750cd601083348607008418146e1804261522d9c0210b651b560108c568d7700846af45ed804217b2357c02131a5067e010819e8c7f008431f4689804220f2325c021172d1916010881a8c87008461e461580424d5a307c02113e1181601098468baf0084c06429180420a422ddc0212c09))) (q (q (ReplayFast.packedGroup 6 0x174bbe842f0436321a03cd673000500c62f88031000622341528d2e806300c405685f1030601e4a7a8801089501e62f785f10306201496994f5069201744718127019601463a78798806302b426f80310216200430f40318bd617642f780ad010200243ae80ef0c0e232445380311a0a17ac04080090bde17c42ec851f0a1a017403c8051157633943858aa680f32a94c1f8a9880a34bec14681450eda0142018c5eb0bb217bc056808100121d740778607119217c4018807901ae051417183ed28260174c1e984f25f6589414c8d250a1a61b2077c0ad0bd6020400480ef145601cc14c8d2502421434af88cea821720146a3874b166103be2f5808100121c9c0778ac3233a0cfa06bc0790062051405685eb2a8a0fb42f885d901020024a098159246e60f203cc1cb0bde29f451480ad0bde29f42f58ab30be22a6c14c8d25060a14345534031806201e2056c295054e121a03cc5ef06fa29f2018c03100a317bc2f88d1725a61da2018c5f110025224018861307c100fe06b8079007e2b3c0568a310462245c0b2837b301216ca01fc0ad1462035c03c8917007e2b043148567215a49345ea8e22807f00fc557810b14e61eb448b896f0b562c644e0927b00062a8c490805d20fe014470b403f922e203c0568a31021629cc03c896f035e000ca10800902ca0c242338165300a1dec835803f16bd06be06b80ad146225bc51c40ad821602b40858a7301ae01e412b8ac10096010495a8009155e01740d780730005095e0d1810b14e6035c48b896f0b4e0024322838083e307c4118410b8e0201e448b83412e05035e03c89170842384203fc50300b901e648b8079159e01fc53980d71462072c0e78003158216ac557810b158e4704b1396b509f2247c2c685d90bba210c4788860821701e4567807f14e6459406b8a31039e2b0448b8079159e01fc53981cb0006508400485ab155e3d4cbb1970b15722a8c17b805c81af01fc03c80ada1ea2b3a046c1d9000501fe046800303b22b0403f805d122e02b427984e7158e2a8c1be8d28815b023400181d9158201e45678917039643e4518408d80f22b3c48b80ad155e02342d58ac0811b02b4557808d0f6a0d4403c8acf122e073c51897532de22b1a056c08d00fe01e456780d700ba010456384f7039e28c43da835120f223ac05640d780fe0174560970b119e23c427a808d0f6a0d4403c8acf015b222c97f868121562b1a046c07f00ba01e456789170012023400180ad1462073c56084f528b902b6046800300f22b3c00487a7015a4a9c55740ad922e01e4567808d0346077c001800900fe017402098a7158d02360048079159e245c0b481d903962b0451884af05f20e941eb8339011616cc4698b6f157101fe0b48079159e245c4b785a3015a28c41d2807f00121e9c06b800303b2023456084af05f20f5c19883390b66453c30888d315723d4c82a88c90dfe416c21989c1155d035e48b8079015a28c456780fb03be159c5638f792ea60aac5518aaf09e2140c76b407f922e01e456780ad1462168c0b487b500fe000c0ef8567158e5d4c55784150a0601c203fc7b5015a28c40b4891712de0764560807f157201447f48aa3060a2aba03fc0d70b660764560808d015a28c403c8acf122e415403f870307da0e9c56340d783b22b040468351015a28c42d18079159e245c4b794f7229e184455c90550dfe1c2c2198aae815b035c3da80ad0dfe073c56081cb000605a403c8acf122e0e8c2d58aaf1fd20bac55c40d7815a1bfc0e78ac10396000c03c8acf122e00241d183711d1e0ce449085b3278241fc70b40ad839e2b0405680090b1e01e456787a70396000c48b83a30b560dc45578339164616ccb1993c12f3a20a456340ad839e2b040e5800302d201e456789170f6a02b406b98130b562aba06bc5b3039e2b040e5800300f22b3c48b853106e62ae2056c1cf1582072c00185a302d201e4567891712de0ad48a785ab155e10548cc8b5f2c9901e648b80d714e601e451880ad001205641e092d52d32401c80140ad922e01e451881590b46073c56081cb0006035c53980d303e22abc2719777119223544538845015a1bfc62d829f2dce50e425b811100d62a8c20880ab0a22042c5a340ad80f228c406b8a73122e05644b780d3078205a494889b306fa02b20f8c71510de07c2069c5a30f7a05a42ff9343130a40540d985c30b9a00ac939407981ae29cc3de8169122e095c06981d9158201e41be8ac708420d5c557834d011630b438081f511a62c9c116889d041227d4b3381812331034e12b8009122e0e840d180d714e6000c0ef88f90b3e21344288f8d1086219447896bb0686034c563837d03ea344c5578199064a53445514325922e0a7c0b484f127164e943a3806b08f211ec36888d3028a2ae42c5853e81a7245c0208629155e034c5514257922e012c560896f12962b1c1ab8aaf0346077c2d280d714e60d443de837d011648d402e8d931192284c9b980d10e0235f412b861103ea266c58b822e81af245c06b8ac103b2073c025800314620bbeacc800881af245c4b780d7053e1084001894b039600242d38a3081af180c2ff891712de035c07d81df02b20bbc563894b001225f4442907f1ea65d8c55c840315450bbe48b860301ae03ec0ef815902ca0e6cbee84f900120bbc5578c5b0e0a) (ReplayFast.packedGroup 6 0x4246984091811e05d496987e3009e198ca768fc90b2a078c0488013100d0246047817f0fc6013c33194ed03c600c404887af0fb9028e02d8946812300240a297831171023e969814f0fc6013c33194ed1f9216540f18039011e00541aa821d041e0fe4bdf8d9b100e053c2ca80152f7e0fe49ed80310baa1fbc35f826907d642b4adc8091000614a464e8b5f0795023e96990c7009e198ca768fc927b61f8c211843503c600e401887f902aa023c10e8365041e05dc0518261016e529424e9587038a202c001830706a60ec42e487f1128e105c0c293df1d7a0c2c20f830f05a2040c6ad40a382ee4f6c0a78595006204ac050809f04d20fac40385c90fde251c65c90ad2b7202440018529193a3e2c1e54091a7b628541cf8282811f078c96981550fc63f2401c8f910afa023c048812b013e028a048d2cf2f9200240f187f30fe22594c34408fa5a63f242ca803925963e440f18155009e198ca7693db006202dca52809d106a561c3f987f1097626344b283d30456592c3078d5c8073010c01c809124250146298857d106a058c052826a80732014048986e806300e401880d707b900e61228239036200f402880030062023c1e686e513521bac24a8497091a087c23a821b0b8e00e4c6e80991d4604dc05987ef00120c9c1548e468073087c01c8c0b00ba08fc2e785cd182e306c2158c20836306c40188f7c8367172c21a849a836301440d898e707b906c613b80471d1a078c02881fd0896223424a84970db228144b9862d00ba259422b40d790121fcc11e844a819b38fcc32408f911a0146066808f01ae406c02e80510246049c11c897281af035c34a808f01ae19440d883cd036628149fa41b383621aac04741b1811e035c3288241036606c40a193f50af5090601c86de8363032c0d841b3811e035c3288427128d06c60188ef281af023c02880cd024e048c06b901b092e103c024865b18ce4bc42bc84171656165401885d71de5060e659842b086232c2085ce951d2210b465a40d780a203340918127015a08fc22b805d011e035c0858183085a08e474a418384723a42085c123047e231206bc123047e049c22b805d01ae10ac21882391961035e0918127047232ca056c45700ba02b406b86cb197d035e2158431197902b622b80ad00b90336122808e817306c406b40ad9d9e33042168ec8811f187c22580310c5e02e40564051811e01440d98322811f5c34028c1af019a02e472980cd035e125c02881251352087c047892d00b903360d78051024a00f41ed8e410cba023c10f821b2a660902028c1af019a042c02840cd879a2caa065c047030501460d780cb20360174028849512e5014602881af019a011c31a40519c8206bc05c805110ae449c04c8097013a00c49fa865d02864fc47ae89471f9e3a14190877480a3449c0d780cb2036014402e40cb835e032c24b840f0092196c59580cd07b6027404c91270a3e122a065c1af0216090c06587f30fe239040f189648197090c32881af006218d40f193f501961a545024243806206bca4e84572726046c24a851f10ae08e412180cb0c69090e2ea87ef128e070432e8242819700e406542318492379a0e8cdeb049238220e6cde90492381a0d7c1af1a1106d6040800883673d840188dc910163434ab292e71b3a513c2ad41af91ae61920acc48f2e1d042e04d8e5282033cec2178f2a81df3d1c66f842f1e5d035e0d981b51215032e02393f502863bca062c5772ac102b667a880880e718c427784e0806f000c3fb8a9d039a2a7a018c0730bde17c40c192d30062032c06b803700ba031421580ac818b22d41268bf2806f17c401881830bde4b4c03980cb006e03142e085eb01ae342408e84d124b2135c3ad829481af01cc2f88031030617bc96980cb006e0314a7a81232e1900de268845700ba00dca7a824717bd032e03985ef0be2060c9698031043e032c02e862f006f02b421680370d261a7a056c0ad049a096476540cb8306087c06280730bde17c4969803109a217ac2e09413231e0a5400484d7263e49648488d2703a21de2062c0730be2223430f40738be2060c01885eb00e6000c446807900ba000c26882771c5a516413b8d27020101e627a84eb153901ce0c188010be200c42f5807304ee38b4040800900f2087c10d848080f309dc2688c8080e7060c32e85ef0be24b4c01885eb0b82011ca7a8eef00e60d2402e84d112e2087c496407389a20a5471d84cb09ad00c601880730156187a039c031015617c4400807900e6345c10f8277043638b49578481001101e601880ab0bde17c49698d1680e700c40558d170062093403980ab0be23b3403c82dd04ed01e6018824d100201cc05585eb0bde17c413b8ee9198e3b74716842f01020174004851f2f0661ac29d88b91c2101ce018824d1dad00c603c803100e617c406540738be222342e2812702365b1a018c5f100f2223401880c50196049c09285f100e653d40c140738be217bc984888d11ca0a6c148807307860022065c8e304720954a7a95c8818b01e406285ef0be2012489240c580f217c444680310bd617bc0c1804729ea0334746844b11c64e843628801024e47240048073078a28a45128c010a5901e603c80c4815b348c1278d3e80f301e42f585ef0be220046a382771a2e0b749698e2d1a96350c040851f0012)) (q (ReplayFast.packedGroup 6 0x1322123c913048e121e1bf803e81f703ecc5a448181f6617a23dc0fb31c10e9e07d83a683bf03ec29440f381f603ca09ac0fb03bd000e09a8002825b04b400141318262000a099c13300050c3e187800286170c2c0014085810a000a1bcc379000501ee03d800285e30bc400140c18182000a23ac5190005117628b800288b7140400144578a1a000a22ac50b0005046e08d8002824304840014127824e000a08cc1190005114e2908002823f047c00141298252000a092c1250005074e0e9800281cb039400140e781ce000a074c0e9000503860708002816f02dc00140bd817a000a091c123000501de03b80028397072c00140838106000a071c0e30005047608e8002855f179494c402180420aba01bc779006d11463858686889b0d744a1444b80621dfa1cccc93032d08de018823682db00c40b640af873202ba128c251265111260188a06857700c415d44478b0e1c6a222c00d0939110e3408764887b0f1432c424b84964cc21e6c3cd126110ee2f898da85cf18dc173443780621b32219c3c30eb5109e0188bca884700c45234421806239aa0d9c5bf0365106601887aa882f145412e42c980621e2a158c37b056105d60188174851f0a3c164436b80620daa20ac0311b8510360188cfc881300c470044078062189a201c3c5264d1006018892a87ff00c437d43fd878620121fdc0310a650fe61e2911a87ef00c425443eb80621be21f0c0311a9103d601880f480db00c403643db80621b6a1e2c0310de10f0e01883ea876300c437643a7884614aa1cfc423080d0e5e211840c86e7108c204405d88b601721abc45300b90d2622a805c867f0ffc02e432f89f60172195c50500b90c96222805c8647111c02e432187ee0172187c51300b90c2e283805c810b021402e4309887a0172183c43b00b90be6353805c85ef1a8c02e42eb8d2a0172171c68d00b90b761fe805c85af100402e42d18d32017215ec6a100b90ad6348805c85531a7402e42a7889a0172152c45100b90a6e221805c80f701ec02e40898112017214cc59500b90a5620c805c8523105c02e42878b420172141c031131d09c61e68a4a84d700c47bb419d80820672131c32f1705096626e85ae84af00c43d742558062237a124cfbd10e5091e4898a2d0062091c40286f112c60a542398327153e5dac52387f703be38a49ae8be2848f0c9c3b6837b083e1e0c3c98789048e002455e8a2d052a11ccacc8a6f12c617ac6ee80311ec6091446f894f0cee0b1c5a88527176212ca123c7ef21aa00c47b180092f3a163c30488cb119a3e34461966914de59b437f8247129e07a40f189c3068244ca123c60308e603ec84742458062291caf141018202336a000c5990002283c15e402b80ba3eac001401980560062121c5732c9909063de83c1104a1c6438b8019006227cc4fc892b22f6072415a914f16bd034e00c80d311d108f63da817100320f0420a85a1233213ec283953b018a50fc94841d98d5201720dacbd11ce106c602e851d000506160b887bd268640542e185cd0baa49ca0bac26313ee008a0b9c0d71449053e28d805c826f005c252412f836a00fa045c08b000504260fa843682071f943f3803f0062353207fc4d92bf1017e00c87b10702168402f40d78e1605ca064d2f52d665f4401f40c7af56000a05fc0311ec502ce2d2866a814b143c02e409f8aca027c081810919d9027e63f80ff191d027601883fa812f00c415e40918e721cac75b4067817e016e0978002803700e402792d31f92198ca76801b0aa61e04863859500b6064c31c8bcd0b65016e01c804f086a4b4c7e4866329da006c02d832b0072078c0278663086a4b4c7e494ed0036154c02d809100ce578c13487810b2a5a8483a809d0d7a4f7c04b409d8072013c331843525a63f24a76801b00b60874af187b8812f2dcc3734067813a025c033409d806205ec1078553043a016c83a81e32afe027400e82bd0b2a3ff409380c6813b431c2ca8031004e266cc00809d2b0e192caa5896d082e54ec33a87b8812300e4027843525a63f2433194ed0036016c2ca81e300623fd48d7818f031a009c107808f04b6561c25d8282811f09a40ea812a80b7154c3c081e300621b6c13087ff1256259420b805b174e3fd48d7930d031a04ac013820f013e130c33f405b8aa61e040f180311256105c86386db12ca097402d8dc51d0e023c1078ebb05ae16ca047cc2f045639bcb3782870cea3b9a02dc5530f02078c018892b0b2a1b6c4b284170ffe09741f5805b041e05ec051808f0146024419340a38bfe1eec2c2409183961492047c5952d420e7c138405bad42064c11581652a4e19e41cf83b1064e3c8c3988f2480374b4c027866329da3f242ca843503c600c43f1808f02fe016c40586db00364a3c5fc405b82ea17243f986b30145006e04781750fc64b4c027866329da3f242ca843503c600c400d844517120af440385c90cf5006e96981e30cc600c402d83eb003609840048091011e05fc0ba814f218e013c7e48435007202940018473025e27f426b8c550062165465c82bc814b03ec01b85b30d762fec66d405b811e4b4c331843503c600c42fd80a500b60af2052c0310072078c7e492d3218e1f8c047817f0192201413086db0122076400185b30bf605d421a987f089225944d08767066a211c5cc82d1021e) (ReplayFast.packedGroup 6 0xc1c191808f026a18040b2858525ae1d7a047d31b031e058c04741778a2619842a48619053605da009c3c5002620121e6c3631156106a009c9a90cc2004c01184d3135205047098661070f0e1c1e64179ab720dec92f8362802716641e288050be214c44d48031004619843c087870a0e02ec248854d02aa01f40b383c500460fe41e685c9002619ec0bc80db0cea402a283c3c504d10b3e6e582cf1dd513d60af84dd85220bac22c44d3a81e0d3e4a383f882ef0fe401187f30fe2251c3cf877705221ecc0bb953a828317c41e28141038a11cc2898fc1027e0fe43f9883b0be2511c0a085a9065e1d8c1e28023069e10d43da890309470a44a9d443587f2172405f83c507f617c43cf940f0ca63e7c06d434f82821e8a173c023027e262ca9242718be20f142e58435094505061fd82e70a2605042f883c50062008c1fc85cd0fe60714bbf8fc1027e16cc26e843b0a9a03041388081141a134a138c247074e2bcc138893f069e198400486831bb20b7c73144dd878a0fe42898fc1027e5dfc17387630046197c1e680130f7e54ec33b80da85cf144c2d2856b0ad217c41fd944705ce3f0400e84f50cc2137227ac25107f1139620d8d8306c5137611d89a882830f1440285fb00461374298977f1f82050417383b889bb17c426e8a0d02ea511a26ec5fb0be2134c23287f30de5134e3b185bd135112fe1ac815f07550d761ae898285f30bc417c83aa877b02f41de44bb8b36009419340418082091a24bc1d30c2e170407484c90b024dda00fc01f0022193426f442d88a6482a1aac355004d0ffe0b380770ef50e2e1ae9805004e054c041818c86eb3d4c4658f8d1202438c0a287a3206e1b4409a82f0854f1704956426f8f46057c0c9425383ea0d64368819302ce4dfa110c67717fd0746148805c821b091c22c84f708f60402083c48f0815036e3968753048d011e02380db1c5238440e8824705f20934086810704070bc400141eb8a0e17441fc41d181b600dc0ec878c81b700dc9048e2901b6091c279901f09c1043e1c584e081b7011c06d86e9249200da06dc037241238a403c804712b21a940fe80da806f074401b82471c52011c708895905f2043c6f981eb1c6a1ba408381fd1c46193c216803b194a3efc110970283fb102c05e81fc821f3844714821f03ee3294087842d0006388c060840a83d71b14aa081d1006e091c17c868f008e25647088e2903d6099413682531c4611c42168ca5043208846fa8e1b04f20b541018d6484a738a4024839708161bf404b80c1049f13d40cf41d1806e07441268047808e3842126c2470dd21d6a11fc63109a6106a0e8c037048e38a470881d1008e1b8c083810d000607f406d82f0821b38a47088107048e07441e180470dc61d6412f8261017a37fc086826f05e237d4299822d23a61c02086c40b01b5041e0878107021a3294c7d8d6483c3010420d419d86fe18c201bc78d1c5200dc71b87331c2100de0f08737078a38a490584d70e4e002401b93b10cda53ac0ce82f1046303a4099419d89f213942788a99033a2a720f0c737007e1e34126872703c2547cc0786b50461078601f878d1c5211bc70880470e6638dc336823f04a637cc0f08e23092e0a9c12742539c22011c10f8261049d08c65f88009007e08c43938e2909ae583c263823f0049093ec828002849b1944329853a847f002411887271c5213dc27984e929d62a743288655097638d2118ce290dfa186c30e85c10bd215b42cd868309ba13a47188a991536131c3b8866d1c72194c0ce42038c921ab4bb641fd80060bc4041840a83a31e340e6c75b048d011e02395c7047238fc1ba4047808e3424b86809b1a3a2fc41a580cd85f2091a023c0cd039a011c31a89350d6e0fac1ff869b03a1011e06681cd047e34241018231008e07f4205423f819a073401884170cba6194023840b047e37e4215842d1bfa087c64c41cd80620734127823f1c4a105c6fd40cd819a093c11f824d1c4a37ec11c8d04819b094c0668d092e1a026c11884bf048e34745f84231849e38ac710821f085a3282066c231019a0dd2118c253092e08c411f8553047237e22a9c42b047237f2118c21f194a10b471141d18cb6074421582308a97026c326453b9c6a1fec71c4533991204ca22bc457048d0d2e1a5852d8eaa091a295c02506160d22294c3790a4f3e8402d452585ee091a290c02506564e5a284c14f0a11147e1ab803900b914764a784c6825f3a3cad5812e8a37178c950449d8b36127228ccc51012d12ee36286c90975145e0af84588a2b18a412341f18d02076435284f52e165c1c12340d383e2034a289c3c5100910e62c6828d07de1db421c86810d0912be12382f7095d0e061c082468a23165c123450f878a1bd4201450d86f2065a220c169024e3dc49678b790881142e1bc82468a0f00c406084028a0b03a41a2450381c20d12280c24708a6482227dc65f072d13be3d182f1031d13ae045818e89c7252c12344c38116611225dc0c1093d12de1788132896745e412344af865612960128356893b06c430b4499850e1236012805c88e70a64190854c864f0174abd8348848f1a244898327048e00244de8486848f091c19380d3091a2af4489847314de0dec20f837f007e431c55a8f5311aa221c1df448d9226091c8958486857f1d9c15f448b804a))))) (q (q (q (ReplayFast.packedGroup 6 0x28608380b50646054420781590016003405098a90321028624781512b7a056408380a1064617f4183829b003605940f581d50b0907ae5e18be905be47142d941d5801e4714b5085b3057e5e8a0a8c107067e14c4050848f016a0c9418383230536006c0a885fd044e08b46cd864d062e0054235964a82a3041c05a832300363e840c840a1816a041c191815102b214c40838323016a123c0a883250536006c0ea81eb0d1602840798061044d07ae05a801b020e0a6c1918325091e05446cd81d58322075400a864c83ab528c113822d026a18041a6816528e90546005800d0092096a09fc313063a052a09cc265081e1a2a05ac10706160de419283230036089c05a82652366036a05ac0b50cbe041c187801b06460de4192822702723f5ca4e813f2a3e1ac433c86e6827f041c0f5832506f2580c1234139801a0124190868a816b041c191801b064a089c0f58379061607e45ac813905fa04fc005800f00920ef4345812b212e02d47f9949310b104fe00d810706460c94113949d03d60de4123830b02a204ac05b81ed003607e409c82fd020e0c8c1928b590286089c14d80170a6e04fca3a41519b36155a09cc1f9020e0c8c192801b044e013409c8d9b00c21a2c13681d502a2056209cc107064607ac02682e500360c940fc8b590286089ca4e830b06f20a6c09580b70416005c09c94748417013412381ed804e082cb0181ed0e3d0b962bb82e683f3041c191801b064a08b411381eb06f2091c185830f0b660c2417282e903f20992174c5b31bca103c18682e92b4257f2184c68b04da3ed409542cf9892309a0f5c01b024e041c1bc830f03d604841858325064609b426f868b044e46cc2118c491e9233847338dab059e35420bbc1770e010bfe6d982ff0b650b6e1bf86e0820f006c16d8309020e0992184c2db0036012434542db8612012416d801b06435834136430985b6006c7cd8b5685ef11ec1d380ed2ab50b6e006810700360b6c05b826c85cf15a499c978485b7041c128c01b1f36094216cc01b04d9041e32d8106859f0254c4442cd971a2da407e8bb08597352c6d280fd19b90b2632f84fb08161e5400942718e060d8a12dc0f30321094613682650092152a02cc0a100b203ca125c819083507e68d98c2483d7049c136865b045d07a63188e2f0835074617581d083c313040ef401b83ea1c04009801a83b70cac12341b395ca06420cdc0150a05060e3ef83090b0905e61bf841a82ef05e40bb8145304200220bcc03f033e0dfc2238a7c80cf096ca29806682ef00fc0cf837f247229f20b1c02304a9042e085819682b7053c123410b8306042a039c63100e613640f04141af3a48da05fc2f706561262057c0af1de102760f481e7013a02be1b483671d1102760f481e71de1024614883072ba901b60cd8026809f1c04009c01300da013c1e295a2809f004c2f883c50046013c1648fe3013a1fcc1bb86631ce1013e00983c50046024405784150806119437384fb009e09b2057c09100da18a404085f107c2076c00983c50062030400480af069602fc387837b09c904ee09a8e28817f0f1400980af069600c406180910be201b41f080230dce13ec9ea8724815f008c329834e812301b4011809105a20d3a048c06d0026522a036c013078a02441a5851300da02bc4d480bf202d01b61e2801301220d2c33b824700da002404782a32ff217c4a07832108e615141ab40af878a004c048834b004602bc2f882c9305a46e404e40af804619841a74091848e023c15185b300260f140a0821d02c602bc175866d09ee358404840af8b66050410e8247011e0a8c0b18db9006207e400983c50366303403685f1004610f44a380af289e056ca61813b1b762d6c19a871f0121058e018814103f2023c03682470026008c0b184f705d610f40578a0c82c7050410e8247011e0a8c2d9806d0026008c758833505b23b54506824b015d05061e28031181a091c04782a30b6601b400985f104da050405d84f719ee306c1668c1d1c8a194c3b182e705be53ac3cf93fd0a8a36f20a0c031017617c41e28cf70ca6008c175834e815f17c41e286e7142249da048cf1101223c24758408f802607aa036c06d011e1e1483a8013078a008c988814720ea17c41e280310806126c0618b6b072e058c0af92d6811f16cc018802305923f8c3f98989076e0d9405781f912f501b600983c50062008c1fc88050fe63f6c1bb87870f0a24fc06194bf0c3211f452181630945004e04783c50062050413680bb0be2004c1fd83f900da0b6a0a0c08f0b66144c00981410be20f1401883fb07f217342e497a302ee186494a80bb15a905de0a0808f0b6605dcbd183f90fe217342898023065e10d419087910a8a13d404b41778a261e140a08e13070d023e28980130062096c33081f7011e0c3c0bb808f08ea091c18785130cc2004c018825b0b661db426883c500121a0c1fc80bf087609441f68179262a24720bbc787072e0daa047c0310026096c1b5803103ee004c12d82710a2619842d9876d028213441e283ed02ee023c1cb90750a8600242488629048e1a0ca83891d059602fcb508178859741d42d98023043e086c16582cf0d7a0ee419a44918eda124410d8bcc892300242c896a1066a12443e587c928561a0c2594491920e41fc306837b09c1023e052829b0642) (q (ReplayFast.packedGroup 6 0x1254aa08493018602ec0478061026a03cc03e8027017214dc56a40f3802e0fdc06184952a8202ec1ac849305360fc40fa8013045a1444968814d004e1e740fa87a50c66581c09e406187ee005c24a9541046a030c05d808f00c22b94a5183f7002e02ec0618013092a55040fa89af06b2124c14d83f100fa009c41598052c0e08ea030c26b16aa03cc0308b2684d712b403e94a280270fdc00981f504d50a6e1fb809881ab1c9c06a42478e4e0a6a09fc13f048d0bde39382f683c31c9c0f0407380e6091a081c103048d04be097824687f31c9c220405f80be091a1f5c72708f50dbe393836e81f71c9c07d43e9885a091a1f1c529048d0be617c8246817f02fc123423d8e4e08f20efc72703bd0246048824687c3148412343d18e4e31221e2c72729d50b46168824687871424123410d8e4e04321dcc50d048d0ede22982468103020412343a78e4e158a1cbc44b048d0db61b68246871b106412343878e4e0f8a0d0c1a1048d08de11b824685830b0412343798cce091a09ec13d048d0dde39387f685f70bec12341ad835a091a1b5c72707190d9e3cb82468297052c12343038e4e0c0a1a7c3d1048d0cfe2fb8246865f1034123432d8e4e0faa195c3fd048d0c961e182468647101c12343218866091a18ec449048d0c5e7d3824686271c9cc8b430f9f0a091a186cb35048d0c26bb9824685071c9c1414307ab46091a17ec72728350bd651f824685d328ec12342e78e4e6282172c72714350b8ec51824685b71c9cc0742d9a7ae091a167d1cf048d0b3646d824685971c9c244429d8e4e57f2142c727090909c63938e2c84931c9c8d9423589fe091a119c6d7048d08be3a68246843f1d2c12342018e92091a0f8c715048d07ae387824683131a9412341878e26091a0c2c68f048d043e3ab824681f31b8c12340af8e9e091a04fc5ff2459005e1fb80170dde09b41fb80170402013a00bc017013e07ac268808f00b300fc0cf837f2c26625c1e34017811e016427f82470546005c7084059802e023c02c9651048d016600b83f70132023c374910504d2641402c96c6813f0fdc04c836a802f0fdc04c836b007e023c04f8247002e07ac26880af09c20d8c13885df089e373400484db03e2455a057c3f701320dac243409f802e07ac04783f7013213fc1b5803f06fe138420d83630bbe101204ec99109c1005e04781eb026a180404f8559013a2cbc51f84c12556514c1d380af0f4606141618017003a03ca04fc3f701320dac04781eb026a261407c8681021e027c37482330f35027e04c83a70f46181409a816502be0b3404f84590e0215fc1ac81f5188208a2087c681065e13fc1238683001216943d892fc81f3023c0f583f701320dac087832f09fe091c15180f9030e3b7207cc08f021e13fc12382a3065e07ac09a83f701320dac01f816509a2067c2dd87010bbe1634be088d323c61b1437f929501f207749709606830f091c151813502ca18040c4817d030e3564616870127fa0cb4a75410f811e07ac1fb809906d600fc10f86e9045e043c0c8422f85b6369210fc3a7043e057c165421f854a06420f5c62909fa17a40478247054643bc3b5416d95ca361a087c21f04d903561238da501aa1a0c11a872081ab36a46d287291b55030674987d9196d023e0f5808f00620f142f880c10132636a047c03f06fe05b40f5845d061e116c23a8247007e26bc0f3808f021e134420d84e1016a177c1f482ad01a2037c1e383f70e020304136812b04921b1436e8083033649842b880d5001105b638083f703e9023e117816d046605b411781f5011d08be0f5845d061e11d4123810f025204840b68099135e08b422d82272366049c13683c5050a1b142688247045e1c441408f30850b1a0c004835b0e0105b60f5812708ea05b2058cedd1d9a34bc0588cc684ef0ffc1c5410f83d6116c23a810f0d8a091c340845d09a20c3c1e2803f045e09dca8788cf11e21cf438285ec84ef0a84270422f807e1d1c47a907f2a1e067a087c10f018209b40fa81eb08ea116c08780c104d24aa4136822f01324a54187808f04ee0a1413685b304d24aa410e92e10e7e3124b968daf1e2509de01f85b30cae0024a7587732076087414e422f845e09dc380429d9aae31247a74277821e07d408780c104d908be0f5810f01320304204808f05ea09b2087c68103d611d4123830f08ba1344018803f053a1b243a388f520fe543c08741eb859e08bc0f582770c3e022c71f805a83d71ba40f542cf845e05b411781eb059e022c7da805a859f08bc28782330d150afe02d81bb00050a6e336920684b700c463e4251a14e0d8a117c3f70181082e3d182f1069107e62cd834883db1f5c8de41eb85b2127a0eac41d01ce13220acc759048d05461718246829f46bc01341398cb619541a540fd8c62106cbf08362816b1c1420d4099820e02840a7824703620a8c03f80a5064a0c8c14d801b044e094404c80b50aea14c409c91b3239a0b3a04cc65b0bf608bc024840f0c9a02642f38fd0816b02842fd801b020e0c8c1928227053608b41838317029e091c0d882a300fe1fe405a976b18921c8476d8e491dca191c1708df12aae271476040b5820e02840d8825107b617ac03f80a50bf6006c3ff80cf0092193404c846c80a3059c19f8050814302d4050825081f3041485a80fd01f1) (ReplayFast.packedGroup 6 0x8cc03640c1864a0cac183810f04d21af44fc40a5802a028c05281e303ce0c8c24340a5830a0ba41bd841f058207d4052836681470054312862d0c76028c0c480cd03ea002420f80b1002618c427095d7070629f404b803e817739f4739847108f239dc0938d18816318cc31d862d06fe0dec01f8397083d028e00a86330c7639c4036c325007e0624186806d001102860098099003638cc29380bd0816033204ec30f27621c02033c01303ca005418b8189019a0864004809d064a08cc057830d007e019c08b80bd081607fc1bf83cb03a6018204ec015042601f4048c26d024e043a036c11700d901f610082ec80db0dfc030406784260864293401581160052017c63109aa106a00ac013005e005403386330c5a1894113822d1ce20c9401f85270472046405e806d00fa0ee4056810b06fe0da4361827306220e644e281f1047d01f600986330c4a319c2058295004a02448fb87f5063101b60098e7104720c94113806d18ce102c14a820d16b21c02036c3b9015a09d4085402f802a142c1db812702420284345826d065e087c38087111e62028c05d4015818200bc316801500da115c0938121013a09a4ae980da80db0054060801b039a0974130810b06d20352030c01300c100be060807d005d0056009801b01820ee400a83210202056401f81f100d9005600d80c10772078c22b8127024201f41bc809d0e22189431685350fea1edc06d80ef04d20bd411d80b1002a2ffc06182790e19030e2ff820f25ba549c0fa8585083e06045e640c1825207d40e683250e0101f600981e308ae04a428583b7024e048404e826900fa107c06d86ff06f618c420d815d09c102e620d870b06c50276285801b043e097479880c105161c42033c02f024e5274345832f00fa1c02017d49d005e02e4338402f80265274318802f05d20d2c176801b00ce02b4085826904e604641cc84431b4211c46ca402f802618c4a4e86210c5600bc1a58e710612061c00d83630836340c1dc402f864a1c04a4e809d0186045c017801b04c2035636182bf079500be1b18325044e1a2c33c867d0232319c266802f0e16106a061c621293a0c240ac40b9813a0b0431587a5064a121a04ec30f00fa04a404e86bd061218f405c803f064a0c1a05cc679030e04a405c825d060d00be009863108360d8c36a8d03005d02e63f4822506fe106c1b182f1002618c4c47834109b50276009807d023a048c094830f0a5a0c94b068417007e0034049809d00261b0426582c50186035432381f301720a045db806d19dd02e669280b919d5035606a8e45017235a206ac013050209ec13f8d6f1ad6339c6b382151fe61904147814b0fc635b2061c30f00260bc420580c30c8e1e846a0842b1a89030e009806d1cbd027636084cb058a027417840b9895605e204ec0130816027405c8281002601b479b40b9802601b4767409d9ae23654678864f03e501f603e809d014602e47da823900b60edc0508f310e2202ee1408edc81730d2c0938f82814707d4051834b014b049c13640a3813a3ed411c805b076e028479887110502599204ec50b077214b400d823907c5023e38586d480fb0c3c35e872328a618f405b867900b6142c1db80a1043e1c44077870d04f202c2036c37f047d01863188363327a1382029c363078e13842d684da809f19dc051401780da62a2009c017009e004c029824c8027004c254404f802600fc02783310d02005c04780610bd207b40048359069a186c2d987730f9223f45098389118e4dec26d4061809e004c01f83310d02023c1ac834d06ca16cc00487730f92241c484907f110e0184066973109c20efc53640618012004c01f804f06621a041c484db09c2647c04784f909ee14f4270404f809e014e04782a30026005c0478ed709f213dc29e819e809f06240098515011e033412785150026067c00480cd002600fc28a86810706543c20f88cd11862254029837f007e0e1402740538b320c52027c03f0c2a27d40a2809c805f166c1ab401780261c04029802f009e073c1ac801709260a6c1f883f703ea145405284fd002600fc24a80ab09a2023c23782a315ca0b1c06a8da91b3235d408889f50ff60fd42a0883e80a700bc02781cf0a2a13f4047804b15ca0b1c1e895431b55013e00b849321e600be027801300c203cc00b83f7001202e401f84950926030c05d829b09a2023c23783f1029a0d643ae81a5004e014c03e81150eda18543b887fb020a0aac5598f2f005e148a08ac14506fe0272079c29b01e621e402740f3802600fc1bf808f002e0fdc079813501720514009803f018602ec26880f709c229f48fd97350eda16cc0fa835b105616941aa40f3817205140308013007e1344047813d01ee138453e97350b660a8c00b83f7002600fc2ef80ab09a2023ca6b860b11aa211408a805500d6233c478835b03ea02e40a28061018602ec14d846f088e47ec3b6882b0b4a009c01780f30e8a1bfc17b413d8026121a079c1d9052a116205cc061002e0fdc009803f092602ac06180bb0536134404780b9026a62f40b280f325ae01ac1bf84e10bbe182c46a8845220d03ce38080090eba059401f8f5106b21db41bf84e114fa177c30588c91196233482d891111864d7c1b1826309b62c94137405989a2016205cc0612ca2023a030c04f07ee07d44d78143002e))) (q (ReplayFast.packedGroup 6 0x5401e8e2900921e641178e36809300541f68799002a00bc7089703042e09ec6fa403d802a13440234037802604e40fe40038026022c001808f005e012401e8ac300f628ac1d2895d153a00dc06880150122115c07180e7004e46bc55983730b120fbc71480a300121e9c64f8e052b2610c41ea913e8147012401e8015006e00bc561807b14560e94047809101ce25740718081071600fc1c4841e8123004c54e8aa92422104c38580528007020c03d80370006115c5be4003802a000c06580bc811f012401e807b14562b0c04780d71551023e2858049007a257401b8015014501ee0098049007a257454e8ac3006e0344017801501d203840728aa908c20e8c385812f123e22b425a924f09a2080c12d80bd004e512c0098015005e012401e803715860e8c0748aa90e1604bc0688a9d123e22b49278461097210440df80e501c225740138537096a13441018eef037a5484277807b0f460c9a03dc0130c020a64594834900ba19bc32a801b0a8e1f8c29280a7027e24ca01ec013006e03440178015076e010437e834f154a2ac455d803d000601ac052403d802600bc1a780150a0200241f4803f076e1bf455d804115622a9405580a8806f004c0248015007a2a9456183b70a020fa402086fd0262002401f8ab1157602ac99f8036807b01240488013005e0d3c4ae808f15520ebc54e807b007e1f9cb4d825b0079023e00a808e815f174c0ea407b805e0d3c04080090f4e02ba01ec0150a1604c4099803d016e01ec1ec40af802600bc1a7895d153a005401b8ae91552023e22b808f010601dc0574091805e0d3c02480151456035c55484570175014ec15812e8093004c0248053017e2a64552802f012200da024c01300a602fc54c8aa50092030a06ad06309de610c0044049802600bc1d186030e1604bc490907f01ca03843008951002a11447a9850b05e2033454d8003077214c414c80491dde009c4f7801b289608b411383111725030e0098053017e2a640b98aa4817f004c0298aa50c0600bc05f80d101d228941ca96251192070c01f80812722002205fc457002a02ee0458132815f05bc1a240a38026039c071802505e21e8c105800300ba01240a7831e80a7014c22b80151c52139c050405380a602862858015008d014e0298ab1005e177430184e7141601b60048081090d014e26a85dd002a014c06880a30a160bc400180ab0142181c2aa858f240a0024454806d113e11fa050c0a309aa177446488cb114e227c9028f8708220fb4105405389aa11842ee802f002a00dc2c693cd0826232446588cd114e416c44f88c30962014c0578f8709060f941f786c50142049405f80bb2d8e0dfc62e803e817f0c1401740bb80261b14aa08603005e005449b8a33145210dc8d78599017a02dc0138167032a063c1988157083e02ec00483890f4e1f3c3b79368817700bc00a80811ee200fcaa48a1e815f005405580a1811604aa029c58d026202ac05d4037802a142c25b402f802600dc31884db015e138405f841b005e457c1b1402f802618c405f841b08c202bc27085dd005e028405580f709c600242c795f51196227c241801500a60f1c0b284451c52444c285811b017a2b4c2568a7d026e06843804053802618c405f841b015e1384017803709b603dc02984e30012163cafa88c914260eca029c1a300a502fe0098457015e138431880151c52139c04580cd004a0a4a05dd3cd119a2254465889f1192229c27385dd08c2028cb6e848301a21bfc362813313560d2a057c013014202ac3188015076e14041f480410dfa002401f841b14fa02a699f859b0c3902860098631002a02841db80410dfa000c098841b14fa01ac06880a5a2920bc2050c0130142107c01b8631002a029400182b10026107c1928081065e00e419a821b0151029600984e1014200dc26d8631002a115c285841b082616349e680a311922334068905b11862254095806b03ae29f4052803f0342456c1b140a5883e5bf4004838104a1028600a81af03ea0282051c7d5249d028605080151f4204c2050c0130c620cbc01f85e5002a115c28583b708361384a8988c9114e493cb6e82811c2102160099144806f004c00a8631010a002401b817101420d8c05184e1076e0fa402086fd007e106c53e80090f4e443448e88c3070a0e0c68193c5083e0cc417c40a3802618c42ee8a0b005e139c07481c10ba6134424540a1806e00544744037810a028401b845700cd00de00a8036814300541db8046810b004c07b8631002a140404084e1007e02141e385511ee20bc427193cd06c618fc41c88c8810b004c31880f7002a1404270817100be0d8c04293cd1192416c050841b08ae03a40478117026255bcc24803d0be502860098d030c61023e00a845704610216009805f06c600542808081010a02fc047408580260d8c07b807b010a1414047c08f083502761468a7c805f004c01740918746114203ec287095d01b629283b8802b0fdc00a4067802618c427083c70aa2106c1d680df18e206aa00ac08d00290186009819c802b004c03380150146027405080a50c6203dc270806d00fa02ec048863d015e3d040878119313a1bfc0f5830905121b5418e8061001102be0938121045e30449a04091830a005203ec013064a02bc174841702a2139cca0406d802a029407b807d0122) (q (ReplayFast.packedGroup 6 0x49e4178002824b000c00982e48237629c0014119a80e000a08bc01305b6000a08ad0290005044e93080028223364c001410f9602000a085c0132e1d04265788002820f5af4001410595c6000a081d6b3000503fe70e800281f3596400140f38596000a077c013053a000a071c28500050386ab8800280eb01d400140dfaac6000a06dc8a300050366841800281af004ca9040d38006004caaa40cd8006004c13840cba18a000a061d409000503068ae8002817f44a400140bb80261f8a058c249000502aeaa1800281531cc400140a78556000a052c6c70005028e0098feb000502860098a9a813713a400140918e76000a047c73500050206397800280fb13b4001407b89e2000a03cc4f9000501ce0098a9880db1cf400140678e82000a02fc74300050166341800280a713cc00140498e0a000a023c0130c6101163a2800280870a8400140418546000a01bc747000500be001801309ee13c427c8a9d0b3618c4268927f090d007641385d1085100569d8877d056a0952001c013003a18c400a8363000600bc20d803707ce136a01bc013003a18c4017841b08c200dc00a836300061b84bcc84e1020649ac3d382e3001100be009801d006e00bc0ed8631008213849e688cb1f1a232482d85dd002a0d8c8ad8a0b09b600240c480810d0a00fc3b6838521c6026438098c114f900de009801d00e6000a017c013002a00741b18631000600bc20d86e10e165dd4464803709c21b54afa80810b1e002201bc013003a18c400a8363000603fc456891f02065312017c013003a00541b186310082138401793cd1192232c82d8f8d006e020401f90a709b60624342876d21c61c043c78a7c806f004c00e804109c218c42ee8015006e0d8a017c0130082007431884e10bba00541b1802f006f282c004402f8026007402084e10c62000c09d8165004a0b3401794af1192416c3d1801506c60204021803f214e136a017c025003a010427085fd01ee163c2c3800914fa01f416e82b8803b004c0178003003a01e401b803d853e3b5a00ec013006e00740178a9d000600f426c8aa9004a1e8c066815f00b9010e0098169004a17f4040852500fa12643da83512172010c87e9859087d00f63d1802f003a00f45548025006e0b344ae804505a20544058863c808b004c00e802f006e00f455480250a3e067a01ec013003a00540178ac307462a7401e8002806f004c00e8015005e2b0c1d18a9d0006134401b81db155200f6385892f0ac2014a01bc02f00da00bc00e8015158600dc55995291246221c00e8015005e2b0c1d18003053e0f5c19c841f218e067a01bc0370026007400a802f15862a741d1871d007e00c41f785e109a2257c4ad9505025e16d43f5803d21c6475445b88e12d1900f61929108806f004c00e8015005e2b0c54e83a30e3a00fc018891b123a3e3446190e32a7243943b681451ea2107a017c0130082000c14f8015005e2a9455884d901b200dc55d803d008a056c76b404580262a942f091490b120fbc035855f26aa14fa01ec003008200540178ab101b20a7c0b640378026000c0208015005e2ac406c8aa509b20a7c85685e707862b7c45888450226044403580ab039e06ca017c4870746010400a800322560b1c57283cb1b210076301806d0026000c00a801d06620ce420f802f154a5d8c4658f8d04b607d401e83df1576431c243402f8026007419c841f0662000c1d19251007e00c419281f504da099404d864d008a33540a0401d80060dc40098003002a2a94bb188d5110e0a7cba64015806e19c4009802f00b201240238037002a000c18782f5037606b41bf80b1007e0c2400e83250182064406d848105490076009805f00b20c3c024803701620c24773804706fe007468f809b2c1a53d4c748ee31c961b3c663405f806e0a7c001401d8006007400a805906da00dc05882c2803b004c00e800f0c9901660098003079e0f72024c013003e000a023c013005e000c02c804700f212047144047808e00c401b837b0091016601b8487006e00541c682fb0ce100be0178047807e0dfc01bc013002a000c318805f001200dc020802f007e106c0238adf11523e3446c985b14f9011e01b801502b65f9201bc013002a017c004800300e618c4270858f295e2334461803709b6011c01881a1065629f43b68669051a012601e841e808f00fc009803709b6005402f800909c2163c318800300e652bc46688c32dfa107c46488a7008e2b7c1ac841b035a0e14084404780260054001803709b6017c00484e10b1e18c403994af119a230cb7e841f1196227c02383e108be44c401e4047802600dc26d801500be0024270858f0c62000c03994af119a230cb7e841f1196227c20d8c43007b033425f4037802618c40018073002a017c00484e10b1e52bc46488a7078205c43de80d30dc2106ca1b924f240a1bfc20887a3322100560098003002a01041638ae5175e00bc01f87e906fe18c41e385510836179445f402f864a4fe200ac013000604d400f97f5062e00541a982f4802b004c00181352fea0c5c00f87bd002a190c16783090162019a00ac003026a01640234003806e000c017801506fe0dec01f841f064a0e3416c82372e06043c06d821b024a0cfa01bc0a1005e0df401b803d002a388a01bc013002a041c00d81fd006e03e4176403d87da) (ReplayFast.packedGroup 6 0x325c32391ff005a217c419800f00de015c674402f8d0232546cb8da319e60cf4c444029802202a40668681005e048471b40078022007c32380a9035e097c002802900b600d47c7803310be20cc003800f28a63362003c0050d020404008801f015206bc12f805b006a3e3c42e88490c8e1e840038033000a196c0428213009a14e4a298dd105be052201ac1af04be0014a298d44805300140148d9e803f0334002801f1cc100a608e8e28803f007c09480cd1be5007e0d780cd003e00a404c8cad085e396a017d097044d00a600880a9035e097c06680050051007e00880a9035e097c0668005003e00a602d94531cbd007e00880a9035e097c066868101320c2c00f802f016200a46458279194d00a60148d7523ea20c441b8fed065100be0548e59195635cc68a803523ea4acc7f6401f819a048411381d71bdd00460668e4b035e097c00880051a4a007c63d81291a01007e0d7801104be001469280991a4610bc42d805519d604846804011835e0044049960c8023191c3d040058122007c03286b7000a0044766400580ca06bc12f80cd01220204268802f00b6514c6958e49198a6224002886880cb02440478ee2807b02543d04039891607b200fc02f0856134434083ed05e2065a008c0390cb6028a007d8770f41002e233803d06fe00fc2f5859f04b60d640fa801f00165dac9fc927f048a1e0c3c983db129e038c07d815e8017096c0fa837f007e431c1ac803d06ba002c053800f139e08b4111867300ca02fc1008623076239c2007c15f003e096c0fa8359007a0dfc01f85eb0b3e003c3b68f51105605f430d83d302b20f2a007c03d06fe00fc1ae8009218e02ac081811b1575002e01e8467001e0044006800b0b3e0d648e2815302d207ea05fc07f03f902ae1bf813e80cb083c05582c715ca361200ac065002a0aa415a835e80cb019422c40798cb603cc069842880cb572c14887890f0a1df40b1403d817e019403c803c818707cc1ef8a6a817f08bc0ef8025213a04d412d80990f46057c22c8681014e019403c81650c02030c0049777119e23c402286ff28da163c0de86c508ce07d48e2821b04d90196032819f03ca043409d822f03b2057c117837d017d04360b280650c02067c0f280a7018608bc76b40c386ca16940ec815f25ae0df405f805d032e15fc2b980bb030502fe0ef8099004a1d42032c0bf00ca29b205fc1a7031200bc1ca80bf26863c840ef822f03c203143d18018817f0e540c48009014e00bc56180bf02323c8406183f70d0204dc3d1809902be04320c4c1a70012067c053802f0722019453683c1035a2b0c0ce8189017e04643d1803f03c61a04012820c80cb019424341ad845e077c0128391014e00bc1e08ac3017e0fdc34087a30132145a0d3c009005e28ac09a813b2b3208bc536814b8f46057cab4406580120efc43f8a13258228ac44188c311023e344368337014e409456187f9027e052c1c983370f52032c3fc81650f46057c032819306b216cc3348f5f25063a6a032c14500ca26fc55940658f520cdc065815f0f460c0401885e106f6162cb20853f0b6660943b683ed06b207d434084dd084e539c1148f570f6e01920a5c3bf1106230c1c987a9066e032c4408f8d0ff204fc0b287a302be052c0a289bf15661d742f0853f304a0fb434084590d8600940ef414b8f520cdc065815f0f46064c1ac8466827f04fc0a581a70736079c00441a7807e052c09f802f034e04cc4bb837b032a431c2d941a7a26e0e4c05081a7137a16ca0a5c19f029600fc89581b2829704fc0a58add0265052e02582ef027f029c017803f029607cc0cf8239036604fc09987bd27f2473436281ac827f029c11c81b3005e04fc039823d02eb05d4004423d874a066405f42398b3e17ac0b781cf0e120dec092c1250b6506b637f88f91096017a0a5c1f3007e08e4017886b035a233c47888d5108a23244318a1302de00c41bd85b306860e5447c81b3048207d40a5807284775f1cc638134847300bc099945d001208e41a380a084733d4c11bc8c9046b416c0604003848e000a07ed7c10005004e001801301f907a6001801303d102d605a80028467092c00141e18026078400142118422000a118c3f9000508be00983eb00050896001801306dd03ee001801301f50326064800283330664001421f847a000a0efc0030026077a10dc0130c99007e009801e8433099c0014217ac6a000a10ac3cd0005084e009839e841f0f44001420d8026147a100c3c5000507fe00983268073004c01c410d8026043400141fd802612ea0f9c01314cd07c60018013074d07b6001801309ad07ae1c3800283cf5f7400141e586ee000a0f1c6650005076e009870683af0dac00141d58006004c25041cd91e6000a0e1c00300260c0a0e0ca35000506f629180028367004c51241af80260cb40014087810e000a0d6c013076906ae37b8002834b0e3c00141a19022000a0cfc013153906765ba8002832b004cbce4191884a000a0c7d1e3000506261898002830f4c740014185a19e000a0bcd34f000505ce6bb800282df004c4a8416d84b2000a0b3d4e30005056e8c2800282b30a0c00141519042000a0a7d7cf0005052e68980028287477400141418006004c17e413faea6000a09ed223000504e697a8002826f0b9c001413380262a92097c0132b79)))) (q (q (ReplayFast.packedGroup 6 0x15b4971803f0052029400783850eda06843808c0503ea03bca73403d800213840e088c9114e014401e841a80a30864000403d8002138403e81c1119e23c446589110afe15b4009836301ee0094020805506ca02cc01f81a1001d00b6016805109b60f1c0b085f900260d8c0258063001200fc3d4806500de070c20d8067007901be00084db00a2018c01f8065004a115404d808d1c51019600085e5014a004c1b1804b00121ea420883c702c217e4037841b004a164402c813914fa179c03b806480df129c0f4405189b60f1c0b085f900260d8c016804b00121ea4031803f00a2070c20d806703d200f6046803c80cf000400983630096002409c806714f90146016806f00a2115404686fc80a30004016806f0bce0f1c031803f0bca029426d801306c6012c00487a902c203dc03d80510b22016403b87c711fa23fc4828a1312220abc47887fd006e16e4b0a40518bce00fc025800900a201de3b687731dda16ca028c001009600240cc807f00f6179c2c9803f0bca0294014815f035207e40e882bd07da01e449d80db1e7e006c05d8051032501be000802d00c600fc2f284db00260d8c02580090f5229f435781390b3601fc0cc933d07da057c1a44067800211842f280a50b220164209904907da48643b680658f8e23f447f88bb122216c43fe4063878e136c00085eb00260d8c063807b27f20f6c1d887ef01ee077437f893d0d8a012c004816100824dec1088851083623c40cc806680bb1e8c0af805680ab0004270807d0bba0024a8088cd1186232c7c6803b007e00c426d87a901960cc419a85b3218e07d4231402d89c20f1c26d800107524dd40e040138002203c3f6801309c2177401683c70c7e1544820402d8002004c27080730836015401285fd00fa177401680f7101e059402e84db2b721eb41b094570012161c53e85ef0f0e547487e82dd04ad01760b2800100261384039841b00aa00942fe807d0bba03045058921001241fc3da90fd273229f202ac001002613842ee82372e11004e00988c700aa00b43fc85eb11f2017202ac02d0026231c0e785510fda21544918f6b2b9a05d426d4013805a1fe42f5805d0fda203c02a8063042a052cadc801280c7000401687f900aa08d4459889111fa00c42cf85eb0c2e02643d3819900fe032c2c883310f8e06443b6987314f900b6000803f014a0fdc2f2880f00ca002401d859f00de073c04688c70c7e01ec61f80632c0223248ef809900590196000803f0bca02943f6807700ca073c46385511ed630fc26d890f213e4e02032c00100ee16943f6861d215a29f4032890f122a416c0bc888922b6106c26d807f230e418a032c00109a200fc2f280a500521fb43fe876d00ca1c0203bc4e1000201f401f85e5038225dc46584db1222007c9c040738002177423080d880df0004052880f001218748568a7d02720adc03f80b880cb454c817904b054a1dea030c07f083500b600085e50eda00b202ec59f011a015424e861702da115420d405780ba026422c405380021db43c3809c808f01fc30b85c1091500e607480390ba61154ab98496807b06c4714403988aa03a4a17849680270004020880f0026106c37080e100a900d61128e288003011c030813f000100563d181fe800300d40b781cb02ca003400a80e5000216640aa84ea800300d400a80e900e6012402981ed0396000406881f302ca067c050819527320ab446682f11186015c2618008802b00d400081f302ca072c029819f02de096c030803f2d8e17142e785d30baa00f405080391192233482d88c322b604cc03284ad010602f402b812d001202642d287b125c2027c5da82210029019603b8057001216944de953c80af0cdc33481cd0b661e8c99c4001806a072c029819f02de096c030803f072a467409980c1124241fc02b96c70ba617540008039833e02840ca93992e12134401c4057839605bc006816501a20394074807301aa061c0aa80a080a702ac0294055807e40fc0044035806a002c0cf805380c200fc2f5808d0c36167c24e903f15d61154004813302da01ca01ac03500c200fc005825b02de06cc0f9803d014206542c38f53119623547c6888716de04cc082837b066216cc0458b2703ea082489982bb063606d201ec061137e00fa01ac603007a002c0d98133292216b400484d1006a07b42d282f103b2123201ec061007e06cc1ce81610b4e002489b89bd014216cc2c38333121a0412006c00d02ca066a01dc37f09c2002401d807d0bca5404465891107ee003c1c1837f0eda18542d981f502ae0bfa01dc7f9005100d604d8053033d00ce07c841a805f010c056402d80121854a80921909c100a61ac8700803f1db400740119222003e3f4837f008e0294635400780fe10a2002c005035e007c3238007007a097c06681f10ffe20045c68b8f019d00160d7801f0c8e0044003803d04be0334340800506620f5416a8df103de1fe442e977d0fb603bc43a833b07920c04a734005805206bc00f86470022001c01e825f000a0b840078d3b04f209f468c8d3d06224c0a014c1af003e191c003803d04be354a007c1af0c8e07bc42f8833056602a46a280991a8200ec007812901e23212007c0a91a0d001e00780070252047c6b2400f835e001c04c868100521c440d7825f002202a400f8007013200a4017830b0162) (q (ReplayFast.packedGroup 6 0x2400c85930bce40c401f8011083607a409e849c800f000400983630096002400c80031396614401f83c7000e106c230801d0bce07a410b849c803b000401f85e5014a29f4357852f2675001e00983630032272c01f804b00120044000801306c600644e5803f0bca02940019851078e012c0048a7d0d5e14bc064933b08be001a008c001014a0fdc37e84d100fe115404c80590082486401b876d002223b200cc001003a006404684e1003e002400183510b4a00840e088cd112a05a404d870129ee29f41f7843900d605da010c01306c6014c89d401f8002007c00c808d09c2070446788f11192284c2ee81cb078e007408481a505024dca00fc00100320234270801d0006004c1b186c5014a00fc43586b914f90066000801d0136000c00983630082006436280a5007e1fbc43593f914fa138409a823b27324a4400488cf0dfe23c40ad40198002004c1b180030082007404d87bd003e138409a822f01fa17740e0810907821a0446480090d0a229c11d85a5028208cc6258018803f004c1b1804b0012000400e80590136231c0208037280623aa00ec01306c6000c3de802d007e00742cd801f02d20234038807f03d1007e012801d005a00fc0f4808c803b0004016803f0052000c009836301ee138401d81c11192232c46788a7122223c400e83c7026a00cc0b482870f7a17fc01290fd00790076000803b050e1384009836300061ef407b83c1003e0064012821f00aa007200fc2870006008400f90b8805b1e8c01684e100260d8c3f780030f7a17fc07b804507824a440b886ff009e106c00c802500ab005c062404f8002070446488a700fa57848e580d1082203142c24045800200b427081c11192229c0098363000603dc1e3813510d600cc01ec16905e217fc012830b0a562d1cb5381ff05ae172c28e402d8002004c1b187ef00061ef48ce859b0aa20f1c93f815100c1000e00084db00260d8c001804b00121ea401680f7007a164402c80c914fa164c2f38045007e013c1fb80550c2e0264b354055932e003a027c003039e00b2022c5e70b2614c417990310a3209140dc804e807b0004001802d00260d8c2cd803d007e4fe4818927f0d8a074c03f80ff083500f6001802d0ff200a40af931880070004016801306c617fc270807d007a0114001803f005200ec3d8805700aa4e6453e816521f9015e00080450836138405a815c80ab000427088cb119e23c4488801306c600ec3d882870042007c3ef402180021a0405a81428007000401e84e100fa177426d803100060084004858f0f52540446688c300ae1db43e3811500a9015e000802d02ca136c270803d00060084004807d0bba540446688c300260d8c3f78031008a202c2f78a7d0cd216cc6da8f51028a4bec3d1815f267207fc0ef81ca8043004c1b187b12362578c2df8020800700040188045083600f4270801306c61b1402f800925c602d400180ff02ba0a1c178805680bf00043628031008a106c230803d09c201f42ee95011192233c45388f1016a061403680558d020172022c00109c201f42ee802d01ee011403186ff00ca002401d9501007e233c01888f100aa019c362805f034a0104178830b1ed202f402d4067800203dc26d801306c6018c38b871900ca0024270858f007600fc03e85dd2a022334461806700aa0114016917b0391019e3b689f9264616ca02ac00109c201f42ee80650012540446688c300260d8c01d803f0fde136c03187190e2e03dc40e806714fa19a42d989f9100e16fc02a406781ea025a032c01306c6018c38c8717007a00b407b87b102ca1694a9d809f0b7e113406e870080c70114016801306c600f426782430ba2174c9c180630f620082031c001007a0114267801306c6170407b803b048a00fa02ac03d005a004c1b185ff02ca161402a87a2808b00f4270802d00260d8c07b8063002f03a402080ed01d61bfc260816500ca1e8c02287b1013e005c29a8089129e0b5c1a44045800201f42ee80090076540401f88cf041a23c4340804480cb00042ee97090b1a233c0d588f1007e056c059800880c700b4009836301d2010401e84e109b6018c0338065045e131c2e5806f0b4a027a037c0010bba002401d87a9021200fc08a86c50eda0a9a032c01306c600b401e806300ca019e2c181bf104d01963d1800109b613840098363005a00f4074804100c6019497180090b1e01f42ee9501119a230c3d4803101da03ac07b80670f6e1eec200806f02be017434082bd1d5e1f1c49e83310d761db423481930b6636d40a68b3a80df00043db87bb08024b8c004858f00fa1774a8088cd118606ec40281470eda131c991812480cf000426d84e10b1e01f42ee9501119a230c4658f8d007a004c1b185ff01ee161400b85311eae02240fb8a7d00ae19a434085b31d5e0cc489940658002138403e801306c617fc01f802900761ec4b898287037e1fa487e8a7d2732021c46788f10341018e00080e90b9a17443f787f50d7e131c01f822f00760a1c04f81b7037e05ac16940518002138403e85dd00260d8c45388c92732540453e8009226e4c1c380403d8002104427081c11192229c01e841b016a4b1a01ec001007a13840e085730b0215b403e802d00260d8c2ff8025083a03a4a3a805500a212f473b8d9f04f23b5a028c001119e23c446589110afe) (ReplayFast.packedGroup 5 0x104460c404f80320fdc008802d2e12022c027804b11960cc40108f8d0b66431c30881f5077a2c9c061805704da081c05b957480bf006400885eb018d000e118800280030dd4000403f83d6000a00cc019007d01762ae800080b725f4001405787be000202ac1670001014ec12800280a3053c001404f8b4e000a026c001024e000a025d6d70005011e0878000808b0414001404382060002020d539000100f614680008077575c000403980ea0002019c0df000100c697d8000805f0fbc000402d8bba0002015c09b000100a61bd8002804b0ccc00140218672000a00fc395000500761d0800280370f5c001400b866e000a002c0030016008400240158006006401f825b0bde166486385b3000e0024a8e878720ea006c627804d010a0712003c0010006026c19c8106800b007c24585c1000a00ac00e8131000e005200ec1cb000b007c24585c10b3a000c02180050039007e001800501d2010c014801d83aa3b5a00ac0051456000c12d80bd016e00e4ab7895d004e02bc1f9400580420064002859b24fe00fa002c019000a004400e8025007e0bc401880bd0f46082c00a805d03a219548638023012d007600080190006026c00280110346096c01f80bd1c523b5c09183d51e160d64019817f0b660b246e9801f2bb5001600c80110bfa0074136868b000a00fc1d8802f005900ce00c8001007e05fc1b2834d06b2153c0048761021e16ca017c0010006026c7148c531e763b5c1ea8f0b06ca05ec0c593fd040100b600c8011003a00b4136803f07621a2c35b81af09be17f401282f104061e8c02e82eb041607645ca8097025e042cb50825310f616ccb378803297a0eea016c08b00b500a600c803f0bd61674010c0010136005c76b401f80060874017401d8006096c0fa846680330dfc00140178086000a009c0e72bc900460058002801f07040004007800201f471440038002001c270800f078e000c20d80b508ed000e008800100260d8c00783c7000e138403e85dd0032000c004803b2a02163c01f88cb119a38a47c6889510d629f400b85b3068648f40c8830a802f0004003803b007e000c009836310d6138403e85dd001254044658f8d0032076c0a540118032004c1b197c70005003e000800709c20064001801306c603dc1e0985102e2071c02886ff01a250e420d84c5002d001e00c801306c6001c575803e800f00040098363009600240088a7d0b161784297800700321fe405287e90c2a04e4007851b0b36243c1f6801d08361c5c03f8025008e12940fc945301ae045c134401d80020064001801306c603fc2fa849d20ca1542008c001000e1bfc00983630096))) (q (q (ReplayFast.packedGroup 4 0x8c5158a29144e00749cc89bd11aa0024443800b143e000400b801f02e61f1400d400b87ee00b40058eaf0d0212fa011c01105e21e8c0e581652671008601485b2803b28cc0398a26801f0c2c00240038006017c0088023001e022c00e400f8032431c2d9805d001e232446a8c3f110e2ac4022886b226e00840128b12803b007400b81a3005d008e00e801703da00440d1808b004600beaf88aa90066012401c88b10d02221c4338297040a08ac1988044804700641fb80110116005c016805d001e2a9c46488cb11aa161c61f8f8d110e2ac402287ef066220b42d981f5137a2c9c1d5913300121a0402d818f14d21bfc18d97548007017c01f8011000a0c2c2fe802307ee004404585a5001216642b4809909a2068c00b801d005e2acc3b0802d009604241a680210d8a16cc0fa83ab164e09b473882090c46000a017c0190b4a00242b7856d0ad200bc02180471c0a1db42d9966f03021082011c019006e00244de8023016500de1fb800501321344008830b00b2164400b803711ea23bc83f889911865434029805514d900de00c801d002e01640088057006e224c44d86c51f1a221c027805114da21ac04596a11566051402040578b22016400b801d006e1b14027805514da014c7d7805080ab006402c886b02d21ef4559802f00aa) (ReplayFast.packedGroup 3 0x4ac05e8027083a004c03486790f324ec4100400f92ba004400b400b87ee00640b280110396002c00280e9001e4d2404c96c72ade17142e985d5002a54744ab801784ee008200ac3f70032044446788f1119a230c2c6802b00220024045805900a604ac05e80150dfe453408940158022004c26789450ada55a2005c02b0022072c01a4007800200ac005803507ee006400580011456044446680050132003c51485ef218e1664a8e85b3000e0022007c3f7007a1db401881450022022c7a8818d0b660d9401d800880170fdc0008a2b0222233400a8a29006200f40a2876d1ea20082000c0190022003c0f68021218e)) (q (ReplayFast.packedGroup 1 0x17c0088001000e072c005895d001a0014554800f009a0022002c01103960594005895d001a03a4ab796c70ba60fdc00c800501322574008800f0116) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40671 : (runProg 6 (evenMask 217) (s40671,get4 s40671 0) p40671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h76 h78 h84 h87 h88 h93 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3201,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z4863,Z927,Z927⟩,⟨Z1773,Z6420,Z1773,Z1773⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7333 u16 16) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3615,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1158 23),(R (R Z5153 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1966,Z6724,Z1966,Z1966⟩,⟨Z2628,(R Z7572 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z357,Z3860,Z357,Z357⟩,⟨Z1360,Z5616,Z1360,Z1360⟩,⟨Z2079,(R (R Z6920 u16 16) u88 88),Z2079,Z2079⟩,⟨Z2795,Z7748,Z2795,Z2795⟩⟩,⟨⟨(R u76 Z604 76),Z4232,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u30 (R u29 Z1524 29) 30),Z6062,(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u107 Z2239 107),(R Z7112 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3260 u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1035 84),(R (R Z5063 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,(R Z6476 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2506 113),(R Z7379 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1210 23),(R (R Z5169 u14 14) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1993,(R Z6775 u16 16),Z1993,Z1993⟩,⟨(R u84 Z2670 84),(R (R Z7631 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z388,Z3885,Z388,Z388⟩,⟨Z1403,Z5761,Z1403,Z1403⟩,⟨Z2095,(R Z6974 u88 88),Z2095,Z2095⟩,⟨(R Z2837 u87 87),(R (R Z7807 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4574,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1580 23),Z6130,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u107 Z2276 107),Z7163,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3394,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R (R Z5096 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1869,(R (R Z6626 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u49 Z2523 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨(R Z1305 u93 93),(R (R Z5185 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2032,(R Z6824 u88 88),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z7664 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4138 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1441 84),Z5797,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2178,Z7019,Z2178,Z2178⟩,⟨Z2863,(R (R Z7839 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z772,Z4676,Z772,Z772⟩,⟨Z1617,Z6226,Z1617,Z1617⟩,⟨(R u109 Z2315 109),(R Z7234 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z5126 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u45 Z1892 45),(R (R Z6686 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3810,Z328,Z328⟩,⟨(R u30 Z1325 30),Z5275,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2057,(R (R Z6882 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2772,(R Z7683 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4172 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1457 84),Z6014,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2222 43),(R Z7065 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4761 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1676 u88 88) u128 128),Z6310,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u45 Z2334 45),(R Z7294 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3208 u94 94) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z971 84),Z4871,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1779,Z6444,Z1779,Z1779⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7338 u16 16) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z3620,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1162 23),(R (R Z5157 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1975,(R Z6732 u16 16),Z1975,Z1975⟩,⟨(R Z2652 u20 20),(R (R Z7587 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z365,Z3864,Z365,Z365⟩,⟨Z1386,Z5664,Z1386,Z1386⟩,⟨Z2083,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2083,Z2083⟩,⟨(R u23 Z2805 23),Z7756,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u76 Z609 76),Z4252,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u30 Z1532 30),Z6092,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u43 Z2244 43),Z7125,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2985⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1039 84),(R (R Z5067 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1847,(R Z6484 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2510 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3682,Z244,Z244⟩,⟨Z1217,(R (R Z5173 u14 14) u78 78),Z1217,Z1217⟩,⟨Z2002,Z6786,Z2002,Z2002⟩,⟨(R u84 Z2674 84),(R Z7638 u88 88),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z397,Z3984,Z397,Z397⟩,⟨Z1409,Z5767,Z1409,Z1409⟩,⟨Z2099,(R Z6978 u88 88),Z2099,Z2099⟩,⟨Z2841,Z7820,Z2841,Z2841⟩⟩,⟨⟨(R Z747 u16 16),Z4596,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1584 29),Z6154,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2299 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1106 30),(R (R Z5100 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1877,(R (R Z6652 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u49 Z2529 49),(R Z7431 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3758,Z296,Z296⟩,⟨Z1309,(R (R Z5189 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2044,Z6846,Z2044,Z2044⟩,⟨Z2749,(R Z7668 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4150 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u76 Z1445 76),Z5805,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2201,Z7027,Z2201,Z2201⟩,⟨Z2867,(R (R Z7847 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z776,Z4696,Z776,Z776⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6244 u16 16),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2320 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨Z139,Z3546,Z139,Z139⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5131 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z1930 109),Z6694,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2578 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1336,Z5474,Z1336,Z1336⟩,⟨Z2061,Z6887,Z2061,Z2061⟩,⟨Z2776,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4178 u14 14) u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R (R Z6026 u64 64) u128 128),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u107 Z2226 107),(R Z7070 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4765 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6346 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2357 109),(R Z7301 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z4885,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1784,(R Z6452 u88 88),Z1784,Z1784⟩,⟨Z2476,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2476,Z2476⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3652,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u23 Z1168 23),(R (R Z5161 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1982,Z6741,Z1982,Z1982⟩,⟨Z2662,Z7613,Z2662,Z2662⟩⟩,⟨⟨(R Z377 u16 16),Z3874,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1391,Z5671,Z1391,Z1391⟩,⟨Z2087,Z6939,Z2087,Z2087⟩,⟨Z2818,Z7763,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z614 76),Z4456,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1572,(R Z6108 u16 16),Z1572,Z1572⟩,⟨(R u43 Z2250 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5071 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1856,Z6518,Z1856,Z1856⟩,⟨(R u113 Z2514 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3688,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u29 Z1255 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2017,Z6811,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z7646 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4032,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1413,Z5777,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6986,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R (R Z7831 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z751,Z4616,Z751,Z751⟩,⟨(R u29 Z1588 29),(R (R Z6166 u64 64) u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2307 45),Z7191,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨Z87,Z3464,Z87,Z87⟩,⟨Z1111,(R (R Z5118 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1882,Z6664,Z1882,Z1882⟩,⟨(R u113 Z2549 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u30 Z1314 30),Z5253,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2049,Z6860,Z2049,Z2049⟩,⟨Z2757,(R Z7674 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z495,(R (R Z4158 u14 14) u78 78),Z495,Z495⟩,⟨(R u76 Z1449 76),Z5828,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2205,(R (R Z7035 u64 64) u128 128),Z2205,Z2205⟩,(R Z2887 u128 128)⟩,⟨⟨Z811,Z4732,Z811,Z811⟩,⟨(R u30 Z1626 30),(R Z6280 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2325 109),Z7280,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3578,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u23 Z1150 23),(R (R Z5135 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1955,(R (R Z6706 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u113 Z2604 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,Z3829,Z348,Z348⟩,⟨Z1347,Z5608,Z1347,Z1347⟩,⟨Z2065,Z6896,Z2065,Z2065⟩,⟨Z2780,(R (R Z7711 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4184 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 (R u29 Z1474 29) 30),Z6034,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u107 Z2230 107),Z7077,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2958⟩,⟨⟨(R Z906 u20 20),Z4774,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,(R Z6356 u88 88),Z1754,Z1754⟩,⟨(R u109 Z2363 109),(R Z7305 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3237,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),Z4901,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1819 107),(R Z6468 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2484 u128 128),(R Z7356 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3658,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1203 23),(R (R Z5165 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1989,(R Z6766 u16 16),Z1989,Z1989⟩,⟨Z2666,(R (R Z7622 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z381,Z3881,Z381,Z381⟩,⟨Z1395,Z5755,Z1395,Z1395⟩,⟨Z2091,(R (R Z6958 u64 64) u128 128),Z2091,Z2091⟩,⟨Z2830,Z7798,Z2830,Z2830⟩⟩,⟨⟨Z618,Z4496,Z618,Z618⟩,⟨(R u29 Z1576 29),Z6120,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7157 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z2993⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u93 93),(R (R Z5092 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1863,Z6562,Z1863,Z1863⟩,⟨(R u113 Z2518 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3713,Z277,Z277⟩,⟨Z1290,(R (R Z5181 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2022,(R Z6819 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2718 113),(R Z7650 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4122 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,Z5789,Z1426,Z1426⟩,⟨Z2155,Z6999,Z2155,Z2155⟩,⟨Z2856,Z7835,Z2856,Z2856⟩⟩,⟨⟨Z756,Z4636,Z756,Z756⟩,⟨(R u23 Z1592 23),(R Z6186 u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2311 45),(R Z7227 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1115 30),(R (R Z5122 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1887,Z6676,Z1887,Z1887⟩,⟨(R u113 Z2553 113),Z7471,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3767,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u30 Z1320 30),Z5271,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2053,Z6871,Z2053,Z2053⟩,⟨Z2768,(R Z7678 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z505,(R (R Z4168 u14 14) u78 78),Z505,Z505⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5976,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u43 Z2214 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u76 Z821 76),(R (R Z4756 u14 14) u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1657,Z6294,Z1657,Z1657⟩,⟨Z2329,(R (R Z7286 u64 64) u128 128),Z2329,Z2329⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3599,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1154 23),(R (R Z5149 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1962,(R Z6715 u16 16),Z1962,Z1962⟩,⟨(R u113 Z2614 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3847,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1355 u94 94),Z5612,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2069,Z6913,Z2069,Z2069⟩,⟨Z2784,(R (R Z7726 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u76 Z596 76),Z4208,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u29 Z1492 29),Z6048,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 Z2235 107),Z7092,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2968⟩,⟨⟨(R u84 Z922 84),Z4808,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1769,Z6392,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7325 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3205 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z4864,Z934,Z934⟩,⟨Z1774,Z6424,Z1774,Z1774⟩,⟨Z2435,(R (R Z7335 u16 16) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R u76 Z178 76),Z3616,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u23 Z1159 23),(R (R Z5154 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1967,Z6727,Z1967,Z1967⟩,⟨Z2645,(R Z7573 u88 88),Z2645,Z2645⟩⟩,⟨⟨Z359,Z3861,Z359,Z359⟩,⟨Z1362,Z5641,Z1362,Z1362⟩,⟨Z2080,(R Z6924 u16 16),Z2080,Z2080⟩,⟨(R u23 Z2796 23),Z7750,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u76 Z605 76),Z4236,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6072,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u107 Z2240 107),(R Z7113 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3261 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5064 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1837,(R Z6478 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1211 23),(R (R Z5170 u14 14) u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1994,(R Z6777 u16 16),Z1994,Z1994⟩,⟨Z2671,(R Z7633 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨Z1404,Z5762,Z1404,Z1404⟩,⟨Z2096,(R Z6975 u88 88),Z2096,Z2096⟩,⟨(R Z2838 u87 87),(R (R Z7811 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z724,Z4576,Z724,Z724⟩,⟨(R u23 Z1581 23),Z6132,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7164,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1100 30),(R (R Z5097 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1874,(R (R Z6628 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u49 Z2524 49),(R Z7426 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3733,Z292,Z292⟩,⟨(R Z1306 u93 93),(R (R Z5186 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2038,(R Z6825 u88 88),Z2038,Z2038⟩,⟨Z2731,(R Z7665 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z455,(R (R Z4140 u14 14) u78 78),Z455,Z455⟩,⟨(R u76 Z1442 76),Z5798,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2195,(R (R Z7021 u64 64) u128 128),Z2195,Z2195⟩,⟨(R Z2864 u64 64),(R (R Z7841 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z773,Z4678,Z773,Z773⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z6230 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2316 109),(R Z7235 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5128 u14 14) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1918 109),(R (R Z6688 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,Z3811,Z330,Z330⟩,⟨(R u30 Z1326 30),Z5276,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2058,(R (R Z6883 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2773,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4174 u14 14) u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u76 Z1458 76),Z6016,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2223 43),(R Z7066 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4762 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z6334,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u45 Z2335 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3209 u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z972 84),Z4872,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1780,(R (R Z6446 u64 64) u128 128),Z1780,Z1780⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7339 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3635,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u23 Z1164 23),(R (R Z5158 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1976,Z6733,Z1976,Z1976⟩,⟨Z2659,Z7608,Z2659,Z2659⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨Z1387,Z5666,Z1387,Z1387⟩,⟨Z2084,Z6932,Z2084,Z2084⟩,⟨(R u23 Z2807 23),(R (R Z7758 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u76 Z610 76),Z4340,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u30 Z1534 30),Z6094,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u43 Z2245 43),Z7134,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2986⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5068 u14 14) u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1849,(R Z6486 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R Z7388 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3683,Z247,Z247⟩,⟨Z1221,(R (R Z5174 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2006,Z6790,Z2006,Z2006⟩,⟨Z2675,(R Z7639 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R Z400 u88 88),Z4004,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1410,Z5769,Z1410,Z1410⟩,⟨Z2100,(R Z6979 u88 88),Z2100,Z2100⟩,⟨Z2843,(R (R Z7822 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z748 u16 16),Z4600,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1585 29),Z6156,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2300 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z5101 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1878,Z6658,Z1878,Z1878⟩,⟨(R u49 Z2530 49),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3759,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1310,(R (R Z5190 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2046,Z6856,Z2046,Z2046⟩,⟨Z2750,(R Z7669 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4152 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1446,Z5807,Z1446,Z1446⟩,⟨Z2202,(R (R Z7030 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2869,(R (R Z7848 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z808 76),Z4704,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R Z1623 u87 87),(R (R Z6248 u16 16) u88 88),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2322 109),Z7252,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨(R Z1146 u94 94),(R (R Z5132 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1931 109),Z6696,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),(R Z7489 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z3826,Z341,Z341⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2062,(R Z6889 u88 88),Z2062,Z2062⟩,⟨Z2777,Z7692,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4179 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z6028 u64 64) u128 128),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u107 Z2227 107),Z7074,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2942⟩,⟨⟨Z883,(R (R Z4766 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6348 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2358 109),(R Z7302 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),Z4891,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u43 Z1789 43),(R Z6454 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2479,(R Z7351 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨(R u23 Z1170 23),(R (R Z5162 u14 14) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1984,Z6742,Z1984,Z1984⟩,⟨(R u84 Z2663 84),(R (R Z7617 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z378 u16 16),Z3875,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1392,Z5690,Z1392,Z1392⟩,⟨Z2088,Z6942,Z2088,Z2088⟩,⟨Z2819,(R (R Z7767 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z615 76),Z4476,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1573 29),Z6110,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2269 107),Z7152,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5072 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1858,(R (R Z6530 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2515 113),(R Z7392 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3707,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u29 Z1273 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2018,Z6812,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R Z7647 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4036,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1414,Z5779,Z1414,Z1414⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6994,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R (R Z7832 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z752,Z4620,Z752,Z752⟩,⟨(R u23 Z1589 23),(R (R Z6168 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2308 45),Z7192,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨(R u30 Z1112 30),(R (R Z5119 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1884,(R (R Z6670 u64 64) u128 128),Z1884,Z1884⟩,⟨(R u113 Z2550 113),Z7451,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3763,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1315,Z5268,Z1315,Z1315⟩,⟨Z2050,(R (R Z6862 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2762,(R Z7675 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4160 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 Z1450 84),Z5839,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2206,(R (R Z7036 u64 64) u128 128),Z2206,Z2206⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z812,(R (R Z4751 u14 14) u78 78),Z812,Z812⟩,⟨(R u30 Z1627 30),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2326 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3082⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3582,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u23 Z1151 23),(R (R Z5136 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1956,(R (R Z6708 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2605 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3830,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1348,Z5609,Z1348,Z1348⟩,⟨Z2066,Z6898,Z2066,Z2066⟩,⟨Z2781,(R (R Z7722 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4188 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z6040 u16 16),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u107 Z2232 107),Z7079,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2959⟩,⟨⟨Z908,Z4804,Z908,Z908⟩,⟨Z1755,Z6372,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),(R (R Z5058 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1827 107),(R Z6470 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2485 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3660,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1204 23),(R (R Z5166 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1990,(R (R Z6767 u16 16) u88 88),Z1990,Z1990⟩,⟨(R u84 Z2667 84),Z7623,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z383,Z3882,Z383,Z383⟩,⟨Z1397,Z5756,Z1397,Z1397⟩,⟨Z2092,(R Z6959 u88 88),Z2092,Z2092⟩,⟨Z2834,(R (R Z7802 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4508,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u23 Z1577 23),(R Z6122 u88 88),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2273 107),Z7158,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5093 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1864,(R (R Z6566 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u113 Z2519 113),(R Z7411 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3716,Z283,Z283⟩,⟨(R Z1301 u93 93),(R (R Z5182 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2025,(R Z6821 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4124 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1435 u20 20),Z5791,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2175,(R (R Z7000 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2859,(R (R Z7836 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨Z1604,Z6194,Z1604,Z1604⟩,⟨(R u45 Z2312 45),(R Z7228 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R (R Z5123 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1888,Z6678,Z1888,Z1888⟩,⟨(R u113 Z2554 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3794,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1321,Z5272,Z1321,Z1321⟩,⟨Z2054,(R (R Z6873 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2769,(R Z7679 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4169 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u84 Z1454 84),Z5980,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u43 Z2216 43),(R Z7057 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u76 Z822 76),(R (R Z4758 u14 14) u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R Z1672 u88 88) u94 94),Z6300,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2330 45),Z7287,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨Z174,Z3601,Z174,Z174⟩,⟨(R u23 Z1155 23),(R (R Z5150 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1963,(R Z6719 u88 88),Z1963,Z1963⟩,⟨(R u113 Z2616 113),Z7561,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨(R Z1356 u94 94),Z5613,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2076,(R (R Z6916 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2785,Z7727,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z597 76),Z4216,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u30 (R u29 Z1520 29) 30),(R Z6054 u88 88),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u107 Z2236 107),(R (R Z7106 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2971⟩,⟨⟨(R u84 Z923 84),Z4835,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1770,(R (R Z6398 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u30 Z3176 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3206 u94 94) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z4868,Z936,Z936⟩,⟨Z1775,Z6428,Z1775,Z1775⟩,⟨(R Z2456 u64 64),(R (R Z7336 u16 16) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z180,Z3618,Z180,Z180⟩,⟨(R u23 Z1160 23),(R (R Z5155 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1969,Z6728,Z1969,Z1969⟩,⟨(R Z2650 u20 20),(R Z7574 u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z360,Z3862,Z360,Z360⟩,⟨Z1383,Z5650,Z1383,Z1383⟩,⟨Z2081,(R Z6926 u16 16),Z2081,Z2081⟩,⟨(R u23 Z2797 23),(R (R Z7753 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u76 Z607 76),Z4240,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u30 (R u29 Z1528 29) 30),Z6074,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u107 Z2241 107),(R Z7115 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2983⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3262 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5065 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1838,(R Z6480 u88 88),Z1838,Z1838⟩,⟨(R u113 Z2508 113),(R Z7384 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3679,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1215,(R (R Z5171 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1995,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1995,Z1995⟩,⟨(R u84 Z2672 84),(R Z7635 u88 88),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z392,(R (R Z3978 u14 14) u78 78),Z392,Z392⟩,⟨Z1407,Z5763,Z1407,Z1407⟩,⟨Z2097,(R Z6976 u88 88),Z2097,Z2097⟩,⟨(R Z2839 u87 87),(R (R Z7816 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z736,Z4588,Z736,Z736⟩,⟨Z1582,Z6140,Z1582,Z1582⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7166 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1103 30),(R (R Z5098 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1875,Z6640,Z1875,Z1875⟩,⟨(R u49 Z2525 49),(R Z7428 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3735,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R (R Z5187 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2041,(R Z6826 u88 88),Z2041,Z2041⟩,⟨Z2734,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z459,(R (R Z4142 u14 14) u78 78),Z459,Z459⟩,⟨Z1443,Z5802,Z1443,Z1443⟩,⟨Z2197,Z7024,Z2197,Z2197⟩,⟨(R Z2865 u64 64),Z7843,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z774,Z4680,Z774,Z774⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z6232 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5129 u14 14) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z1924 109),Z6690,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,(R (R Z7485 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z331,Z3813,Z331,Z331⟩,⟨Z1327,Z5294,Z1327,Z1327⟩,⟨Z2059,(R Z6885 u16 16),Z2059,Z2059⟩,⟨Z2774,(R Z7685 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4176 u14 14) u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6020,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u43 Z2224 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4763 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6336,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2337 45),(R Z7296 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3210 u94 94) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),Z4876,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1781,(R (R Z6448 u64 64) u128 128),Z1781,Z1781⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7340 u16 16) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z3637,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u23 Z1166 23),(R (R Z5159 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1979,(R Z6736 u88 88),Z1979,Z1979⟩,⟨Z2660,(R (R Z7611 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z369,Z3868,Z369,Z369⟩,⟨Z1388,Z5668,Z1388,Z1388⟩,⟨Z2085,Z6933,Z2085,Z2085⟩,⟨Z2815,Z7759,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z612 76),Z4356,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u30 Z1537 30),(R (R Z6098 u64 64) u128 128),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u43 Z2247 43),Z7146,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2987⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5069 u14 14) u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1850,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R Z7389 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3684,Z263,Z263⟩,⟨(R Z1227 u20 20),(R (R Z5175 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2012,(R (R Z6792 u64 64) u128 128),Z2012,Z2012⟩,⟨Z2681,(R Z7640 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z401,Z4012,Z401,Z401⟩,⟨Z1411,Z5770,Z1411,Z1411⟩,⟨Z2101,(R Z6980 u88 88),Z2101,Z2101⟩,⟨Z2844,(R (R Z7826 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z749 u16 16),Z4604,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6160,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2301 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1109 30),(R (R Z5115 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1879,Z6660,Z1879,Z1879⟩,⟨(R u49 Z2531 49),Z7434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3760,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1312 30),(R (R Z5191 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2047,Z6858,Z2047,Z2047⟩,⟨Z2754,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4154 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5818,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2203,Z7032,Z2203,Z2203⟩,⟨Z2872,(R (R Z7850 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z809 76),Z4708,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z6256 u16 16),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2323 109),Z7255,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3076⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3572,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5133 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1939,(R (R Z6698 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z3827,Z344,Z344⟩,⟨Z1342,Z5489,Z1342,Z1342⟩,⟨Z2063,Z6893,Z2063,Z2063⟩,⟨Z2778,Z7695,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4180 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 (R u29 Z1472 29) 30),Z6030,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u107 Z2228 107),Z7075,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2946⟩,⟨⟨(R Z904 u20 20),(R (R Z4767 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1731,Z6352,Z1731,Z1731⟩,⟨(R u109 Z2360 109),(R Z7303 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),Z4892,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u107 Z1815 107),(R Z6464 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2482 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1172 23),(R (R Z5163 u14 14) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1985,Z6745,Z1985,Z1985⟩,⟨(R u84 Z2664 84),Z7618,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z379 u16 16),Z3878,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1393,Z5753,Z1393,Z1393⟩,⟨Z2089,Z6943,Z2089,Z2089⟩,⟨Z2821,(R (R Z7768 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u76 Z616 76),Z4480,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6114,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u107 Z2270 107),Z7153,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5089 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1859,Z6554,Z1859,Z1859⟩,⟨(R u113 Z2516 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3708,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1283,(R (R Z5179 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2020,Z6813,Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R Z7648 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4048,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1417,Z5782,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6995,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z7833,Z2852,Z2852⟩⟩,⟨⟨Z753,Z4624,Z753,Z753⟩,⟨(R u23 Z1590 23),Z6174,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2309 45),Z7200,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1113 30),(R (R Z5120 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1885,(R (R Z6672 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3764,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u30 Z1318 30),Z5269,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2051,Z6863,Z2051,Z2051⟩,⟨Z2763,(R Z7676 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4164 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),Z5843,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u43 Z2212 43),(R Z7054 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2889 u88 88)⟩,⟨⟨Z813,(R (R Z4753 u14 14) u78 78),Z813,Z813⟩,⟨(R u30 Z1636 30),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2327 109),Z7283,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3093⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3585,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u23 Z1152 23),(R (R Z5137 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1959,(R (R Z6710 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u113 Z2612 113),Z7554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3831,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1353,Z5610,Z1353,Z1353⟩,⟨Z2067,(R (R Z6900 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2782,Z7723,Z2782,Z2782⟩⟩,⟨⟨(R u76 Z592 76),Z4204,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u29 Z1477 29),Z6044,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2233 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2962⟩,⟨⟨(R u84 Z920 84),Z4805,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,Z6380,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),(R (R Z5060 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1828 107),(R Z6472 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2486 u128 128),(R Z7374 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1205 23),(R (R Z5167 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1991,(R Z6771 u16 16),Z1991,Z1991⟩,⟨Z2668,(R (R Z7626 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z384,Z3883,Z384,Z384⟩,⟨Z1398,Z5757,Z1398,Z1398⟩,⟨Z2093,Z6967,Z2093,Z2093⟩,⟨(R Z2835 u87 87),Z7803,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4512,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R Z6124 u88 88),Z1578,Z1578⟩,⟨(R u107 Z2274 107),Z7160,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2995⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5094 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1866,Z6616,Z1866,Z1866⟩,⟨(R u113 Z2521 113),Z7415,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3718,Z285,Z285⟩,⟨(R Z1302 u93 93),(R (R Z5183 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2028,(R Z6822 u88 88),Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R Z7662 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4130 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1436 u12 12),Z5792,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2176,(R (R Z7015 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z7837,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨Z1605,Z6218,Z1605,Z1605⟩,⟨(R u109 Z2313 109),(R Z7232 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z5124 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1889,Z6680,Z1889,Z1889⟩,⟨(R u113 Z2555 113),Z7475,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3797,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1323,Z5273,Z1323,Z1323⟩,⟨Z2055,(R (R Z6877 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2770,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z512,(R (R Z4170 u14 14) u78 78),Z512,Z512⟩,⟨(R u76 Z1455 76),(R Z5982 u88 88),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u43 Z2218 43),(R Z7060 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z823,(R (R Z4759 u14 14) u78 78),Z823,Z823⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(R Z6302 u88 88),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u45 Z2331 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3613,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u23 Z1156 23),(R (R Z5151 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1964,Z6721,Z1964,Z1964⟩,⟨(R u113 Z2617 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3858,Z354,Z354⟩,⟨(R Z1358 u94 94),Z5614,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2077,(R Z6917 u16 16),Z2077,Z2077⟩,⟨Z2786,(R (R Z7731 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u76 Z602 76),Z4220,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u30 (R u29 Z1521 29) 30),(R Z6056 u88 88),(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u107 Z2237 107),(R Z7107 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2973⟩,⟨⟨(R u84 Z924 84),Z4836,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1771,(R (R Z6400 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3207 u94 94) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z970 84),Z4869,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1778,Z6440,Z1778,Z1778⟩,⟨(R Z2457 u16 16),(R (R Z7337 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3619,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u23 Z1161 23),(R (R Z5156 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1973,(R (R Z6730 u64 64) u128 128),Z1973,Z1973⟩,⟨(R Z2651 u20 20),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z363,Z3863,Z363,Z363⟩,⟨Z1385,Z5663,Z1385,Z1385⟩,⟨Z2082,(R Z6929 u16 16),Z2082,Z2082⟩,⟨(R u23 Z2802 23),Z7755,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u76 Z608 76),Z4248,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u30 Z1530 30),Z6086,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2243 43),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2984⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5066 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1843,(R Z6482 u88 88),Z1843,Z1843⟩,⟨(R u113 Z2509 113),(R Z7385 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,(R (R Z5172 u14 14) u78 78),Z1216,Z1216⟩,⟨Z1996,Z6779,Z1996,Z1996⟩,⟨(R u84 Z2673 84),(R Z7637 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z394,(R (R Z3980 u14 14) u78 78),Z394,Z394⟩,⟨Z1408,Z5764,Z1408,Z1408⟩,⟨Z2098,(R Z6977 u88 88),Z2098,Z2098⟩,⟨Z2840,Z7818,Z2840,Z2840⟩⟩,⟨⟨(R Z746 u16 16),Z4592,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6148,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2298 45),Z7167,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1104 30),(R (R Z5099 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1876,(R (R Z6650 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2526 49),(R Z7430 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3756,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1308 30),(R (R Z5188 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2043,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2043,Z2043⟩,⟨Z2748,(R Z7667 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4144 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u84 Z1444 84),Z5803,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2199,(R (R Z7026 u64 64) u128 128),Z2199,Z2199⟩,⟨(R Z2866 u64 64),(R (R Z7845 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z775,Z4692,Z775,Z775⟩,⟨(R Z1621 u93 93),(R Z6240 u16 16),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2319 109),Z7246,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R (R Z5130 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1925 109),Z6692,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z333,Z3817,Z333,Z333⟩,⟨Z1335,Z5297,Z1335,Z1335⟩,⟨Z2060,Z6886,Z2060,Z2060⟩,⟨Z2775,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4177 u14 14) u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6022,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u43 Z2225 43),Z7068,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4764 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6338,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2356 109),(R Z7300 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z4879,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1782,(R Z6450 u88 88),Z1782,Z1782⟩,⟨Z2474,(R (R Z7341 u16 16) u88 88),Z2474,Z2474⟩⟩,⟨⟨(R u84 Z186 84),Z3641,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1167 23),(R (R Z5160 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1981,Z6740,Z1981,Z1981⟩,⟨(R u84 Z2661 84),Z7612,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z372,Z3873,Z372,Z372⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨Z2086,(R Z6934 u88 88),Z2086,Z2086⟩,⟨Z2816,Z7760,Z2816,Z2816⟩⟩,⟨⟨(R u76 Z613 76),Z4364,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R (R Z6100 u64 64) u128 128),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u43 Z2248 43),Z7150,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2988⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R (R Z5070 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1853,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2513 113),(R Z7390 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3686,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1254,(R (R Z5176 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2015,(R (R Z6805 u64 64) u128 128),Z2015,Z2015⟩,⟨(R u49 Z2682 49),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4016,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1412,Z5773,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R (R Z7829 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z750,Z4608,Z750,Z750⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z6165 u64 64) u128 128),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1110 30),(R (R Z5117 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1880,Z6662,Z1880,Z1880⟩,⟨(R u49 Z2532 49),Z7442,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3761,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1313 30),(R (R Z5192 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2048,Z6859,Z2048,Z2048⟩,⟨Z2756,(R Z7673 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4156 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 Z1448 84),Z5819,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2204,(R (R Z7033 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2878,(R (R Z7852 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z810 76),Z4716,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1625,(R Z6264 u16 16),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3575,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1149 23),(R (R Z5134 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1943,(R (R Z6700 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3828,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1343,Z5588,Z1343,Z1343⟩,⟨Z2064,Z6895,Z2064,Z2064⟩,⟨Z2779,(R (R Z7696 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4182 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6032,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u107 Z2229 107),Z7076,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2950⟩,⟨⟨(R Z905 u20 20),Z4769,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1742,(R Z6354 u88 88),Z1742,Z1742⟩,⟨(R u109 Z2361 109),(R Z7304 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3236 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4899,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u107 Z1818 107),(R Z6466 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,(R Z7354 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1173 23),(R (R Z5164 u14 14) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1988,(R (R Z6747 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2665,Z7620,Z2665,Z2665⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨Z1394,Z5754,Z1394,Z1394⟩,⟨Z2090,(R (R Z6945 u64 64) u128 128),Z2090,Z2090⟩,⟨Z2827,Z7797,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z617 76),Z4492,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u29 Z1575 29),Z6116,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2271 107),Z7155,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),(R (R Z5090 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,Z6560,Z1862,Z1862⟩,⟨(R u113 Z2517 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3712,Z276,Z276⟩,⟨Z1284,(R (R Z5180 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2021,(R (R Z6817 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R Z7649 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4121 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,Z5786,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6997,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z7834,Z2853,Z2853⟩⟩,⟨⟨Z755,Z4632,Z755,Z755⟩,⟨Z1591,Z6184,Z1591,Z1591⟩,⟨(R u45 Z2310 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z5121 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1886,Z6674,Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z3765,Z309,Z309⟩,⟨(R u30 Z1319 30),Z5270,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2052,Z6865,Z2052,Z2052⟩,⟨Z2764,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4166 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1452,Z5956,Z1452,Z1452⟩,⟨(R u43 Z2213 43),(R Z7055 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u76 Z820 76),(R (R Z4755 u14 14) u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2328 109),Z7284,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3591,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u23 Z1153 23),(R (R Z5148 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1961,Z6713,Z1961,Z1961⟩,⟨(R u113 Z2613 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3843,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1354 u94 94),Z5611,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2068,(R Z6905 u88 88),Z2068,Z2068⟩,⟨Z2783,Z7724,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z594 76),Z4206,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1484 29),Z6046,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 Z2234 107),Z7091,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2965⟩,⟨⟨(R u84 Z921 84),Z4806,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1768,Z6386,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7320 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),(R (R Z5061 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1830 107),(R Z6474 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3672,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1209 23),(R (R Z5168 u14 14) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1992,(R Z6772 u16 16),Z1992,Z1992⟩,⟨(R u84 Z2669 84),(R (R Z7629 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨Z1399,Z5760,Z1399,Z1399⟩,⟨Z2094,(R (R Z6970 u64 64) u128 128),Z2094,Z2094⟩,⟨(R Z2836 u87 87),Z7805,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1579,Z6126,Z1579,Z1579⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7162 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1097 30),(R (R Z5095 u14 14) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1867,Z6620,Z1867,Z1867⟩,⟨Z2522,Z7419,Z2522,Z2522⟩⟩,⟨⟨Z286,Z3719,Z286,Z286⟩,⟨Z1304,(R (R Z5184 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2029,(R Z6823 u88 88),Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R Z7663 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4132 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z5796,Z1440,Z1440⟩,⟨Z2177,Z7018,Z2177,Z2177⟩,⟨(R Z2862 u64 64),Z7838,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z767,Z4656,Z767,Z767⟩,⟨Z1608,Z6220,Z1608,Z1608⟩,⟨(R u109 Z2314 109),(R Z7233 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R (R Z5125 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1890,Z6682,Z1890,Z1890⟩,⟨(R u113 Z2556 113),Z7476,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3800,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1324 30),Z5274,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2056,(R (R Z6880 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2771,(R Z7682 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4171 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R Z5984 u88 88),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u43 Z2221 43),(R Z7062 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z827 u78 78),(R (R Z4760 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z6304 u88 88),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u45 Z2332 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3102⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3614,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u23 Z1157 23),(R (R Z5152 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1965,Z6723,Z1965,Z1965⟩,⟨Z2626,(R Z7570 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z356,Z3859,Z356,Z356⟩,⟨(R Z1359 u94 94),Z5615,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2078,(R Z6919 u16 16),Z2078,Z2078⟩,⟨Z2787,(R (R Z7747 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z603 76),Z4227,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u30 (R u29 Z1523 29) 30),Z6058,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u107 Z2238 107),(R Z7110 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2976⟩,⟨⟨Z926,Z4859,Z926,Z926⟩,⟨Z1772,(R Z6404 u88 88),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40671 ok40671)
