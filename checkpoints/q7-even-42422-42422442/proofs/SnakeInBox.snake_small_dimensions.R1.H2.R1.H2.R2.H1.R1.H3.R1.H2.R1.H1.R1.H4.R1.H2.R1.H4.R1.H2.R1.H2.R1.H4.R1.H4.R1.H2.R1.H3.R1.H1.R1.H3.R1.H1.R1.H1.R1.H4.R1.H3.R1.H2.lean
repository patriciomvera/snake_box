import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s32294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 8707746005082144538672) (lf 57349)) (node (lf 15503532199) (lf 11274616856) (lf 15503532199) (lf 15503532199)) (node (lf 15906463885) (lf 122606285127700) (lf 15906463885) (lf 15906463885)) (node (lf 136905372803241) (lf 1062952875682791438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 110512261111943) (lf 3187075) (lf 1099008064067895404) (lf 110512261111943)) (node (lf 12819243179) (lf 1144006672784883740) (lf 12819243179) (lf 12819243179)) (node (lf 696403) (lf 122609506680912) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 127553281785876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953443865) (lf 9371810767442782191646) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 846773496096096264) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 13959954512) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 6198817656675055681552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 869299194036617376) (lf 138552693194836) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990887) (lf 6494019602851450667020) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 882808892198256678) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3244369) (lf 134152230699056) (lf 1089541)) (node (lf 31338833158153) (lf 927847081589604376) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 14161510560) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1098966279941685268) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 1597475) (lf 134154378182736) (lf 10403029131)) (node (lf 16040386703) (lf 1144019866924613660) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406084) (lf 5460866824533992112136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 1098968479770247204) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114910844559503) (lf 16644333688) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685041819) (lf 9298275992726942973982) (lf 12685041819) (lf 12685041819)) (node (lf 1728715) (lf 1062952875280138248) (lf 1728715) (lf 1728715)) (node (lf 1121531563521802424) (lf 846770199440212004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269899) (lf 109960827043856) (lf 1269899) (lf 1269899)) (node (lf 15369674949) (lf 9298059838636526469184) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 6789203536828359393292) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 96768432144426) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 129754318340146) (lf 11074183301)) (node (lf 101716705222821) (lf 1008922871206674456) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843434569) (lf 1099000915631702052) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980517101) (lf 8707628896098669903892) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 1597464) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333628944) (lf 1117009263874179100) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777875) (lf 7674512142180183867400) (lf 1777875) (lf 1777875)) (node (lf 7852679253) (lf 1062942981286101034) (lf 7852679253) (lf 7852679253))) (node (node (lf 1204243) (lf 1080980471888609364) (lf 1204243) (lf 1204243)) (node (lf 16913006781) (lf 8265042157312772997160) (lf 16913006781) (lf 16913006781)) (node (lf 1810645) (lf 6493920523659648335884) (lf 1810645) (lf 1810645)) (node (lf 2072701) (lf 97867541135396) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 9298059812248247402512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 9372081002112122585152) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1062952875548573708) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 12617859114) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164743) (lf 3244399) (lf 129754720993336) (lf 22541666164743)) (node (lf 1400875) (lf 927828389891653660) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 14966718512) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 846777894947979284) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 123158389325852) (lf 13892722831) (lf 13892722831)) (node (lf 7852204083) (lf 8855193846986918133790) (lf 7852204083) (lf 7852204083)) (node (lf 8120901717) (lf 6493992579054663139336) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461982863588) (lf 11946688562) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5704491029) (lf 927820693310210064) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028280) (lf 138551351017536) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 1044923083876270092) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9335178535360133824700) (lf 127554355527716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 113254932381720) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 9372081032898448162936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820872) (lf 846766899428884494) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195179) (lf 7231952435987167510576) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8707800048277673082928) (lf 1204357)) (node (lf 31338833174565) (lf 1116985074618007576) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832771213) (lf 1004410478975811604) (lf 14832771213) (lf 14832771213)) (node (lf 9150666052579048063144) (lf 129751902421006) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110512261177481) (lf 3416479) (lf 8707908145663846449220) (lf 110512261177481)) (node (lf 16040468647) (lf 14227767324) (lf 16040468647) (lf 16040468647)) (node (lf 1728659) (lf 1728700) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 130851816718356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389073414974177288) (lf 13087801408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136902151184553) (lf 9371846796239801221150) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007699) (lf 96766150443016) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466033208) (lf 15839002732) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10330573028832560988168) (lf 7600770206279531741200) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 138553498501216) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 7231889365801174908940) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1098981674312433702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 101167015591986) (lf 4630585349)) (node (lf 57728186064937) (lf 1135012667535654936) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 129757338665068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 6567779561946705330196) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 130857453863016) (lf 11476885643)) (node (lf 1071961176731369614) (lf 1080973869248479260) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9003002017000365523092) (lf 6789032397843495747592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085497268139327664) (lf 801732003874881574) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 97317584773261) (lf 17046986878) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819259563) (lf 131952670539816) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 6567833613938326896676) (lf 2056315) (lf 2056315))) (node (node (lf 1279072873654468620) (lf 131951059927056) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302198343) (lf 9150512907644345892928) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 9002812825677532119052) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 97867943788586) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1044938479991849016) (lf 1006706695)) (node (lf 128105521160357) (lf 1117015860944044056) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434513) (lf 1062972119015325738) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 846773496901402644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789794827) (lf 131954482479128) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953460881) (lf 1117015860944044060) (lf 12953460881) (lf 12953460881)) (node (lf 1777815) (lf 747685508200841224) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 828759099197292592) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 9371846801737359360040) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 7231790286609372577804) (lf 778319) (lf 778319)) (node (lf 1711436586065690716) (lf 8707691955289546227748) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 123705863954577) (lf 9150593946049359642640) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 107761535320076) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 127554758180906) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 1044942878306795588) (lf 22541666230281)) (node (lf 3288686629) (lf 1116979577059786780) (lf 3288686629) (lf 3288686629)) (node (lf 132505178595473) (lf 1099000916571226162) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 882808890990297108) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955783) (lf 136347495456796) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825508373) (lf 113260301500446) (lf 3825508373) (lf 3825508373)) (node (lf 6510288921) (lf 90169080578056) (lf 6510288921) (lf 6510288921)) (node (lf 1135043461982748884) (lf 1098979474886524984) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558232961156) (lf 1143993478645219344) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421881) (lf 131954818023496) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764448) (lf 6272631652368769122316) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902398014) (lf 6789167522324991524902) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 335909) (lf 136347495137304) (lf 335909) (lf 335909)) (node (lf 8560262142083443753096) (lf 116011094310920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 846770197963816974) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244337) (lf 8781478938181588418608) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 8707908134668730171440) (lf 1204359)) (node (lf 26940786663433) (lf 13825064984) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906414733) (lf 14161182740) (lf 15906414733) (lf 15906414733)) (node (lf 9150666052578913616040) (lf 792721505279934484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812293645844612) (lf 3539325) (lf 8707908152260916215888) (lf 900812293645844612)) (node (lf 12819194023) (lf 16912449564) (lf 12819194023) (lf 12819194023)) (node (lf 102762089264516544363790356) (lf 13959323728) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 792723705108496420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 16644513960) (lf 9150539910550412492830) (lf 16644513960) (lf 16644513960)) (node (lf 1007643) (lf 8781451894593591590920) (lf 1007643) (lf 1007643)) (node (lf 136905775554793) (lf 6789149506826970382372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946378259) (lf 9371657637358869921808) (lf 1946378259) (lf 1946378259)) (node (lf 11953868501719538221060) (lf 139654083887216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1597603) (lf 6567833600744187363340) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 127554489745446) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 8560172053591711318066) (lf 4630814725)) (node (lf 101716168335525) (lf 1080973869248479256) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967695) (lf 1826976) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 9002749779680795328532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140957195) (lf 1135014318145765392) (lf 134156391448686) (lf 1140957195)) (node (lf 4362477609) (lf 954876376337989660) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 720654014831771656) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 1098969579281874982) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817673) (lf 1080969471201927232) (lf 114909770817673) (lf 114909770817673)) (node (lf 16845791403) (lf 7379562412976084877352) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 720654015100207116) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 8560081973902582349860) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960982613777399830) (lf 7379562399781945344016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 9298113881832055013440) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 8560117989505461846028) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 8707691958588081111082) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 8707746009480191049784) (lf 10134560903)) (node (lf 128104984289417) (lf 1135039055815114776) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192721) (lf 1004403883784994864) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995278) (lf 8781442893991406600212) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9961593097067841052678) (lf 107212987154460) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 132504104607913) (lf 1135039055815114780) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827015) (lf 828750301493657608) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 1062946279820984368) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496403) (lf 1144046259834699888) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114341567) (lf 9298239969427482083368) (lf 17114341567) (lf 17114341567)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 936852087592583204) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123156108132496) (lf 9298275985030361579536) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485861384) (lf 9150593983432754987092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 6789203556619568693296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 1044949475376562256) (lf 79790579942186610048679940)) (node (lf 7315218469) (lf 864783491727163420) (lf 7315218469) (lf 7315218469)) (node (lf 16175079633) (lf 122608164470840) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 12617678868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 13087522846) (lf 1187857) (lf 1187857)) (node (lf 1387172460662915092) (lf 136350046027806) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 15101272277) (lf 8560036922513145774088) (lf 15101272277) (lf 15101272277)) (node (lf 8523800691) (lf 127555966599272) (lf 8523800691) (lf 8523800691))) (node (node (lf 1677910035) (lf 864770297587531792) (lf 1677910035) (lf 1677910035)) (node (lf 106115691323553) (lf 116562057658446) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 846766899294666764) (lf 876645) (lf 876645)) (node (lf 1148555360443678942) (lf 7674638259462424887334) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 92370051022980) (lf 864777994168942616) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695947) (lf 1004399483322499084) (lf 1695947) (lf 1695947)) (node (lf 136904835915977) (lf 846774596010393614) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 936852088397889584) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 8781713125362212110384) (lf 1597579)) (node (lf 57727112241161) (lf 16643981336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963874826322060) (lf 122607358967856) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449960491) (lf 882793497827508244) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 3441023) (lf 8781713142954398154832) (lf 1006739467)) (node (lf 16040583339) (lf 954868679756480540) (lf 16040583339) (lf 16040583339)) (node (lf 134704738771093) (lf 15839518828) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856689) (lf 936838893184614436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520417992841) (lf 16107044899) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819341483) (lf 9150593953745941037086) (lf 12819341483) (lf 12819341483)) (node (lf 1810635) (lf 101164197019656) (lf 1810635) (lf 1810635)) (node (lf 136905641107641) (lf 91270471270436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671579283) (lf 9150341744470226436112) (lf 10671579283) (lf 10671579283)) (node (lf 14295834821) (lf 7600959383852160712768) (lf 14295834821) (lf 14295834821)) (node (lf 7047258181) (lf 7674638245168773726220) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 846773498377797674) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 8707908135768241799218) (lf 13221568645)) (node (lf 97318121824393) (lf 1080977167783411736) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125265038) (lf 1004403882979688484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177963) (lf 6789167512429386874900) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 89620801110040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583834161) (lf 1135020364117164060) (lf 7583834161) (lf 7583834161)) (node (lf 974919) (lf 720657313366704136) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 828755800662409258) (lf 2007157) (lf 2007157))) (node (node (lf 7674638247921714299016) (lf 954873085252239432) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004373065121946) (lf 8855301938875533361192) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369885) (lf 7674485122781442850828) (lf 8389369885) (lf 8389369885)) (node (lf 17114816747) (lf 6789203550022498926628) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282391) (lf 9150449830861283524624) (lf 105014166282391) (lf 105014166282391)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 1044938479052324906) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 8781695115361749106744) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 756691601501437980) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448521) (lf 1044951123838697520) (lf 14027448521) (lf 14027448521)) (node (lf 132507192058063) (lf 846774596413046804) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731956871) (lf 109964249595932) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 1062937482117349384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028053) (lf 882803394237464626) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946361877) (lf 711647907975200784) (lf 1946361877) (lf 1946361877)) (node (lf 17114325151) (lf 116561118134336) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 792721504743063564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 1098981674178215972) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123158188531856) (lf 92361661317144) (lf 123158188531856) (lf 123158188531856)) (node (lf 128107668971721) (lf 9298276029010826690656) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 792721504877281294) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 8781451916583824146480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 1062977068025610344) (lf 79791760605869320014209030)) (node (lf 7315267597) (lf 1008898681950502940) (lf 7315267597) (lf 7315267597)) (node (lf 123709085524113) (lf 14966784056) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 114359142055956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854089) (lf 1080971123556745246) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120705081) (lf 7822284265248361283614) (lf 8120705081) (lf 8120705081)) (node (lf 16711950553) (lf 846770197561163784) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 12751994942) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546503) (lf 1080943082922541072) (lf 10671546503) (lf 10671546503)) (node (lf 106115288670369) (lf 139651802185806) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 7674674288259443916838) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1324080283297005574) (lf 1008893184392282136) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15906513099) (lf 14966423564) (lf 15906513099) (lf 15906513099)) (node (lf 132506789388457) (lf 8560117990604973473806) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473729) (lf 1098981674983522352) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 9002893910262034235440) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 864783491727163416) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906513093) (lf 950356288330924052) (lf 15906513093) (lf 15906513093)) (node (lf 132506789159081) (lf 1071960074937548814) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 92918464454789) (lf 3219847) (lf 15839232108) (lf 92918464454789)) (node (lf 11879669903) (lf 12885426204) (lf 11879669903) (lf 11879669903)) (node (lf 1745107) (lf 127557510332520) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 8781713109969049321492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44533509398541) (lf 900827139132686376) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023593) (lf 7600959365160463040542) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 7231916385199915925512) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 1062977066146562152) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573011789929414664) (lf 86871082516496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1597507) (lf 139652204838996) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 6567806579146423091212) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 936852087726800934) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3293521) (lf 846777896961245234) (lf 872488965)) (node (lf 57728185999397) (lf 954868679756480536) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 14966816928) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 10738630676) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476770955) (lf 89619861569552) (lf 8781713156148537688168) (lf 11476770955)) (node (lf 16040583311) (lf 927851479636181020) (lf 16040583311) (lf 16040583311)) (node (lf 8117540287063797563540) (lf 720652915320127496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8892402629997261095088) (lf 11007164452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88520417976457) (lf 16644595832) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845873331) (lf 105564391079976) (lf 16845873331) (lf 16845873331)) (node (lf 2056403) (lf 1071960074534895624) (lf 2056403) (lf 2056403)) (node (lf 9187586568371679461560) (lf 8707628904894762926116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279038238836817932) (lf 113259361976336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295801989) (lf 9371846814931498893376) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 7231925394598193938444) (lf 7852564549) (lf 7852564549)) (node (lf 3293455) (lf 7231925411090868355114) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 134152364916786) (lf 13221666949)) (node (lf 97318121808009) (lf 1080980466318344216) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523123217) (lf 14161313828) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980484325) (lf 93468420816916) (lf 16980484325) (lf 16980484325))) (node (node (lf 43431850270731) (lf 107215269134360) (lf 43431850270731) (lf 43431850270731)) (node (lf 12953460905) (lf 1135023662652096540) (lf 12953460905) (lf 12953460905)) (node (lf 1827033) (lf 8707529810309797806088) (lf 1827033) (lf 1827033)) (node (lf 68727597867109) (lf 1098971778305130538) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 1135023667417153620) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 6567707499954620760076) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 846777896021721124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843072142) (lf 9298086833846011674640) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 9150512912042392404040) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1071960074803331084) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 8707746001783609655338) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209159) (lf 3342703) (lf 134152767569976) (lf 40133852209159)) (node (lf 1342130965958639626) (lf 954849988058529820) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858284177) (lf 1004403883919212594) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718443) (lf 8707691946493453205524) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 131952334995484) (lf 10671480971) (lf 10671480971)) (node (lf 3422855189) (lf 9150341752166807830558) (lf 3422855189) (lf 3422855189)) (node (lf 5973385241) (lf 846766899026231304) (lf 5973385241) (lf 5973385241)) (node (lf 1135043461982863572) (lf 882806692772347960) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10000416900) (lf 1080943082922508304) (lf 10000416900) (lf 10000416900)) (node (lf 175926223028272) (lf 139650862661696) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 1062937482385784844) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139544861982818492) (lf 9003074047650059616292) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368227) (lf 116553869918232) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 1004384089891045384) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 90169483231246) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391789) (lf 7674674293757002055728) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 8781587024572645507120) (lf 1335429)) (node (lf 22542605918217) (lf 1144006672784883736) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513037) (lf 1044957719029415956) (lf 15906513037) (lf 15906513037)) (node (lf 8855486620552901755048) (lf 738678309751390228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 756683911430455428) (lf 3441021) (lf 9003056050843736145988) (lf 756683911430455428)) (node (lf 12819243151) (lf 15033171996) (lf 12819243151) (lf 12819243151)) (node (lf 1744981) (lf 1827004) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 134150351650836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389090457605750796) (lf 13423370312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12886417576) (lf 8855364983772758523934) (lf 12886417576) (lf 12886417576)) (node (lf 679963) (lf 7231925392399170682888) (lf 679963) (lf 679963)) (node (lf 113643491687329514818043960) (lf 15973220462) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832560971784) (lf 8855148803294062952464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1663171) (lf 139653010145376) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8707628891700623392780) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 12617826342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 1098981675117740082) (lf 2483134469)) (node (lf 57727649128457) (lf 1144019866924613656) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 134154579869812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 6789140490831622602772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 134155988795496) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 1117002666804314140) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 778329) (lf 846753704886501384) (lf 778329) (lf 778329)) (node (lf 1990771) (lf 828753601639153702) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817677) (lf 17047249022) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819194011) (lf 136350717116456) (lf 12819194011) (lf 12819194011)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 6789194542823244169252) (lf 8523849851) (lf 8523849851))) (node (node (lf 1279072873654419468) (lf 136349106503696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912860231) (lf 9298086860234290741312) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 97865930522636) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 846777896424374314) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 1071960077756121144) (lf 2617319431)) (node (lf 128104447385737) (lf 1135030259721961496) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 14161362986) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 7231916391796985692180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794823) (lf 138551552344088) (lf 43432789794823) (lf 43432789794823)) (node (lf 16174817457) (lf 1135030259721961500) (lf 16174817457) (lf 16174817457)) (node (lf 1728711) (lf 765699906710355976) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 103365905481776) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 1144037461594194016) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 8265069178910537269288) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 8559955859918876213260) (lf 1040479) (lf 1040479)) (node (lf 1711436585663037532) (lf 9002839860469435924516) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 123708011454623) (lf 9298167898639304491024) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 9298276015816687157320) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 114358605185036) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 9003074050948594499626) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 1062957276816310340) (lf 40133852274697)) (node (lf 3288686605) (lf 1134993975837704220) (lf 3288686605) (lf 3288686605)) (node (lf 15101206729) (lf 14161428530) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017742) (lf 936852086518841364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892706439) (lf 138551552344092) (lf 13892706439) (lf 13892706439)) (node (lf 7852204069) (lf 116558836432926) (lf 7852204069) (lf 7852204069)) (node (lf 8120901705) (lf 6494001586253917896712) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 12349341752) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 711647907975233552) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421857) (lf 136352864600136) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714698912) (lf 6493992581253686394892) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544365527102) (lf 846770199574429734) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6778331173) (lf 138546786828312) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 122608164077576) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 93468018163726) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309873) (lf 9002839867066505691184) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 8781695110963702595632) (lf 1335431)) (node (lf 57727649128487) (lf 14227767320) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611341) (lf 14966489108) (lf 15906611341) (lf 15906611341)) (node (lf 7449976939) (lf 801728704534691860) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294115631238) (lf 3359103) (lf 8781695128555888640080) (lf 900812294115631238)) (node (lf 11476983951) (lf 17046683676) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632852) (lf 14161674320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 801730904363253796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417992845) (lf 14228676692) (lf 88520417992845) (lf 88520417992845)) (node (lf 136352328261800) (lf 9298113863140357341214) (lf 136352328261800) (lf 136352328261800)) (node (lf 104576584825608356753915930) (lf 846777894142672904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554745) (lf 846768000416923684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378251) (lf 7084306408210998558736) (lf 1946378251) (lf 1946378251)) (node (lf 11953940559313576148996) (lf 138555109113976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 6789194529629104635916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 129753513033766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 8707746006181656166450) (lf 9463472261)) (node (lf 92919941079177) (lf 1117002666804314136) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 1004396186398179364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 90169885884436) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946263563) (lf 1144021517400522768) (lf 1946263563) (lf 1946263563)) (node (lf 3288670225) (lf 1008919572671741980) (lf 3288670225) (lf 3288670225)) (node (lf 680007) (lf 6493893499862860808200) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 11141382182) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559497) (lf 1080971125838446656) (lf 114910844559497) (lf 114910844559497)) (node (lf 855787295240175770) (lf 7600923341861002149928) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 6493893502061884063756) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 8707655926492527198244) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777399822) (lf 7600923328666862616592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 8855446067257749012544) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 8707691942095406694412) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 101166478721066) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 107764488110136) (lf 11208302727)) (node (lf 128105521160329) (lf 1144046255204073496) (lf 128105521160329) (lf 128105521160329)) (node (lf 12396644407632502259728) (lf 116011094638640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203907735787) (lf 9002803822876323872788) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87420906365067) (lf 1335324) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030800529) (lf 1144046255204073500) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023623) (lf 103364831543304) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 1098975076840013872) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946329107) (lf 1135043456478969976) (lf 1946329107) (lf 1946329107)) (node (lf 140200686117023) (lf 9298275998224501112872) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 738678309214519308) (lf 2089183) (lf 2089183)) (node (lf 139104664527037) (lf 1044938478649671716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123158188531870) (lf 9372062961325334003728) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595147913) (lf 9298167936022699835476) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8781316789903305113614) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 7231925414389403238448) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 1062963873886077008) (lf 79791760533807327459983364)) (node (lf 7315218445) (lf 900812289282998300) (lf 7315218445) (lf 7315218445)) (node (lf 15101206673) (lf 1062972119954849848) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946225) (lf 8707745989688981749780) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9346855575561) (lf 900809546275553310) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 138549069316126) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 91268592222216) (lf 14564368585) (lf 14564368585)) (node (lf 8523800679) (lf 129754989854828) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080579607) (lf 900799095143366672) (lf 2080579607) (lf 2080579607)) (node (lf 106115557171377) (lf 131955220676686) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 7231862344203410636812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443547838) (lf 8560081975002093977638) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125355601207458) (lf 900806791724777496) (lf 125355601207458) (lf 125355601207458)) (node (lf 1925323) (lf 116011094343692) (lf 1925323) (lf 1925323)) (node (lf 136904835915945) (lf 8560090969007209201678) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375425) (lf 1044938479454978096) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 9003074054247129382960) (lf 1335443)) (node (lf 31339370061861) (lf 16912449560) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472298791052) (lf 116010423418930) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040960235) (lf 1044923084413141012) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3473791) (lf 9003074071839315427408) (lf 2885787659)) (node (lf 16040419471) (lf 1008911876090232860) (lf 16040419471) (lf 16040419471)) (node (lf 121510330671253) (lf 16376291444) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057660081) (lf 1044925284241702948) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97316511015049) (lf 16107462768) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819341467) (lf 9298167906335885885470) (lf 12819341467) (lf 12819341467)) (node (lf 2056413) (lf 882808890184990728) (lf 2056413) (lf 2056413)) (node (lf 136904835801273) (lf 6494019616045590200356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579275) (lf 9297915697060171284496) (lf 10671579275) (lf 10671579275)) (node (lf 13490495621) (lf 8265042170506912530496) (lf 13490495621) (lf 13490495621)) (node (lf 7047258149) (lf 8707655913298387664908) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 7231916403891613597738) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8781695112063214223410) (lf 10000375941)) (node (lf 128104984289447) (lf 1117005965339246616) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092016033906830) (lf 116011094540324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 846770198366470164) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 286744) (lf 9731940491) (lf 9731940491)) (node (lf 7583703057) (lf 1144027563506122780) (lf 7583703057) (lf 7583703057)) (node (lf 581655) (lf 6272559592575707807752) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 103365502828586) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7674638256168252850316) (lf 1080973874818842696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126003272882405530) (lf 9150449844055423057960) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305045) (lf 78074720927756) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 846774597486788644) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282383) (lf 9298023783451228373008) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 9298239982621621616704) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 882808890453426188) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 1062952877561839658) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 127555697705016) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 10603446300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15101206735) (lf 1044957720908464176) (lf 15101206735) (lf 15101206735)) (node (lf 16175194343) (lf 8707664924895688933396) (lf 16175194343) (lf 16175194343))) (node (node (lf 113809185431687) (lf 113260637044764) (lf 113809185431687) (lf 113809185431687)) (node (lf 133052920774802) (lf 92369580261406) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777753) (lf 1098966279136378888) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 1044932980823097394) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 9663873040) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 123158187999296) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 828750301762093068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703804) (lf 12617809956) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 229400) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 9372063005305799114848) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 828750301896310798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 9002812845468741419056) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014209028) (lf 3473785) (lf 1071984267280367720) (lf 79791760605869320014209028)) (node (lf 7315169293) (lf 1080956277062172700) (lf 7315169293) (lf 7315169293)) (node (lf 132505178546321) (lf 116011631607876) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 8707908119275567382548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 1144021518340046878) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 8265006123018195828766) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 8707628889501600137224) (lf 16711885001) (lf 16711885001)) (node (lf 17114783987) (lf 1062957274937262148) (lf 17114783987) (lf 17114783987))) (node (node (lf 86871553228934) (lf 1116971880478375952) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 123159530176596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 6789149493632830849036) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371))) (node (node (lf 10847144904496058220550) (lf 1080950779503951896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027415693) (lf 116011094360078) (lf 14027415693) (lf 14027415693)) (node (lf 136904835899561) (lf 882808890587643918) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506497) (lf 12617908272) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 107763951239216) (lf 1106053)) (node (lf 1384489) (lf 900812289282998296) (lf 1384489) (lf 1384489)) (node (lf 14027366541) (lf 116011094409236) (lf 14027366541) (lf 14027366541)) (node (lf 136904835670185) (lf 1098981672701820942) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110510650499205) (lf 3375485) (lf 15973449838) (lf 110510650499205)) (node (lf 16040468651) (lf 13422362652) (lf 16040468651) (lf 16040468651)) (node (lf 1728707) (lf 129756533588076) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 9003074038853966594068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 44533509398537) (lf 1080971124227833896) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023577) (lf 8855337962174994251806) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 7674638242969750470664) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 1099005863165591656) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560988180) (lf 7084261372214724771856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 6789167508031340363788) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1044938478783889446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 8707691962986127622194) (lf 1409359877)) (node (lf 57727112224777) (lf 1080969471201902616) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 122608701145156) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 6272631656766815633428) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 107212047613968) (lf 9003074085033454960744) (lf 13624254603)) (node (lf 855780697633505422) (lf 954873077803057180) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9003002018649834406036) (lf 6493884492663606050824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919390896) (lf 765703206855852070) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 97316510998665) (lf 16912769148) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684976283) (lf 116559507521576) (lf 12684976283) (lf 12684976283)) (node (lf 1728667) (lf 12617580552) (lf 1728667) (lf 1728667)) (node (lf 1121531562716496056) (lf 9002776810074652622884) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 8265069192104676802624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 8560090967907697573900) (lf 6778560549) (lf 6778560549)) (node (lf 3326223) (lf 8560090984400371990570) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 882808893406216248) (lf 13221798021)) (node (lf 128104984289445) (lf 1117009263874179096) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 14966620196) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 6567833605142233874452) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 43431850270727) (lf 109964249595928) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879653521) (lf 1144030862041055260) (lf 11879653521) (lf 11879653521)) (node (lf 1777863) (lf 81372987424776) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 11409817642) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 1144030866671910996) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 9150485872852442087464) (lf 69823350956063) (lf 69823350956063)) (node (lf 2072797) (lf 6789068428839538032652) (lf 2072797) (lf 2072797)) (node (lf 1711436586065756268) (lf 7674674287159932289060) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140077751713934) (lf 9371873810140984098832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 9150539933640156676168) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1098981672567603212) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 107763548586026) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 12752224318) (lf 13745036271621)) (node (lf 1400971) (lf 1008893184392282140) (lf 1400971) (lf 1400971)) (node (lf 132506252353743) (lf 1062965522482430002) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 9002839851673342902292) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 131954482479132) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852154917) (lf 105563719991326) (lf 7852154917) (lf 7852154917)) (node (lf 6510288969) (lf 7231862342004387381256) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498644) (lf 1044936279357980728) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 1116971880478343184) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187619047669808) (lf 116561655005256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 1098966279404814348) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 129753378816036) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 123151744991256) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 116009215262728) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 846767998940528654) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178801) (lf 8560118009296671146032) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 9002947953457562779696) (lf 1597573)) (node (lf 57727112241189) (lf 12885426200) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611397) (lf 1062965520469164052) (lf 15906611397) (lf 15906611397)) (node (lf 9150634525732254580904) (lf 747685509006147604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900799099506311300) (lf 3473789) (lf 9003074065242245660740) (lf 900799099506311300)) (node (lf 16040583345) (lf 16107044892) (lf 16040583345) (lf 16040583345)) (node (lf 64327135043605) (lf 1062965523690389572) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 747687708834709540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750792) (lf 13826023502) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 136352328261800) (lf 9150512888952648220702) (lf 136352328261800) (lf 136352328261800)) (node (lf 1007691) (lf 8560090965708674318344) (lf 1007691) (lf 1007691)) (node (lf 13872496543862660726840) (lf 16375873652) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 9150296708473952649232) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 9002776796880513089548) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 107763280150566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 12617924658) (lf 4630618117)) (node (lf 57728185999369) (lf 927851479636181016) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 134155385176180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 846766899831537684) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 900827137522073616) (lf 130857722298476) (lf 1155085)) (node (lf 1071961176328683662) (lf 1135017065582231580) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729159) (lf 7231754255613330292744) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 103365234393126) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 16845889707) (lf 138549740404776) (lf 16845889707) (lf 16845889707)) (node (lf 9224371956932425629850) (lf 129751499767816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615723) (lf 846773497975144484) (lf 8389615723) (lf 8389615723))) (node (node (lf 1302559) (lf 138548129792016) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 8265096213702441074752) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 846777894411108364) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 7231952432688632627242) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 1098981675520393272) (lf 2617368583)) (node (lf 101716705222793) (lf 1144037459110920216) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750363153) (lf 14966669354) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 8560081965106489327636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961376916589078724614) (lf 139648916504600) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174686353) (lf 1144037459110920220) (lf 16174686353) (lf 16174686353)) (node (lf 2023635) (lf 792721504474628104) (lf 2023635) (lf 2023635)) (node (lf 8389566565) (lf 936845490254381104) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 1144037463741677664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114341567) (lf 8855364989270316662824) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 8707529812508821061644) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 101166076067876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123708011454609) (lf 9371954874934276915216) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527523827993837576) (lf 9150539936938691559502) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 129753781469226) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 1071964476071067716) (lf 40134926016521)) (node (lf 7315267627) (lf 1144001175226662940) (lf 7315267627) (lf 7315267627)) (node (lf 16174948553) (lf 14966734898) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 1062952876085444628) (lf 1974385) (lf 1974385))) (node (node (lf 13892837519) (lf 139651063988252) (lf 13892837519) (lf 13892837519)) (node (lf 7852204053) (lf 123155906297886) (lf 7852204053) (lf 7852204053)) (node (lf 5973286937) (lf 6789149491433807593480) (lf 5973286937) (lf 5973286937)) (node (lf 8523817079) (lf 107764757299268) (lf 8523817079) (lf 8523817079))) (node (node (lf 14228299908) (lf 756683904920027152) (lf 14228299908) (lf 14228299908)) (node (lf 106115691389105) (lf 138551887888456) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 6567779557548658819084) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884494345342271550) (lf 8707628905994274553894) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303109) (lf 139646432673816) (lf 303109) (lf 303109)) (node (lf 7181295691) (lf 1004392886252634124) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 846773496498749454) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522869) (lf 101166881374256) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 9003056039848619868208) (lf 1597575)) (node (lf 31338833174537) (lf 15033171992) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298791108) (lf 116009483894820) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7315742795) (lf 828750302298963988) (lf 7315742795) (lf 7315742795))) (node (node (lf 900812294115631236) (lf 3383707) (lf 9003056057440805912656) (lf 900812294115631236)) (node (lf 16040419495) (lf 900825483422728220) (lf 16040419495) (lf 16040419495)) (node (lf 102762974708232082422267924) (lf 15570108499) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 828752502127525924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015053) (lf 15033720928) (lf 97316511015053) (lf 97316511015053)) (node (lf 136352328261800) (lf 9371900839435329765406) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827037) (lf 8560117987306438590472) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 7674593222366639472676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080595987) (lf 8264898028930557345808) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115941660810297348) (lf 139654620758136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 846773496364531724) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 6567833617236861780010) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8560226096787239862322) (lf 10000343173)) (node (lf 128104447402149) (lf 1135017065582231576) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 1004399484933111844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314408036) (lf 91269397528596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559941) (lf 10938974232) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583703081) (lf 1080977167783411740) (lf 7583703081) (lf 7583703081)) (node (lf 974931) (lf 846754804398145544) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 792727003643379754) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844690577) (lf 1135014321366990912) (lf 114910844690577) (lf 114910844690577)) (node (lf 1126004373065187498) (lf 7822284270745919422504) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369941) (lf 6789041407241773760524) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 9002803831672416895012) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777367054) (lf 8265006115321614434320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 9298167925027583557696) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 8781478918390379118604) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 882808892466692138) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 114361557975096) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 1135043453861691416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12396716465226540187664) (lf 950367285326413872) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194347) (lf 96766955749396) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 1597468) (lf 9731956875) (lf 9731956875)) (node (lf 132504104607889) (lf 1135043453861691420) (lf 132504104607889) (lf 132504104607889)) (node (lf 1630359) (lf 936836692550746120) (lf 1630359) (lf 1630359)) (node (lf 139104664576213) (lf 11812470832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704425491) (lf 1144052856904466556) (lf 5704425491) (lf 5704425491)) (node (lf 1564831) (lf 109964048269376) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 747685508469276684) (lf 1826975) (lf 1826975)) (node (lf 139104664395965) (lf 1062952877159186468) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008911880453079184) (lf 9372080975723843518480) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 9371954912317672259668) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 738678309348737038) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 8560090987698906873904) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 1071971073140834384) (lf 79791760605864921497911300)) (node (lf 3288637453) (lf 927833887449874460) (lf 3288637453) (lf 3288637453)) (node (lf 16174948497) (lf 1099000916973879352) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913489) (lf 9002893894868871446548) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175854093) (lf 900827138461597726) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543145) (lf 139648580960286) (lf 4362543145) (lf 4362543145)) (node (lf 16711885013) (lf 6567806576947399835656) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 130854501482606) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 927820693310242832) (lf 1677910023) (lf 1677910023)) (node (lf 106115557171361) (lf 136353267253326) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 8707601870102859120652) (lf 1892581) (lf 1892581)) (node (lf 1148555359906676926) (lf 96768163708966) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026913085091496068) (lf 927828389891653656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663115) (lf 1062972117002059788) (lf 1663115) (lf 1663115)) (node (lf 128108608430249) (lf 8707664921597154050062) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408193) (lf 1062952877964492848) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 129754184122416) (lf 1597587)) (node (lf 26940786647049) (lf 17046683672) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970471896088716) (lf 122607493185586) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846266603) (lf 1062937482922655764) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3506559) (lf 129756331606096) (lf 2885804043)) (node (lf 12819161231) (lf 1080969471201902620) (lf 12819161231) (lf 12819161231)) (node (lf 134705007206549) (lf 16376389748) (lf 134705007206549) (lf 134705007206549)) (node (lf 132506789224625) (lf 1062939682751217700) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 97317584773263) (lf 16107044931) (lf 97317584773263) (lf 97317584773263)) (node (lf 16845889725) (lf 9371954882630858309662) (lf 16845889725) (lf 16845889725)) (node (lf 1810587) (lf 936852085713534984) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 6567806592340562624548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302683) (lf 9371702673355143708688) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 8855337980866691924032) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 9002803818478277361676) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 8707655929791062081578) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8781713126461723738162) (lf 11074117765)) (node (lf 128105521160359) (lf 1135020364117164056) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 122608164306980) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 7231889370199221420052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940485) (lf 1335320) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446953) (lf 1008922871206674460) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 6493920521460625080328) (lf 974871) (lf 974871)) (node (lf 68727329415253) (lf 882798996190953514) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7674638256168252850312) (lf 1135017070347386952) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004372394033306) (lf 9298023796645367906344) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843421) (lf 720657313635139596) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 8707664933691781955620) (lf 2056435) (lf 2056435))) (node (node (lf 8191075032088930599054) (lf 9371810759746200797200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 40136939708425) (lf 9298276011418640646208) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 936852085981970444) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1071960076816597034) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3195245) (lf 8781713129760258621496) (lf 1122313)) (node (lf 8560118009301034123400) (lf 864777994168942620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948559) (lf 1098994319367241776) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 9002812830075578630164) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671497359) (lf 116559171977244) (lf 10671497359) (lf 10671497359)) (node (lf 3825623077) (lf 7084306415907579953182) (lf 3825623077) (lf 3825623077)) (node (lf 6510288981) (lf 10738532360) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 1062947379332612146) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704458261) (lf 864770297587499024) (lf 5704458261) (lf 5704458261)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 103364831576076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054572732) (lf 107763145932836) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 105557411463192) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 9372081019704308629600) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 936836692953399310) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 97868346441776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 15570796648) (lf 92918464454791)) (node (lf 1351139265060618276) (lf 1116985074618007580) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 132506252353681) (lf 114361826435152) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 8781695095570539806740) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398543) (lf 11275624488) (lf 44533509398543) (lf 44533509398543)) (node (lf 8120639529) (lf 9150449838557864919070) (lf 8120639529) (lf 8120639529)) (node (lf 778333) (lf 6567833598545164107784) (lf 778333) (lf 778333)) (node (lf 17114783975) (lf 1098986071956291652) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301641) (lf 1134986279256293392) (lf 31337759301641) (lf 31337759301641)) (node (lf 869299194305118368) (lf 131955623329876) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 846767998806310924) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 8707691956389057855526) (lf 3195139) (lf 3195139))) (node (node (lf 10847144904496058220550) (lf 1116979577059786776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906463941) (lf 122608164126734) (lf 15906463941) (lf 15906463941)) (node (lf 128108474212521) (lf 936852086116188174) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522881) (lf 7674728336952530599984) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 8560226095687728234544) (lf 1138821)) (node (lf 26940786663461) (lf 1080956277062172696) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906611409) (lf 122608164175892) (lf 15906611409) (lf 15906611409)) (node (lf 9150666052579048063176) (lf 12617629710) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110512261111941) (lf 3391869) (lf 16376103028) (lf 110512261111941)) (node (lf 11879637135) (lf 13825064988) (lf 11879637135) (lf 11879637135)) (node (lf 1990867) (lf 134154580099188) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 129752305074196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035244958226898321416) (lf 12886237248) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 66524279021593) (lf 9150485867354883948574) (lf 66524279021593) (lf 66524279021593)) (node (lf 680011) (lf 8560081958509419560968) (lf 680011) (lf 680011)) (node (lf 13872496543863466164280) (lf 15570567272) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84628054252196339615170568) (lf 7379409277394614468624) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1614019) (lf 136354475212896) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 846770197829599244) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1071960076548161574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 9002839868166017318962) (lf 2483101701)) (node (lf 31339370061833) (lf 1116998268757737496) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 129756533358700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 6493992585651732906004) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 13087408144) (lf 129757942218856) (lf 11476787339)) (node (lf 1071961176731369638) (lf 1008916274136809500) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9002984002601856041108) (lf 6567671468958578475016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367650955440) (lf 792724804620124198) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114908697043081) (lf 16913031292) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845873323) (lf 123156577386536) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (node (lf 1121530463204868280) (lf 93469494558756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279072873654468628) (lf 123154966773776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 8855365002464456196160) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 8707664920497642422284) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 8707664936990316838954) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 936852088934760504) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 1135023662652096536) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 1004399485335765034) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 6789194534027151147028) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 116561319460888) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 1080987063388209180) (lf 16174686377) (lf 16174686377)) (node (lf 2023641) (lf 738678308946083848) (lf 2023641) (lf 2023641)) (node (lf 8389599349) (lf 801737501433020464) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 1080987068958376032) (lf 10403094675) (lf 10403094675)) (node (lf 174826644299806) (lf 9298059825442386935848) (lf 174826644299806) (lf 174826644299806)) (node (lf 794719) (lf 846758103201513484) (lf 794719) (lf 794719)) (node (lf 1711436586065756252) (lf 8560118002699601379364) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 106113677910161) (lf 9150539902853831098384) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 9371954905720602493000) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 12617613324) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 8707908131370195288106) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 936856487249707076) (lf 22541666164741)) (node (lf 1925291) (lf 1080950779503951900) (lf 1925291) (lf 1925291)) (node (lf 123709085573265) (lf 1062972119552196658) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671480967) (lf 136347495194652) (lf 10671480967) (lf 10671480967)) (node (lf 7852154901) (lf 109961766567966) (lf 7852154901) (lf 7852154901)) (node (lf 8120967257) (lf 8560027915313891016712) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980628) (lf 1062950677867495480) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14228299922) (lf 1134986279256260624) (lf 14228299922) (lf 14228299922)) (node (lf 175926222979120) (lf 123158724870216) (lf 175926222979120) (lf 175926222979120)) (node (lf 8302034753247350751392) (lf 10738565132) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 134151425392676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 131948911755288) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 1004400582565707784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 6789167509130851991566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211569) (lf 8707691961886615994416) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 114361021104176) (lf 1138823)) (node (lf 31339370061863) (lf 13422362648) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832672909) (lf 1062972117538930708) (lf 14832672909) (lf 14832672909)) (node (lf 9150666052579047833768) (lf 765699907515662356) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 129755526299716) (lf 7379454313395251101828)) (node (lf 16040468623) (lf 16643981340) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632900) (lf 14161576004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 765702107344224292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389090457605734408) (lf 14227767331) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16644571321) (lf 9371873817837565493278) (lf 16644571321) (lf 16644571321)) (node (lf 614427) (lf 8707664918298619166728) (lf 614427) (lf 614427)) (node (lf 13872496542763149099064) (lf 6494001601647080685604) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2080612379) (lf 9297870661063897497616) (lf 2080612379) (lf 2080612379)) (node (lf 11953940565910847266882) (lf 138554572243056) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990819) (lf 93467883945996) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 114360350015526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 7674728338052042227762) (lf 4630683653)) (node (lf 97318121824421) (lf 954873077803057176) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644899552838074382) (lf 1310803) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501035) (lf 8707601874500905631764) (lf 8389501035) (lf 8389501035))) (node (node (lf 15944059559947) (lf 1080971122617221136) (lf 134156257230956) (lf 15944059559947)) (node (lf 1450033) (lf 1144024264971190300) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 76974940848136) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 1062940782262845478) (lf 16846332147) (lf 16846332147))) (node (node (lf 97317584773257) (lf 1008913531800387648) (lf 97317584773257) (lf 97317584773257)) (node (lf 12013887643) (lf 139649252048936) (lf 12013887643) (lf 12013887643)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 7674638258362913259556) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960965571011592206) (lf 139647641436176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 9150539929242110165056) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 7231952416195958210572) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 8560118005998136262698) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 12617973816) (lf 9597689991)) (node (lf 128105521225897) (lf 1117024657037197336) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843385361) (lf 1004400585250062384) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573222) (lf 8707655917696434176020) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9961593089371192508422) (lf 139651063988248) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 106114751733905) (lf 1117024657037197340) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728663) (lf 801728703729385480) (lf 1728663) (lf 1728663)) (node (lf 8389566549) (lf 1044931881311469616) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 1135039060579942512) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 8855446054063609479208) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 9002677717688710758412) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 882808892064038948) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105563922088080) (lf 9372026932528314974224) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135754527527676485877768) (lf 9298276019115222040654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 129751768203276) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 134151828045866) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 13154877508) (lf 40134926082057)) (node (lf 2885984269) (lf 11274616860) (lf 2885984269) (lf 2885984269)) (node (lf 14027399313) (lf 116011094704184) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 1098981673104474132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600770206283894702214) (lf 10940039198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852040213) (lf 131951999451166) (lf 7852040213) (lf 7852040213)) (node (lf 8120901657) (lf 846767998537875464) (lf 8120901657) (lf 8120901657)) (node (lf 8121147495) (lf 114361827065936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 9663905808) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 139651399532616) (lf 106115691389089) (lf 106115691389089)) (node (lf 843877) (lf 6789140486433576091660) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 6789194543922755797030) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 827429) (lf 10603446296) (lf 827429) (lf 827429)) (node (lf 5302214667) (lf 1004396184787566604) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 7674638246268285353998) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244351) (lf 882808892869345328) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 127555160834096) (lf 1204363)) (node (lf 57728185999399) (lf 16107044888) (lf 57728185999399) (lf 57728185999399)) (node (lf 990906280788394124) (lf 122606553661476) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7315742763) (lf 103364831641620) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3408255) (lf 127557308317776) (lf 1138699)) (node (lf 12819193999) (lf 927847081589604380) (lf 12819193999) (lf 12819193999)) (node (lf 134704738771141) (lf 1099008065611399276) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 103365100175396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059469) (lf 15033983072) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819341491) (lf 8855446048566051340318) (lf 12819341491) (lf 12819341491)) (node (lf 1810643) (lf 8707691939896383438856) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 8560036937906308562980) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2080595979) (lf 8855193839290336739344) (lf 2080595979) (lf 2080595979)) (node (lf 11953940565910645915652) (lf 139654889193596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 7231916387398939181068) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 6789194546121779052586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 114361155321906) (lf 11074084997)) (node (lf 101716705222823) (lf 1144024264971190296) (lf 101716705222823) (lf 101716705222823)) (node (lf 8781650092566125297806) (lf 1004400584444756004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 6494019607249497178132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946296333) (lf 13086457880) (lf 1946296333) (lf 1946296333)) (node (lf 4362477585) (lf 1117005965339246620) (lf 4362477585) (lf 4362477585)) (node (lf 778263) (lf 8781289765007005958152) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 801734202898137130) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6493974569610265067656) (lf 1144021520621748288) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004373065187482) (lf 8265006128515753967656) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6241820701) (lf 846754804666581004) (lf 6241820701) (lf 6241820701)) (node (lf 17114816755) (lf 96768029491236) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615247) (lf 8855301925681393827856) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 9371954901322555981888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 9002839847275296391180) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 936852087995236394) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 8707908139066776682552) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 1144052852273938456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716473473078722576) (lf 950373882396278832) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735783) (lf 6789203541226405904404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87420906365063) (lf 107215269134364) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 1144050653250650140) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2023575) (lf 1044923083607834632) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 828760198708920370) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496389) (lf 79166716444688) (lf 15944596496389) (lf 15944596496389)) (node (lf 2089151) (lf 113262583201856) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 765699906978791436) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 1071960076413943844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880453079184) (lf 86863432089624) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 9150666047623862812768) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 765699907113009166) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 8707664940288851722288) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 13960183888) (lf 79791760605869319544422404)) (node (lf 7315267621) (lf 954855485616750620) (lf 7315267621) (lf 7315267621)) (node (lf 132506252353737) (lf 14161477688) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 8707800032884510294036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898509) (lf 954870333990141982) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543129) (lf 7379562407478526738462) (lf 4362543129) (lf 4362543129)) (node (lf 15101272265) (lf 6789167505832317108232) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 1540256) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546515) (lf 1008885487810871312) (lf 10671546515) (lf 10671546515)) (node (lf 106115557105825) (lf 138552290541646) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925349) (lf 9002749775282748817420) (lf 1925349) (lf 1925349)) (node (lf 1148553160883421374) (lf 846777896155938854) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 125355399856260) (lf 954849988058529816) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027415749) (lf 14161117196) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803301) (lf 846777894545326094) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440961) (lf 1071960077219250224) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 130853695766576) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 900825483422728216) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298741900) (lf 122607895838776) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726091) (lf 1071944682177413140) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3539327) (lf 130855843250256) (lf 9597722763)) (node (lf 16040583335) (lf 1116998268757737500) (lf 16040583335) (lf 16040583335)) (node (lf 134704470204565) (lf 5239505895649074839560) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 1071946882005975076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817679) (lf 16107724912) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685041835) (lf 9150666011339979096094) (lf 12685041835) (lf 12685041835)) (node (lf 1827019) (lf 1044938476770623496) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 6789167521225479897124) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269907) (lf 105562780467216) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 96766418878476) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 9002803834970951778346) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 9003074055346641010738) (lf 13221601413)) (node (lf 128104447402121) (lf 1144027563506122776) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 1062972118612672548) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177957) (lf 8560054943508725055508) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174300680324) (lf 548888) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446929) (lf 1080980466318344220) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 846758102933078024) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566579) (lf 1044928582776586282) (lf 8389566579) (lf 8389566579))) (node (node (lf 7674638256168252833928) (lf 1008922877850550356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980123837) (lf 9371810772940340330536) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 6272559594774731063308) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 9002812838871671652388) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104918) (lf 9150485859658302554128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1044938477039058956) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 1098981674580869162) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3162479) (lf 9003074058645175894072) (lf 13745036271623)) (node (lf 8560118009301034107016) (lf 900806791724777500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448465) (lf 14161412144) (lf 14027448465) (lf 14027448465)) (node (lf 17114734831) (lf 97866467393556) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124972175) (lf 116561319460892) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825623061) (lf 7379454321087469649950) (lf 3825623061) (lf 3825623061)) (node (lf 5973385289) (lf 6125057697579801018376) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618513108) (lf 1098976176351641650) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946329093) (lf 900799095143333904) (lf 1946329093) (lf 1946329093)) (node (lf 35738356228145) (lf 136352327729216) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 882793497290637324) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548160517701820) (lf 114360215797796) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 352291) (lf 109955994845208) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 9298276037806919712880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 10738581518) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 846777896827027504) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110510650499207) (lf 3539321) (lf 1071986466303623276) (lf 110510650499207)) (node (lf 11879669927) (lf 1134999473395925020) (lf 11879669927) (lf 11879669927)) (node (lf 8855446076609906933904) (lf 116012436914256) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 9003056024455457079316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175837705) (lf 13087604776) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639513) (lf 9298023791147809767454) (lf 8120639513) (lf 8120639513)) (node (lf 761939) (lf 6789194527430081380360) (lf 761939) (lf 761939)) (node (lf 1144050661371822310) (lf 13154648132) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 31337759285257) (lf 1143993478645252112) (lf 31337759285257) (lf 31337759285257)) (node (lf 869299194305052832) (lf 136353669906516) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 101166210285606) (lf 3227907) (lf 3227907))) (node (node (lf 11342766215) (lf 1134993975837704216) (lf 11342766215) (lf 11342766215)) (node (lf 13624713357) (lf 116009215361044) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803273) (lf 1044938477173276686) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 8560172052492199690288) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p32294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b148ca5149836245241b25147a28e0d8a908c14f034d47c62a791f0a41f124c414882d1112211c43a8897111e1c143b3866f0e8548362f58874a4171b2438452098a8e139c2989156a40f21d438452058cc647fa901d18b10e548061d48831912a20c425f51ff8df61bf42c944778a9e11dc27b85648ffb1ffc3fe51fd913620664358818a3f71cbc3b951f980d606228fbc2bf06cd47d60ad8184a3e7139c299855ca31b1da48c6855ca3e311f42b551ef8aaa0d6485c51ed89d647ae2ec870c8ab313942258558a3d3121c29651e78b96182a8f2c4b9079d18de29e84710ac917de2fb86370b25471e19f91c6a3c705640d351e180d6060a31bc6370e661d628efc5ad03e5476e2aa91daa3bb1394226855aa3b70d2c85c44a58a8612928c0c5332301476606e81d8a33b1fcc3fd8895108e1f24422919d036144a62419128a3af46040b9884903621f4e3ff87d2a3ab14f42398566a3a714cc2749181030a474642091cf90f21ed28e6c6f90dea164a8e5c889110e1d228e4c43d079d471e39a875ca38b1fcc3fd8895108e1f2442281b10a0a15728a5d14b0361451e8a38892a38715541aa90b8a34f152c29991a6a383154c1a981bf0a561dca8dfc7390e6e164a8dec4870e6e1ada8ddc5530e760d643bc51b98906150425251b7890612928dac399094146ce22f83f1082d46c62d38644a35f02b40d451ad835202b409b51ab890612828d4c8471089469e27491910ab946960d391a3a2a61eca8a1c18f02e6450c0d850c7a18e061204ac55306b6197c3bb40938126001404a51a18a7e1d728cfc7c9112a1fcc1b147278b8a169c393519d896215728cdc6d30db6466633186650b25465e32f8770a32b056c8adc48122b5195e2d486e68ca7194c32b8592a2cb152c8b251938dd61c928b2c55d107a22543e4889322c9459e29c9166a2ff153c8bf516b89c612048b5519186c2463e42288470ff5463641e918b912a224a8c4c0f30349461e39a91858a8a19043af5167868a459a8c1c5050e8d4606274855ca2ff13d429d8568a2fb1da4449889522f71fcc1b0515d8a9e45728bcc889110d45de445882b092545d64168847111e1d1a415c879105545ce29b917189021374249916fa1ba42da8b6c8871112225a8b5c493030a45a641488890f65459e2a5872b228a221c44487cb112e45960d884bd0ed1458e1ab8772a2c31cec37b915f8aa60d343b9515d89f245428adc493105621e43e081a6a2b317143b851578e8e157440dc81b110d455635c87468daf1b4436b85928fa3211c3e850d7a1ae069a8a9c8890f7d454629f8568a29f1c248a6c845108e21f28a5c36122931f248a3c8950fe545163958746a287069c8a0c7c9112a1ef2878c54f21e144fe27a8720a27b0ea41e5513b8a820e6425147d5860a13bc0c445d180ea1f54440878c8b9f17442e784d8a273448c358801d0b2501660f185d100b144de43e9135908e1ee2899c5b5093e1ba2898c5a70c1144be08a80bea25b1a642d385cb04761822895c5b50dc144a629d84a4a24f13ec3028722872f0e141cb512587fe14b2891c1e70d620b6a403c83b100d448620084130a59447e3a98340a23b052488dc03b02c544661c2848d072933960f38ce4a22f16a430547278d1a182a02cc05904051c7e38f84c70e4d215e4388856a22b186c32251138342067c00f511186920cca3ccc8830f31443e2a2875ca21b2254439477b8ef6000a885c19f066d1df63be8002a21316cc3225107a1fe0b02882c3850b4612341cb510383c201040fb47bb881a0ff4296478b8f161eea3b1c52708351d6e3ad851b0ec544062e2860890a3078401e81f08fb322043ea47818f021f623c3c5730f0e214230fc61d0c3e14b287fc7d511021f9287ec6b10dc143ee0f086b10b6e07dc00482daa1f31f5c3f0c8830fc11f7e1c380450b720e9220fc8810fbd106620f8519083143de1fa841aa1eb1e6c402c871100943ce0f080450b7207d2426c781109a15ca878c53b09e2159a0fdc1df009a07ea877c8950f9143b62d58606a1d716c43ac50e98d621b92873c303060a28024e8c3071419271e4e386cf13a142c685890aa87d3012c1f450b1a15e19bc8584b0784ba09542d68606960b21dc43c87f68c23184456f8b070bb62c1258fc86b101d2b8e2a784f708f2159a308c61115c6176457046118bba177c58f460f8c2215d43074ce78426081c67350e58a9e13e42b450e38a9e116c1f88434a1a7154486950e1814602fa311c6230cd5437e39f873d0b25189686081c50337066c00f43e98b8207f21f1c3e9098a0f8a311c6250c4614b286ec83f0bd7222441445e98bd615bc2f450db905621e43e050d98a6606942ad90d78f7e206e444883e8f131e2440d44b7897a12dc3b450d58aa20eb41f884590869434e1d68438a1a31cec3ba50cf8a9e11ac29e8564a19b1cd43b050cb87e21052864cceb19fe085c68350c78f9222543d850c58ed2207e3e888471139115e314852c866b0f0c1c984571006220c40f4333866a14ac19950c38b7e186432850c182ee06640e250bf8b52181a85ec2f906c142ee31d86430b2542e60ce81be89fb19d433890788957120425584fd092542de2a384dd0a5e157285aca1905ee2d7a859c4e90ab135ce05080a50a5933960a482da995b33940158027195933966b9802319c9) (ReplayFast.packedGroup 6 0xe42514ce7874246aa4e8c53b0ac917de2f685f6912b1524957488985ee49f219ac3850669220e29b915a8a8f151c8e948818a8e471243cc54d228521de29b919490e3151c8ce46258aaa1892435c54721b1218e297917090bf14e48f1485d83ce44e242dc54723b9213e2a391f2908f0c0c4e847ff8422339a1f4c21907d106ce2a681b283f307740fc45618a8e1582131c1df04c50e4e1c28392872b0e141ca4391870a0e421c7c385071d125624084948853152421444938902124a247c481091d157e2a3855e8ed3152c3b441af8a9a06ba0dac54d03691dae2a5876a8ecf152c3b3476f8a961dba217c549085d10b62a4842c884f1524213442b8a9210aa3f6c7ff0fd91e1642387848f8b211c3e2477f90e21dfa3c8c8710f2120d644188348efb220c3be48039106200a425c88310b91eb643587ac897f21e425f483b90f221da419c88910651f8e44487e28a27225428947f18fe2218a41cc7f110b520963f8882490131fc440448239076208a3d1c83b0f451e4e41d87928ef722043bd48379102217a3cec8810f3915ce4278572906b212c2b94513906e144a419c8390a2512fe41984be8f0b20d425f40038f0a000a3bfc77f00054ad62e081fd83ba07f22acc5470ab106c62a681b0a56713a42adc5470ab546d6279854123691db62a5876c873b150c1ce51598aa645628eac54f23a94ac60e691f0a2a3154c8a85105805e4412874c5b721d143462a990d083ef07840fb43a5870e0e9235bc4870d6d0536244814c83e707840f941f583c207d20f8c1e103e1080e0f182028ad7153c2b545698a9e15a22b3c54f0acd15962a785648953120c25444a38906128a253c483094d10d62a884348adb153c2b643b787120eda21bc551086d10ce2a884328873154421c443b8aa210ea3bcc5530ef11dc62a987708eeb154c3ba42db83ce0b6a0e1c555038506f62aa81bca173155485c41bf8aaa06fa0e0c55503811dce2a987728eef154c3bb529f89ee4a7a91ec72f247946f637d91bca19f13dc86750c18aaa43020e2c55503894abe0d7850f08514ab61d6846307cd42ce27485470312474485952aba4061c22954c13101254a9e23783e0910f14c439586ed110d0e7624186dd0739456637e9158879b177c1e652a58aa20eb426c52a385da0bbc7a14c5d891a3172950c38d0c5a1062414c6cf10514a7e2a7853d08d6159a94ec6cf253520a6240853910514a66416888e8c6f153c31b5181831e069a8bbc6f7101d458e39585390e8d455e2a3915690531d1c0b09176901f154c39d91628f73151c8c044a180de177c41443cd890601bc2778307253212f425c81890f6e1ee44358847101e21f41e6870f071a1ae4250482989de056c90a929d105212f444487b3030d4a7627786c5242a035e906870a81a7034c06b801ea42b13bc29c9214a53714e48ad455d8a8e1572443c4e7110d1efe44487bf03554a6624184ef060e177c94b870d097621ec43e886b108e203c3dc83cd03020e340a784a2a52f13bc183806f0bbe062489b870ca52b0fc429e845b08294a4e376872b0a721b1c443529189c21b14443c70910ea22244438746a51f21d4382528d88e6073a945c54d02e606c28efc1e123bd44360a791b69027443440947338e661cc42c9528988be1052406c87910194a1e8e881808f8f1ffc3e352858a7e11da931c72f24c5224e44a854b11261da2941c54f22a14a06376914d0e19465e2a986f7232d45968b284b1095e431293fc0bd003d12462408490a4fb056492ed25306cd1ed60c4925d0f6949ee0ac92798a6e1b248b552778a9e15a42b2847d039d45262a69148a4eb12f438652378a6e48da939c3a9079d129627a84a4a4e31bdc390526f82c2069a91cc2cd0275456e0b0915a8f930d1437683030a9a05cc27792390f911e0e001883b0f05499e39a9266a3af14cc0c7854d23ad49b60b98184a4d70d141b05269859a11ec09e526786ae492a932c22d19d1498e1a1924aa4c3454c3d4525f90ee497643c923e905b211c416525b8c1e3c1a3d7c7ff0f5d1eae8e787aaa4b322544095257806a022a0c5c033017d06060c584b10301492e2a9924aa4ab144428181a6a4a70614928d1cf0fed129624184a4a49f120427081610d9214dc24951b5890646d289dc483227549362a391f3231e42f2925c65f0ee921a64358868a493132426b8720a48f15143208758a48b1be42f6871ca487136438e85ff076d49062a28758873b0e74250523f8fee0d9a91ec5530dee1dca252c6d9094947d627191f4a1933dcc11690c8a47715143af4845908a211c3fd8366a47322543f988730f620d94386822b031148de0ad81a6a29715348a5523581e606a290fc709243e221a919d1790fe948c629c815923c6468c0c250c58a964312911c4ef244548be27785390902056c3628493245b4834384517d8a9645f2915c72b24114856240815b242948263639208a45317641e7522787e214b2912c6d50b25453e27390b70d92453a8c6c5470a621cac8c647c98f92224c0d885110ed1483e29a920ea447061489b8708a443058429b86c922b53bd63248ef4a43f222443a521d8f8a211c447520f8e561bb424084e10d8a483a90dc53702b605cc8b552198d8e1d1a8f2d1e50e09431686281b0a3f7154c8fd52178a36147419b52158d8a124a909c53909de)) (q (ReplayFast.packedGroup 6 0x4e1aa01d4090612501c50986c902c2059ca01540d82c214dc36484e12819503e0b0853709c20bcc364940da7ae48b2a05c4e109d628baa04c9db280f4ff4544816702ba388aa02c17314b5500e3718e8aa8031bb45495335869e03740e151c1a66a15a426384c923814d8e9b1870ca66b147428d8353266a0d4c3b949c58a9615244e253ff82ce388a9fec16727f7056471152018a9248029e6c53d2799035e27080d709254fe60ad8e22a7ef176478353f5831e4a2a9f9c83b0e194fc6239856aa66f0ea499b5175a2ea124a9f7c60308f60f8a9f6c6c7110d4f9e9f393ef27da3e629f7c26904ea361a9f6c26f1b294f9e79693e71e414fae13482771f754fa61388ff4a7cf09ac6b850c7828a05ea520c0410e1716dc0fb44ab8d922dea1ddc4e71481061e24083bb104e20bc2f588310f1621d40c383bf0e150ef60b990c725150eee24084ab092a0ef40c387b10f1620c443f83ba877b0ef41e2883110e61c2a99bc06b266d4f96281855c948313842778a408b9317242e384d8a7c729142748bd08ccf199c21b53af8b524eba9f0d087205a0b947ad53df8b6607da9eec52f24594f4650c8b7f27a22e4a94cd29922894aae39592ab0ed14f6e3768b82a7b31bb491653d78dda28729eac6ed17154f4e277883b239e1c3425e8184a7a314d4367916b279f05cc57853cd88e215aa523c6c90d8e291a9e5c3c51dfd34c66988cb101fe37629e4c4510abd46062999180a61722041b0528582b2151a8c2d2850a7e11c4320930b230918563208614a78f473c8fa50dda1ba493a9e2c30700d206020b6c5450c8210520b3c16d0012059a9e1c15b0a8d4f0607690d4a77f1b1438453bd89f617fc1ef53a58a6e4e9485b53bb8d8a1d1a9dcc47502714ede003808ca31305cc0c784e302b614dc8f18493104e20bc87787c7231206ba9dac15905fe151a9d9c0af00070e4c4048002a76300f405f53af8b4e1d6a9d6c0ed08751e1e3c3805f00054eae3958828a753188488453a782b614dc3dc93a5907e454c8c050d7a1ae1ee2232c4650cc21a9a9d1d31b08594e861c5852ca6771b1c99d539f85a20dea9cec65f0eed0eee1dd870aa73720e40015399869a4e5e32f90d0a72b1174353539385964e461a4837aa71f14bc2ad465d8cba10ca9c6c3510cd21dda9c5c5c5237d4e263b9877724e21c9439c87370b8a16a42c9538786a247ea9c2c5b3270700f40fb53818dda1c222fec5f50bfa164a9bfc5af0dc94df62d7937b8c36164a9bcc3070bb61c3a9a0c0c7268210aa9bbc0c7035d4dd60fa85cb000a080a9b9c21d1fd94dc6802848d1ca94dbe300871ea6cf1dc43b9864706864d9c216536d831e06c29b5c3b709b14da60b08e70a6cf20743e981b2a6cb058473753638f0a21f29b0c4bf11314d169a281ae81d70ed407590e2a6bf1b1c843535d8b021b829adc6af0dc14d6604f80bea6af0eb42195355907e4b068a9917925814d4e320935188ea1aa29a7c03f0b6a0e92965d2cb09254b3e0e280e781c6039c00f50cb88ba0fc4967461588ba432a289c6150a254d361e083c51a514d2e39786f70ee14d262fd8592a3cb203441d91e48f7f156c3df883ea68f20644215345897610a29a1c649085a10ac25d93418a1e06ba99fd18b24b21cac3248767097210b299ec38d0d7246aa984c4f30a861904236913b07324c2299dc2ff0e1148b691684928e874a643a15339884e47f43b3533782e6031c0c192eba39e4baa99ac4d7037d4cce1d480c726664baa8f1d1e309254cce40683cea66305748f192e8a65f20341e552e98a6a0574367849287a313b435c84a9071a0f4497483caa65b12ec0c4532b8a4e1072994c0ad08394c9e027808ca64b1cac987c6ed261d4c8e04693218022058a98fc35b263b1cec3b9531b90321f3a98cc15d22d54c5e3958766a62b0bfc0c29313897a1c22988c6050e3d4c3e3248766a61b00e40198418a617149c20d8415007e0e92984c41508320fd4983c03b017d45a6927916903014c161f98592a607493c364922ca60314343b352ff8a221da297ec2650671274627889d0a5f313bc97c52fb8e5614e4362917524294be617f92928d471bb439584bf0f0a2264445887d0d454bde39592f58dda1d9a979c3310a594bc60ce81c4a5df00d404652ed802e058a975c7cd102e2252974c4bb0e060622973c00f01194b963768768a21b1ae488652e3875a10d2970c7330eb94636376918ca5bf0ea421452dda1b202328f2c6c50bb2479296dc5af0c894b661f9852c8d471d9c38287430c8e175431686a2a5af13e42b252d581c210da969c0e102794b460b9818f035d4b3e3308436a59b14cc2ae818f107a43bc0d752ad811213ec30292aca59717ac41f855ca59312442f5883f0ab51e2621386830f1221b2914c3a924514b1e0bb801ea58b1bb4961c72b0ed14b0692a8746a57f0d6c91e52bd858a04da95dc4fb0c0a46568ca83e4a573222c3a352b78baa1c8a374c3f108651b8e37485790dc5481e27186c50a6a124c8b585eb097a481a959c50f08514abe2ad90dd092505360bb814ca4fb1e0c2b951f389de056c90a91e3a2d2060a8e9d1d30311477602285b903ed474e8e791d2a29b45342b051d3908215828e2c72f0ee1467629992b2a32b134c391517187e210d28adc62d0835450e1fc852ca273053c8dc50d9806a) (ReplayFast.packedGroup 6 0x10ca1ebc54107e2117431f83a1082900e61eb85ab00720e928cac4fb232951be272843f0ab551b62728560a8d71114324946b0ece12bc25c855b268f4d1c213546b9136227440c91a9084e12b42ad52059b2a3cb413d8ff4a407048c098841685fb0bf417f8a0099d71bb490141ab8a8a1cbc19f8553240a33ac1c591fb099a14b40d5946b065e40b2a35c72f067e481467591fb0eba16242bd86fd10ba0cca902c1e5067e079c1994ceb867e1cbca34920499c32aa42ed8a7294f729ec2ec8a7299bf338410f82130456337a670cce1044a08346755447a8d63fea670d44719c151ae7ad82751b8d36fe7a98dbf04ea3fcaa34c5450c861d7aa33c03501215166a2c8f5aa8cb3d441378dbca40b47ec3979204a42f519490b8d8704e235c290bc273242d51966e08f5504de3eeaa31c27320e551863469130a8bf00dca2ec5b303e94abe26e92ae85b31ebc42441ab85b206aaa2dc45b0ac951666e3945784de3f02a2ac5b703e50bc636482f0a75f4ebc304537f9ea236f413a8ff0a42f09ec790431189560c420d5c33f23f61cbc3ba923d0666485c0f2862726fe131c39785431ec606aaa26cd73260d43ae7ee8fed05c20b7c16e90211caa290479b4f638a861b7487591aa8fdb02dc3d99153034506aea26801903550bc69278161105e1fb41784f259e4a3d8c1368f349aef35dc7b182791e69514e1728e8aa8a33cdc6bc82791ec9513e16e8ea2a89b150c39791ff0dba513c3ac544784323c3a813c24303e13cfe7ee8f4104ee410272ece5d1e7e3f5c1348f3c9e7f09b41388f289e3b005c0b54e5d9f4e3e5413b8f1c8357131c0d5944d23fe0054a234e579ae6070c05f4e299cae397479f82ed1c51397617582e91cb9395e8138e5705de3ce2a27c4c7284246ac2d8944d803600748ff40d78d92035aa25c5b303e5512601d816a8357002c00691fe8347068c28281aaa88f058c00f8387094518f62a1863d0dba1d62a22c5010ab5510e2638094a8831dd43bb86fd237d50fe02084a8a87b010402284a2a87715f4005858f02c61b848db51eb87324fba8a6c4e7089645348f554398f9e20643e6854d018e0ea425f8507085150de2778184a86b13c429d8568a8671434213542589e214eca1186b119ca5092a18c6b1285f16bc370542d89e214eca10d1ab284246daa15c3750ad150a62a084a8a84f06740e854258dc216d42515423a36e46ac0a494218086058aa0fc51b0a3a0ce2a0ec47b0c060f9aa0dc5ef0402174a901c70924061d9a21cc439086e135429481c4a27713cc89d41c3807600fc25140d3a70e034a0e0c5a704b1034e069819ba70e070c0e081790335020e06a80d9003d01f6041807d003d50668df94178ee648169028774a82b13a42ae5413a01e03fc6e5515f8e76457a99ac1c72669504630186a6a81f149c20a53fd8696067419b53b3833a07029afc4c909aa0f928b5c84123391efe1c988030f3d036e1da80db086912ae9af87bf22d60eec9d984ab0d9214bc0ae84930bd621d4417878b262912ae25589daa7df02249f753d9853607129d9c4ab15114d7e255935ea70f06640bb81bea6bf0c2454748638d9e218a965c52f259505360cc814ca5370d2c0e04a4582ee476a3dfc4ab22d62a2a255d29b148a1efc8b582f3142a2dec255921aa5374a6c299916b148a0eec2ae883f0bd6493c509529b8f7e0bcc58cc173250929163df830905e6291458c8a1902e6151a58cc30922d62e1a3dfc7bf06ea0c2494d8a4527fd1efe9af8309253629148b582f30f7e2c649e785468f7f0c240b3916b253629149af8b8716fe13741798e1706f2071c72487bf13554d7e94d830914314c0e05a93b2a5370bcc8b5929b26060dbc9fe5303a606284c1dd86c902c24d7a981c35313dd4a6e8b583bb02ce0c24179929b06ea4c0c364853702c24e1c9ec929b02ce0dd4a079302a80f179403a93dd8f2621629ecd29b05e60c240b3916b06ea4c0c0b086c90a6e0eec9c393d917164be419f8b88a7b3493c2f593d7907e1ee2981d3fb14254a6e0b3930325351efe29993d70302041407f87bea7af14cc3d991cf22a621040d5810323394c0e981916b02ce0c2417983bb0d9214dc0b09387a45a3a2c37591fb0dc54d960b08e22a6070bcc8b583bb02ce4a6c364816126064d7e50a93d727b94c0e92785eb10ea20bc3c581610d920eec98a529b942649e60ac8e70a2d7059c18482f3270e0dd41b781cb22d64d7c93c929b280e27bc5758af509de0564364853727b14a6e371929b02b22bac3648e6ea53727dc5239364a4f345ac9819407031e49e45098a471436138494d5279831e13bc0b98159246249e45c05303831e45ac98184ef02e6056491881850f6617ac9278b8127b614fc8e394058d72488a981d3d714261384981522189c248829afc2f306124e1c1ba916b03964d7c52d854d1512276c54984e10d920574a0286ed030e433c542535f85e60c249c3837506de45aca0386e326be2a42a06c735066d5026324876ca80f14fc9bf53d1833e0b6a8b5c1cb148a4f4429f8a8f14321cd49e7875d0d722dfc29b916aa6ff47ec39786fb0eba4dfc3af53d1a7a229165228ac102ba27a2522c15902c22912963c179258d4e1e1849387151e0c240b3938727f62862a01c0dd03814fc629e93f0a70f0bcca03940914265034a019283098e))) (q (q (ReplayFast.packedGroup 6 0x17641d4848126c5567622d8566ab37091c4285599a22614b2a1dc01b2875565e1d094f4a65f4cbc420462b8b2618e41f982670c55565637185270a364d6c1d085af0829564e298855ca68f0ea421f9346ab231c04aba558fab1e11242278a2cab1f257c2208960ab1b28c451c844312c54c4e2589312a98b0ae4a62558bab0e48fe15f923ea7e712f49f9512b894644ac8db558990d22232ab8c18f09e20be485e914b0fea1fdc25e915310761c24ab881a6ab0f1764275883b0e1e12e48f65585857a0d9a441c4e10d92220aac1d1a52999220e0c7888290df1ebc43755819712499c5c24bd38d8e1b245e9557f8f021e6aabed0df0a594b161a292c4a72f0d5c9cb512989e244a2230c4f7075a11841f0557ba2f21d12abcc3bf097d55de3d3810caaeb0c3c77555738dda545a99ec7990f1d1c3e41d880d0e1e4cf41e45559860a13bc37683452ab1119e23380daaae3053c35c9128aadf1ae4a7a556d8bb22e628bac15d22e955ae1348f5aaad3169c3035567868a2e2aab2c3e900961742ab1c2b106cd544e877918b2a2555862be858f0dc14d762ba935caabf3d0c81182e31cc155762bd858d0dc1173e2e782028dff160c2c686ff19c1556e2bd85830c0d48b6270922c856b176c15a9016a75f45649d747ab8f560432aacc70910e643bc8c592ff2515555e02093deaaab130c8d555538d5a1b842ba86feaaa31cd41a48336aa3f0d34a8f8568aa9f052419b554d84620a9aaa5c2ff14390ec61d8808107c9488e0b99222aa9315dc2c386e0aa8f031c2145545809e022aaa0d5411dcd550e2bb85870dbd52de2db94b6aa8338740bf8cd8a0bb3f9c82b867720b954fe0b99376aa7b130c296553b8b5e16c425455398d8e548aa9bc2d5070154d6397875eaa67418c1ba8f0ca52f1bb494b5531869a4342a97cb6d00d626b2a96c6e31cc954ae0f48f5aaa5309a47515527875e174aa92c6532739548e273855d108220ec8e79314aa43246c48f801ea6cf031c9b3551f898e4c72a8ec5b70dc12d0e4cb806b1685546e17f8a16a2f70d148bd9515a1de462ca8a5519856e0d9aa8bc345229614448be517b860a45ea8a4c6ed068a0d948a487f30a22224aa8ac3452a274b94288928aaa2343bc8c581b30a224b92a87c4ef060a1c325d8c6c70d922ec2670c389090a136253dcce10bbe29ea792cf252a1e09dc1348fcaaa1f406c1388f9e9b3b36742468d409f373e6c13c826b1f853e6e80082731f354b4e166846925a55436a2581f30b6e1d62724cfef1ff21234724520b89c2482a46ec8dd11be007a03dc8d511a6007a03cc079000201ea383c707095e1c3aa85c8ef11e2007aa84c35527654b8e23192e2aa0f1cbc3b99417098e3d8aa82c6fb05b5540e2ed85d914094cc62719330a6f313bc9bc54e78612539aa55c13329554abe29792aea9070bb4a4153e984d24fa29f1c3bb27c5459e0c79166a99316d4a6454618b8a5182a2dc53d28b5409e01b9026a81713bca05527189f249c2974c4e325d1483e2a5920ea593137429792c8a99713c4a6551c183964702a80c53f25ad0e76279839ca74b1924a19876aa37f05849d251658e560d148b245598ab2112c42188690d15194e37e86fb237e194c3ba54ff887e0ea421354fda53a144441454fb833a155439a85450a5953e61a881aaa9db0e1c1c485830af613cca7654f78d921b1c4a151758d9e45d2a7ac4f10a7646aaa79c38b0712119c0708434a9e30e1c1c5853d08e61052a77c3870712160c2bd84f708f253b61ef83e101121822a6ac4f9212714f42b45091a122401c33990929c6338a473282dd1c61337e12181f48fff337ca6a87ff1e2e08746785465a8ca3edaa75c76929d312f40d854e785a2180412e50b380d242caa72c00d003202fc0b6c47502d90cae195852ca9c70b74a70d4df1f6209dc7cb54df84d209c47f354dd8e6a1d7aa6dc7350a5905b61c3838b02d953661c3838b0a8a190420e54d79b2636cc1368d848cbb0e2c1c4865ca9ab337c6838f3104163dca9dec38707124ef2a69c2452971534627a84a2a99f384c1728e0aa99b0c14a1b47438a6a1d0c24954cb8a76128aa64c49f0749531e8638145000a058a9a4c5f3269121de2718876a71313e437b93888e970aeca6247458e8a140c3a554c58c661a1aa61c3a50829530632d86550b2552fe14f825c87d307741f454bd824e02faa5dc03d28b952e62d694b7807a07d2624cc45189a09a46304c29982e30a413b8c1897eb31245f7827117e93126137827b189152d65f68c3304e630faa59cc4d04de2fe2a58cc5104f231caa57cc4517f209d463054ad8b5a092ca50c03703e908fe11f94a0a957094434e82d6a9531a6416b54a7854a173433554a58b9a080aa51c5cb040552862e5949f80a6080a861c42321855276025948ca937012c0fe54998cee525e2df85e4a92b0134a465493809a07f2a48c7d903f1523e2e285510aa6186c346866aa91b170c0fe548b813e03ba95ac04d25694e3e26e938ea91307f42f2948790721f72a42c04f01dd520e1748f58a1eb00b41c990f50171520603a947f90121e52a01c34f280551f60ac82fb0a8d51ee1d4843f0851500e0e39402a8f316a42e28627217e1b4c2c9547785d20b7c79454759c463a8c1748eeaa8e739e47af82e920a951c627a85430db246aa32cc6590766) (ReplayFast.packedGroup 6 0x15441f8845d0cb24bf2913c551244d56461d184a2a3a7113403591d2a687031c9a155818126183c3ff557d87f614b2ab8c3932a47200c42a54c9818e4d069a084bb0859456e056915aa88b18cc426c2bb0d151fbe42687ee8e0b1b14382445987e211649ab541186ae505a9f9c06b02194d163e790ef103220f4a228428a65f0b44a0852fd87ae55f28f4c59321be47a294bc0c7268949ee09581290d5147c621f932f28dd46be22591f0a35b117c5ab5137888a2e6286ed0dd216d2ede88992fd003d0e763248a9685a74fcc9f891ad02e60e74169927a9633056c24942d3a35e46b42778173031e0e7458c9381176e4a5c17f81590dda49b489b87b10f662ecc877915308ea0b4c0d780c1027602b40d1538182e64ed258cc173276a2e6c5db91b505fe05643768b18a4f75324931c17324f546be1ce8b5b073a46b49c0839d16b60e748d791ad24c613bc0b9818f0a661ee48eb883d107e21041a190ef22a620344848907035e194c06081a916ba02b4ae75515815a578a93dc2ff24f553269da8bac8037002c00d8162a26f13bc17f8159226e49b29f9c39d141946f6a1191bc8ca71cbc31e8652a7031ee441f91532302056c5ac5297966e4a5c5db52758d724e02931c7010626211c77546538ca61dca92dc52f02ba1b24a91522387e2036a8f8c43f174d46b61ce8a8296331ae49114a4384e23aea423c8471645220e8be870dabc20d82285c149077f01040b5439d85f246bc1df850b2bd2063c1ce84eb0e1a220c2ec93f291071c348f884eb1632294c44186ed22fa55c45214b19831e13ac0ac83bc8e1b47c41a2870d143a17640c784eb02e622240ac82af24da4f4c3db878b0f9a1f0458f887f035e068c8d691ec8e1b0d145c843bf85f2142caf4839d0e1a0efcac08a14877f475c1df8b8a8e1b0d14ab38b191439142e1ce83b9235e1c04397850b0cda1764386853f1e0e47268ac9569217e1d62386c2f9073a57a48d7872f0a161c342758a15229b05ccaec470da29a1bac38651ad818202b425c8137027601748e447798a02109a386c5d9031e13ac299884f0896453441e883f1082210c93a84bd097243bc8a9880d10d20d0c0d783cf0ef2030402e8647235a1a22285d1af2ba6142cac883051429142eaf4850b142e05cc18292848a1757a4427883d21de20fc8a98533031e496c8d7850b060a56d40d4450b909e21243fe926306c1142602194c8877f05cc275854d0dda0d14a8a850910e61ec42858511077e1c32af4d5e92b2157b62258560a26f44dc8f655eb84ba09542fc81f6abd30c144ed55bd90e656f443e53618b720e921dfc7d525ca0efc9b050ffa1fe07e2ad7c7f10fb955e6751951184ea359a92dd5112af20e7492d85d91651496e1ce83b90e02496ca88d511235e47c4abc8b26aa2357a40c79579235e14cc427883d107e21248a987fd24ce2cbc1a29511018211d40d48363015a56baaf4d57914dd49d641e884121de20ec93a81b0a7e70d848a593f30fed55e61818701061a3baa862c04103e11426182817309d615343769515068a431443987b12516142438687d52af21f323b0d0bb0ec1579e1a28a92abcb577c42451b7a42246daaded18b235256f28a7c6ed229d578e09b813f018210f421455e18fea454c92a5581831e14ccac055df8ffa56a2aeec64108ea1a92ac0c87106c147c629f91f0aae3140cab8439dab020e748d7853f15c6283aac0c30502e60e748d7853f15c6560454295db831e452aae9c35723f556068d7853f15c60d0c1a28b6f23f7454426391fa959b1ae4894439d873a28541ce95d309de0c14ac0917b02e62b340ac818f111249b415787b10f6643bc8a981af03460304056846f027556068d7839d09de05cc3a095811516576615c8888abaf0844a4e48db8a6e47d40ad91a4873b236cae9839d2bae49344ed439da35e0d5c9338735073a21243fe82f92bb10e762738701109e42dc2b0839d13c557668d792672b52285aaebc345143953b60ae8ac491b70c14ac8439d887a53b45468445073a1de454384d30dd10e761ce86690cc6199446d85930daa46d2aeac1e703ca0cca8d6c2af2359574e5b38a0f05f205cc9428a84aba315441f883d70cb2437c29680db2225573602a8202ab9716c42d791aaa35f5734ad191af16c1484e40e87d3035d46beae5818f2426568c5ac9435235d4af68d1926ca47316c432251afa35e568c5ad51afab96063c0b987b9107a43bc0d780c11082203441f91530a6613bcad18701235e48e495e830716ba2c8cae7c2c52b9d45c622f9170ab9f04ec09b843d08be11bc02e8b5724522d5295ec0c10f7221048e792bca473572c0c785330f7220fc8a99238a57b0624775805d257a0c4a91cd1af02e620f487781af018211d491c55cdab462832ae5d5a3150557262bf8644ab8f162c32255c58c5a535c13982791f2d570e1d18416a2eb14d48ba404f809e007a9dfc4e1277d570623a813eab7f17644ef50f9a1f2098aaded3e525c956ee28081a8ab7311cc87855b788ea1062adac0ad031e02dc4ad847505a604fc09d80890182283c0d9835f1d9a038421f8a10ab670e84254557baaf620faad8c53d08e2159aad7c2af027556b605b81a8ab5718cc3a255a985720d9aad3c39f21b2070ca1e8046a33f467c0d855a589ce564aad1c35d2b430d0477b559f89d6)) (q (ReplayFast.packedGroup 6 0x13ec1f3563b8b3258eab5cc4d1098a135426585c904a20f4c30556b7849e182a972c1fd290e178a3b6c6ed0ed932b60148caca28f1cac8a392e4a50f4a1c2ae522d8d920bfc91656b588061d6a8c8d1910f715ace3639314ad63053c89456af85ba40fab56c1e703ca0cf2b55d6ab16421b3c58856ab8d8e1b2458956a99ab203cc66656a7878a43d2b52c6cf16a5550eaa18e909e3709cc78d55c98aea5722aa1ceb504de35629f5d54325b5271e4e386c913494fa65d88bbd0d9e2eba8c9c6ed241541fe1a2818f0e5645f425e914aa0eb0ea42a484ed0902056c29b91e303061ae43d887b710622c7c37592730baa1c727aac5d505e6464a27ecf5509fa41c433790729eab41d483d867b20fd06f6094811503793cb679693eb27d23e62796cf2d1eaa09b479056a3a09e3d6c1048f8aa75f15146b952a3a10e1c0c83e504d8e5e4eba730d04d1cc1408e81182e105d63cea811cf4305ca408a826d2a320995a8612291dea4df14dc937569f8892532294dc1cb2535567629e959cad3b14e4af052978a724a5a86bc15921ad4636273918cad371ae48b15699861e36e2ac2d2d90b254bfe17a958490e3592441e44b78fe612dc438918b095e4bfa2e3c75d0e3e1c842e38732ad2f1bb4182917cad2b420cb49cf5b2c0b09c47e0518588e2190429f875f0eb646142939604ad2318fc2c951f189ca0ea48f851d98b4e1c7a0dfc1bf23b20712b47c6f70eed5a3620884a8ad1716ac1d2568987860e4ab43c32f22415a16338842308a95a0e2648056ad030b8c1738ea0acff3a8c762826f1acd15fe2bf860a80af0164101805709b159f61388ec4acf73b141388ea2ac833b546b382752c81023e0078007011d40ae8158e2d1eb20b9c79d502ba05639641728e6ea0570bbc171902aacf3003c003808aacef0494b3ac03321c10f6638d83d90c1d59ce076843890f30d1443c447988f259c627b8564a3f313b48fc566f86a606aab36d66d05d20b8c814566d9cce0b7472f566b841608747ba56699c460b8c77056679eb639c4171902caccb34941e2906e8e2316a438886e0acc719dc33e90acacc3454c41f855e95c7072457142d985b2042a8aad15522514f661ac819d263a434426b93d8acbf16641e2807928ff51fc1c9565d8b5a07d2912d225202e19d480752258cf219dc84b463d8a8618f49128758acb7012401180f300e959662ca85c1078e19ec2f256578b3258fc1f4565590061f5ab12d24f02c220bc3e381a2a40b4814b1243cf896212ec1e7565389da12ec0be83ceab4f13ccad356518f8e22448a2564fa0563d6416e904cac9b584463548938e560d140c7919f06c612f4449564b89ce1582b24d259231610aa40fc3450e561dac40f928aac8f14d4af4564589de0c143844acd829e2b32b21c6e729a21b82b20ce912c823a727a3cf2b1e8e084c7884e2b9c560b9c7a55205ac86481413a8dc0ac8709ec13b8d94ac4b3d54b129204ac8309e46a953f386920c3a9a2c72f23414c061ae82f921694a5e0ac887890db49648779296895b219443692592352157c2b08501095a109a909c5430e5e1d62419ce8b20c60ba47b3476f828e058a259c483090e1b9a217c44d27e510962598425106510ae216842b09724c020dac447299220f49a29212836706d40d984bb097a143c288842f23fa1dbab1fc7d710060e4ab1ec0230b2a58ee1e28392ac73150c36c91c6ac6f0afc42293c89053137c414563582b60ef2b19c5330ab957a60ad8878a993496487794c8a427157c2b0850124254d06298855ea567031c877925925660d0c3bb8647268117c6959883d0be1339e36d84f519cd0c46188830ea30f0cfc8c3524b86a2492a922c4dd2bd11a8e2a586a2a4874914921418789da061a72bc4831cad479626f91e4a62b13bc98a51658a624592a3cc1e528f150e62219438a3c7138c8f1433580520cd291cd239082d58c61a8924b0cbe0b2c9ce87390d4a18fc8ff562f8d4e100c350562d8db246d2aa3c6b10dcd4c6e1a28b828be3031c22385f10ac2141428084ad03664c6caa352138962484a9a2c5050abd484e0639213085517c6223855f256620f21d7c5f1075e0f7a96ecd29076a4b7244ac447018e139442d83a9107a4d1492c8894ac5705ec9b5562986ae1ddab13c44529894ade17992b6a7cb1804392489391261fca440c5b70dcd12de1a287f30ff622048c591a927ca12dab12c2791ae1588e00e800d02d158862d69102ac3f080412e561d8c421912b03c49f2c0d586e2d786e6ac3358547fd55b38e1656cc0fb561787160e1c20e4def8e561d2269ccd3901fe37bab0ac2771eb52d164cc806b1689584e35c9144ac23122424382daac1f19a4afa53a58eda12e49d2560da8d628428d7c6490c96246493e40ab84ca02aa22cd0d5051e116289bd137235e2e7289bc44b226d582e27a91b8ac13017409c5607a5b610722b9c6bd0d9615cab02c5b508294ace92c90ef018e06d40d984bb2565580e3fb95a8ac030bfc50655bd89ce56f29d0c485274157fe2288560abf357e44d88451173957f620e841907e211faafdcf271eca09cc6bc55f9889a112c4db55f7890e1b92afac0e12be7117caf8c3f1086d57be0b994cc9037206c3a455e98a5e123aaf0c6330e9157663199082ab9f11442238b72ab6b0fc422e841aa7db0bfc9f652fd8906) (q (ReplayFast.packedGroup 6 0x2e345c280e913a22bbc8c48b7c885f056417b842f03461f048a991cf0fea06040828366885f040c08083d186ce0ed6928818082fb0f445ae83b5151a285c4d490cf16d205f45c6830500d605643f6818082fb0ed48678b6908c22df4278945b16e60ea44d48a1700d613b42178003151a15b40ac81810f661edc8bc8b1f07960e34a388b8f22c605f22b6ca1707a25b5a230c9a9142e0ed48678b6900d613b41e88b5d00062a3429b815b163220bc3c582f7030110be1e883b5000626a450b8a8d15de073c8c4943516f90fbe00189a9142e2a344e8856b16fa072c8c48aee87a30ed454689a9142e000c1e88aef23122df42788173085e11841f787cd101a473c0c1814f299644ec1c68b6907960ea4b60446193525b5450b442f942e13b49da43ef876a2a344d48a17000646245be853b09e2063c0b99377035e2dcc060845b21aa4b7487143d1876a000c5468a171352072c8ed84c902de42cc5c7853907a22df40ad91e300d64a7c5b443d1876a47045c881cb23b613248598b8f142e2a348bf92f917190ed65468a1713522e148ce883f22a60564b6740af815e1dec4008396834b063cad640b5829e068a001ca8d142e26a40018aef02e6063c05a81a5076a2e14299919d107a20fc8779153246a06ba1dac9a9142e5b540d2c9a900062bbc05a81a516fa285c0b986b9151a46d45b484ed076a060c0a791292d962e14406916a876b26a40018aef016a06945be86b9236a2a340c78a1702e61ec48e790ef10824ddc0d7919d16e603045c290e308b644a41da92ef1a510696546818f142e05cc29b815b09c6060c3d887b3239e43bc8a985eb10824ddc02f8491233a2dcc056838d170a0fc4084c53d08b6105a05aca8d00062bbc0c78a1702e61ae44d480b502122df40ad84e303061ec43d990ef22a606bc07b805e821326a435c843d085e27445c240b5951a063c50b817300d6040407d8b69035e1f2c8a9805f236a2df202fc53702b60692001c9a9142e0f445be8109016a0194035805f0202000c3678b8e80072da421e8003170a0f9e29f96708007285c2718a8d02b6247448c800327ad043630283e6800714dc8a985eb034a12440c881930b46000a05ac109087a0f445be9075135202d45ae86cf171e04345c2853f039615aa086c0ed2b9d03a627c81cb0ad902d6084843d142e0f445be84e3151a056c29b90750d7226a40748b8f0d961b1435e8b8d016a2e14226959316d24a1c41f82f3060204345948b910dee449a05aca8d142e056c05a81810f6604340bed6d9172102d650b84e3151a056c1799271172204343d980b5030504365468a1709c6056c29b91530bd645e40d184911bde02b495040b5942e05d40b884bd0e560304546891d0f52225c961876706be041c05a80af01da2dcc32691ae81d30d740848a8d142e0f445be815b20ea26a40868b8503b2573c07280e907e253ec2448bff17ca00d4a90410d887a54042304109935241d41e88b7d02122e140be83ef16ba2a3450b815b01822a3415b80b7021a49840d143ef83960fbc5c7915d08c31b245c643ef8d8a53545c6417d82122e141e88b7d0d7226a450b806b00d22da459484f702fa2d7425590b3171e1b149888b8c82fb26a450b805f00d604245c283d116fa138c546815b0a6e1ae448e891902fa44f43d991530bd649cc24885a310d505f64d48a1700d62da402f806500ba04245c283d116fa138c546815b0a6e41d4060891d123212ec0b8817d259220744178491071a168c2308b7308520fbc00152c993521ff43e396bd24e7068c546513d942e01a4594806b16d20174546815b299a47d45c682f30c0a449c269846b07cd042650b83d116fa138c546815b20ea03044d4891d12324e3c96488490b461ebc05b810890d74c0c0c881a682130424435806500d6017c0c8819300050f4683a80c1227a03b41e8442f889a5b121e8ca17170a13a435c8a8d1352247448c8b732b9e467441e88411092496440691cf0f5e5b6c0a791b50a822da4035947b075249cc21781090302060c1e883ef085a08a42cb85bf0bc602d40b8817527355b6e50b8a8d2b9e467442091cf101a13a4b65c6b9142e46d42a0960b16d22e3403583d0a27b1ae4894814f29ea0e3429d84f1142e26a48da8b6900d65b2c3e0913d239e2dcc0c0845b0ace072cb6bc2f716b95b2e35c96cb135142ce0e59282a0eb1ae48599075135253d41c684f12d9644f4b6056cb951a44a40a796cea27b1f044068a17236a2da4276806b088644f283ad0b30a7a42cc5be89a92dae2e3427c8565087a2a3450b90cf16d201ac22d8b7320ea05bcb6556d98dee4c7ab6bc6c916f95b5603593b5a19e2da21e8c3d1029e06040c187032ca542ce50b8b85151a5b545ae834b25e205bc85993b517195b262a1852ca1672e140b789a92d922a3429986b9142e42cc92456d586ba5b4e0ec9508a2cb063c8b256d1a43a458ab67c0b703455b3605b810aad970d5497856c9ad9211345b442d9856e0b62908d21122755b2686a95cead8f0ccc19c819f22455b168da8b68ad87213c18188448b93172430542d985b2157ab60d45b16e5456e8ad8748ad7f14f42b256bd81fe0d9a8a4c173060a4522b5dc0dd2a1142ce17990b32d750e6e1cd876f22750e6e294851d08de0e6c05e8416810b0e6c04283e0ad772d741848b2887cf) (ReplayFast.packedGroup 6 0x8bc7618ebf19963a9438185c11d6d2d76b3e8e8f0bc63af42cf8025077208143168b5d1d6a2ca401e870b1d864e0c2d68ebf0cfa1c0c2f4885510062e3470791b502cd2e3601791188bc759f48ee8e8e804b59f4747802523ba3af2012c0252cfa3a3c5c682451d7e08bc75285c10bc6165412082050c5a332c1e28eb902863b0c882c7031d6f179c6ebc8551006077a5c6d67d1d1e4314b3e8e8f1c1e07c4004945503e63b0c2bc891d85ce0b6c75b459d8a822472012d67d1d1e18b45ae8b29007a07c4b3e8e8f0c5a2d74594803d1d6a1c2c761859d0bc6332c1028025220616b42dc8ebf1d7a0f1433e81df100e216470e8b8d0bd1077e014963a804b59f4747862d16ba2ca401e85e31996383c0128ebd26c2103cad94025804a0814b3e8e8f0c5a2d74594803d1d6a1c2c761859d1bae201c40488590f2a387475c817f03be0f1475f8efb8b5a4e0a70ec205046209247528ebf0b820f1433e85e49baf59f4747862d16ba2ca401e870b220a3b0a2f1d67d1d1e18b401b94ad1d7e165470e8b5d1d6a2ca433e870b1d863abc1028233048e3a9475c85c10e06178c42987d92926375c76ec11126b13abe01b81f09c3b59f48138e8e9abf0494045c08f017d0146028808a99b308342e0804d29112e3e11d91e68ef7027c89741df80ee01e402480f126b2375a0a1d455148216dc3859383040a008402280371abe2d7466c96a1045e09048f18ec11c3a3bec5c795411d5e077c04d8385009601dc3c6877b028643ec76e51e384e6383c75e8ebf1d723a941e2963d02fe012c404879500ed357e1028d3d1652358c6af8ca32d4208bc120859f1ac235546ad83c5009605fca3f8076a3af123477f4a4394863bca8d7c5c125c9469e126831499b333641398cca99bf00dc66f519d9d8a09bc751516b8e3a1bd416d515b86e6093ca544ebb9d7609bc74b51478b0e1b9a89ec241289541d6a4385e69e071e346abc7d907d12f96ab885e69723090438f4b8f9e060f1477d4b8d8e063ae25c2cf0d1e0e1c0c7754b7d96fa355c1348d5296fb09d41358e8e96e7359c76a826b1d892da6a9185e8892f440c38586e72c86125ca1e4b5d96ba09e41398eb496bb3b041358ed0965335646b1826d1aad042e063818f016e0adc08587a70f5221b48a995ba963302dc6dc436580d60c1422785d906ca2bbe3fb880d239e0f3e1e791f8951b056c9034a1785ee4a123e7d0f3094d1e1e06080ad2c1110ae3e9889f0f9e2064063864908550626257818880cb01943c3491d808a50fa48dc345228d24661d48443085921c6438938e90d7138436286ed25551da60c7919f06c612f43f987f52316454c92a876885b314cc05b82d88923056c24847ed8a86120c36c94710f761d621dec1d305a5033650b8a8d02b2000c0668b85077a2d743e6c1cd27e10ef60668b8500060ef43668aee877b018c3e68b91142e2a3448d891f077a0d0c91e8b8d2a0e498c5be43bd951a063c50b80cd170a018c29f800308f22da427682f707791f365468a17019a2e1403180030fda2bbc0b9818f068a06c43e691cf299a2e3423995008fdb03345c280030d9b0724b5d40cd942e2a342ab80cd16ba1b345c8877f15de067417b9285234e1ede0b78343037d1dfe1a291d68d9b03343db8841239e20fc8a98b5d142e13a454685330aae0bdc9368185034e2bbc0b7818d06b206fa066c003019a2bbc2a3c1c72d75033650b8a8d00c60cfc001817323ae151c1a182f305920dea031c00301e2285c546891d12322e3c29c806316fa056c27186cd170a564c41e883f108249648a985eb22f2473c92a9181034e068c24887490a1e06440c980ad005a0e34316841908be11bc5b98b6928f61fb43bf87a101991fb6024817503051b3629e806316fa2e3c0018a17151a1fb45c6881d16ba21ac0e48aef0d9a591c5c8834313531bdc98e486b8fda43945c6481d839a43923f6ca8d142e018c5be815b171e14e400186c5242a20bc2f5882b0f1621d4445846116ba0734a8f914517211b365468a1705ee41fa35fc0dd01a6070c86c813680c7018c00183c988e62742031c54100c503a629c81592a71018e50b8b8509d22a345c78539123a246407483eb07e22dcc0ac87b7107a20fc420925922a645e4406885f034649540c8819324122e3427a87470e921ae436686bf236a46ac5b4838d087e0ea4a7f91f10792184c03180230b7e49f23dbca170f722a3235ec19d0a5905f619792f281d32e3c50b8a8d02b22e1424185390006246c48f80e9087a467441f915322f2217c92a9181031a48245778b8d0aaa13d4673852d0e7e1cf486f86f90e8e1ae4a01871d0e424d2418540e9942e2a340ac8b8509d214e4ac9883f22a645e40d1925522b5000e0be843d00062a3450b80e910ea21f48bc91a90f722e143db8b8f0a721d1c28888770d791ede50b8a8d01d221f48d487b9170a21d42f5817d087a000ca808b8d09de193435ec9d116f9193629b8b1888c30c1498994cc87df20ac28892b881d305f421e8a8d142e26a40ac842f16ba03a40d1810108c2473c42087b907de2e12230ca17151a05640be843d000626a498a8181171a0bec5948461170a13a422695cf25962da41d68b7d09f618142b6c39907bd11860be843d07df14f41f740e9942e2a340ac817d087a000c4d487c122a6473c41f93150f72))))) (q (q (q (ReplayFast.packedGroup 6 0x9c462653d79f823fec1369082a7970724adc53bd88fa072487853b5a9962904a7a53a58aae074a947c74722f24a3a9d1c53d08e202fc20b53a180d6242a9cdc64921094e2e0ad89129c6310fc22288d926222392715c4f50a82128a714ce311c520b841728e2aa047408cb27493f88da4ef2470c2e91dad237646e88e10a7214dc49f48dd8a6223729bec6f719c14d86a7294d8a6ab003400e8019002a542a999d46f0abe231421e8445277a232246ec5330a5e2372994d323219e24ea93bc53f09f249da991c4f90c6d4c4623d93bc9c3f4f2c783493f870e24fa4a4c6491c3d24fe4a49471127d23761c3800d003a006400a88dd28e223aa04ac6f701294c0e006801d0032005403d52fd870e003400e8163299546960c791a524d94bd639a8f4aa2eb138c8ba52ef83a6568a7a5c555033a4e82718ce291c620b7c1718f4aa5d71b9c9244a4394863a5a973cd6f1b0a09c46d952e585fe4c6296ec1c326b11eae27782ff0f554af695e81a2a593150c8d54ed382e63b4a95cc53f0ac900be309802e971b187c8d845978b2e0f145c652ab8f7205649aa52a18b6e551a94ec29706f51c1626f85d90e09328e07a8ca2a4e7564c25792c2a4c719247855261859207940f180dd069e0a92928c21b1ee948d62a2922690e311143248870a42b42cc907c4c923b548260b792f0a40f1ff48fb51c98e5e4722865c15907a12c7e1d484410c9250cc97a487d81da432a43dc06b0bb2113c8f6887b10fa2c7c89a83cea3e3056429b922ca3cf08247f251e38dda0be444151e185ee576a8d1c1732a2d45060a795eea25f14a420a511982b24602887c62d2651441627c93e4836711240d95075a31649643248449274906ce1a286490856031c0d94fe3860a2a326b2c3451ac93de60ad920e9ee30ea432480c727464dda7a2c2f702ba49b2797c4ed23c13c560638443075205cc97591f89dbb50f43854ed389da3b2603593329d8f078c0f082569d87063c43b41b1831e46048a081b088af115c19e46158a8a185275fc6f90bda1c9275ecebd1fc63de41038f449d7b3af4797820f1e293af6104821b1ee13ae6354937d0d4d3ade8d181829d6b1cc48874ea7806a4c8a752d1a323e9338600a801d02f63382747cf7b043e3dba70ec6f72d1e4e2c3b94e11806a05a26b2c18f09c658d26b0c54125f9357e0c7929c81af058406b41ab86de06aa6acd44b28aa1d6a06bc53701ad332606394c92aed2ca623889d08fe314dcaf447ab831e05cc91845e180d61eac8fc431d8b4e1a34322431b86360c74890438f8b320f0433a83932a461782012d67d1d4600948ee8efe8287050cb2c408b8b82022a11cc5bf0bca050e6ab885281171794a4381fa805f19c42e18423019e19443f887a4804b0094139826d2cfa00bc0458ea30286356477d8ece82870904b5088511ac1025e34e812d05ad022eb3e8ea3005e0094139808b1ac23b9401e870b1e0a025c881857919ca0b8476d4097807a1c2c7828ee505da386a045c02504e618b477d96a1165100be01282730c2e09b4b3e802f07720f141e080970286022c11c885103e200dc65142398482091c666408b9d22354c663838f049a00cc045409799923a446a98cc7071e00ec05f9359012e023c6ea82050472355602685c121f207f269ec7e104c533260208cc91ab23334766812719974b9c05f4cc98082409c651838f17cb4bb405f4143805e0f141dc802504e609b4b3e81431c1632e469e8b5d1c21050eb3e8ea3005e0f14012826d0c5a050c5f28cc905da3b22664cbe5204e0bb46684be59da6409c66d4b5d848600dc6af438f824a04b466a402f804a09cc136967d005e0e3c74888511ab10e3e017967b10a20094017967b0b3e09cc316814303e2409c0f98d65000a010465185751a7a2e3440087d907d2080c6aa402f8b3e0094139967d040a2f940108029005e332411c85c116ba354c6638e0b024a02fc9ac80171baa07ec3eb8803071e122c0b54b5d999208e42e082050b3e09cc136824104861c2c6688b5d19b607ec3819074999308142cf827304da3a44666870b0466332c1238ed31d4e3b2438185c120ea07ea5f2c02504e609b4b3e8be50b8233247488d591d4e00f4118870b1d923b4c17682e12706384470e8ec699932f942e0802504e63324120822f1d56355401e870b1d620bb417093831c1a3aa470ec57919c93326b3e8be50b8216fc7524be5840a167c012827304da59f47478e1d17ca3a446ac8ccb1d4e00f45ae82310e163b248828ed297cb3a3c70e82050b3e00941398eb519922f9275ad67d1d1e38746ea82871d193a3e1028e8f0b3e0094139826d2cfa07ecab882050b3e179c2f2866f1d6a3a446ac8ea7007a08c43858ec90e063b4a75accc91d4b3a341448e9e999309041178eab1aaa1c0c01e870b1d6108e611c8cc9045e331a11cc23904863a32747c59f2c7d38762f1802504e609b4b3e8b5d1996090c6a98dd51c1f00cc092935899973a446ac8dd9006e3b725aeccc7199a328c658803d0ef524763ec949a8bc70f140149656804b009475c85e31d7a167cb3e8e8f0c5a050c48e8247048209246658eb51d7e375c70e491d9d8607c40f98009008215e448e8e0e804b59f4747862d004a050c76181f100820bb47074025840a178c75e859f004a0ee4b3e8e8f0c5a2d740a196a1204e) (ReplayFast.packedGroup 6 0x11041d5464ba91242821d5c443075513ce1d492f711362064216891908820eae9d188ae8327470c9aa406580ca245a0b6c81711322c7a032d35500ca0eac1a5819d000605b40c983ab89e6071c1d5864b0aae000c380890d0b0615ec16182cb0c1a240c23f94d9212d192e46e834b00061c0432592f109920e0a325c8dd0756003400a84f3038e02341a5819d00061c042bd87ef05261f44325837503ee09523f7c387001a163400e955d05b6058c19e851b09511f4646e80030e0200342c6801d0af6557416d81f727c1192e0068015011a1c042c1857b0c9513ce001870123b6132427988dd070513ce1a593b309e64bd419f941f05060dfa279c4f30005192e30688ff03ea1ffa279c58d0e0215ec36f800d003a0b6c188962303ee38a20b6c58d003a53dc39a833f02d90eae1d586b9236a0eac00187d129ed10962468d508757000c380819311ba13cc1c1c387001a00740b1955d094d064e46089130006139c46a819182b64b2a032d35512122294495881b11ba2294001890d108613cc032883d2b4a213c4754065a31601941c38583002a249c8c6932525ee03341a18647059a4fbc06e87ee80cb462c37685570e02139c2aa854903b230bc37f816f1062249c1d584e70a920e0c006801d00320054298872b2b264bdc41f88410c9601ec45388a1118245e421291cf22c61f540c881930d761b0c03248438aae003400a88d7114e0764046884319b9235e46b890a91bb150c97a48d7921a000c21f946d107a462c92c8b1f0752139c2ab86ed033a15241aa81bf02de20c464884750199206e40d84c9033a155c468c355037d206e452800311aa244c4278841239e155438086ff02de206c46048b7927a24e2452c557112b0d640ce880f09ae06fa40ec44705b1206e0ad94cd12111f461c5848529f510ae376921f22c5000e001842b26a917c632294f0885710ac3e8881b0be224da40dc7d11246458449547d1903614f43e847ef84060aaa3e8c7d1085624223e8c923103613e4486881d0aca4bf421e87d111be2694463818f02e64c8c86789411ee224e23e8c9231036207448687d1114a031c45288b7002a000c00c80ef0eca206c491890d001a16242c19323219e19ac47288d9011a19240358cb68fa3206c49187d1103a229a3e8c00d1036248c00e92fd02ca13e42b2843d002a000c00c881d01de24343b2881b124616242c193230cd6230406384e302b64cdc6e986492651156e2a7838b090a14fca6d442b9246206c27c8003121a003400e8019002a4c8ca9085f112560d142a788c119c205cc3759409113a1f442ad416b889210aa001c16b122e1fbc49188952646000a44ac92325fa24342c485830cda5b64335892b0c92003400e81651d1223049c588d490874e84460481b82d6245a3f7c16b2d76072448b4723a78e1fda365c53d039243922f8d1771245156e006801d003200549b6807a868f0d142f8416d85b60cda0b5c92302da05ac453416d9182248c0b685d502d6003400e8165002a023400c890b00f6244c035815b198905b6491893f019a13a448684471246155c0b6872311ba156c41f85eb107a462c0b581d922c20d742ea838b090a53ec0d6892b20ea249c32484e90706003400e8019002a1cac98b946b0de61bc403d88a112260d1c1f6864d0d961fba391c16d09d224342238557001a007400c801511ba17542ad8841239e1c8c9c5807a8e4713ec1c38389238605bc0c1805d00d20f9430288fe82db05ac2ab890d001a007400c801501de23742ea81d102ca1c8c27d893f1036234447b815b02da30049be481b818e377a391c4e9088e156c41e90ef001a00740b2855703a20054046872302e64ddc44a818f11b11c8e47a88d111ee01ac0ad8cb8895b0d0c9b6416d91f624342c485830cd6252447c416b801a007400c801500f645dc48685890b0612b4495892702da19ac1c3800d003a0334493864928e2244c0b58722895b12b42ab88dd22ee243440d892b0e560334222855f107e45e4b4e481b925611d4988818f0aae2374006801d0af64594395890b121210fca3790771e0220fc49d83750a8205940fb9472895b12b49aa472382c23a222eac387001a00740b18e2a895b5aec1c5848529f606742ab890d038e206c88786f70e760d648dd8f4b0c8e15040df84c902de1754493855711ba1c8c71888e5095a5312391d333108621a4b1380cc8bab235c4618935126624b4222815b255e4f0c25686b905e61c8c2ea86330d05443e40d890d0b12160c335838b090a53ec493800d003a006400a807b12561cac2ab88dd266620fc8bc87490c5a2304495910f015a56ea887c00d003a585c2a08165122603340ad910e90375b641c3855711ba0e2c24294fb121a573cadb862d10364ccc41f915322f2249c6f78749119e056492a53338f724cca40dc55711ba23ac71888ed26821cac40d55cf801a007400c8015015a230403d95bb8f7220fcabbd15302b2068aab8c48d1cd954e60ce929aaa170734a1a4955921a16242c1866b12aa443e3248e88927714e41c3838b22a645e40d4910f0e9124169e681cd2745240e48185d90bbe2412481c93b0bb6240aa72c9410d8a253a49ec6c5127953662238445115d526e9e99602a9131b14489547b82b63a02a1fc0c7116550ce7b28dcf04de3f329d1c387001a0e2c00c93a2a7cb)) (q (ReplayFast.packedGroup 6 0x2d52798c16102b2288a791c00725d93c5e27a8ec90db61c72788c4ab07013c3ea9990869e03057454c4ef585fe05743648e649d9316ac2d491aa9d1f0bfca1b4e89850a3f0273fc1d31ded39d637b84f924e216a43924d8b9b163e12730c6c72432223c445913510764c524f2c15d13c938c6278912a9ba70bdc5004dcb82de4a126cec30f209d1ca629c87290a36454c8bc81a7221a1d1a6cbd1990eed07062d981c09b1708947894d75857203326b4d4e92585353e0b39368992f1d4c96d4c8d981a325c2468c8c9a87084c95a4d15aa46179208cc1192a8933c6124965c877f120c24483be99db166c10685c10bc932b62e28cac99cf120c2448e10996f04a40ec4cad890e12142d3937a9923012407c8074927b1d4c49e404f80661214244809f009d30be241848928912df6602817f17d12556260953c926b03ec49a402f81ee00ba4a8c5c3292a253ead78650929b09b48818d3e92933fd46ca82731f31251eae294d704d63ec24a2d5c51fcd250e4a1827504f209ac7914943928235d41348d8a928309b413b8d68927f0bacb57493d8b5e12ca49dc6c5214124e673094831c5a0bac737432d82160752195c32d065524de011810100e900be026802e926b240c1e1880510425a12017c099005d05960a48164926736746cb492d96fa550a493c2bb2d990e561e28394896f0d1425b491f89ae5a0a48dc73b2821244e32e9630921b00a4b2f490b89da474a0c8c4dd0321241629c8dee89e713b4279449189c61242481c59f2d11231e2d288c691ff072c90a431d8c360c7247dc05d19591936271864c8e231ab438848f98e82568a47bd4f3000523d62a08ce68cbb1974001470f89d61c3a476c003248523ae224934291cb0cfcaa848e18a8256ca46fc4ef26752366ac7958c91af1394af648cf89d249b2465c0892839211e8738846919301040b148c780620e5a462c76723fa2462461c03326b1230601980a329791f3ea2a87ce916f0b8c1738f6691671504ac848b1a6e24082457d09308fd22b613d8d9e914f3d2413c8d6e80cb01940664229914e22b48648229044e33c2456c8a719da3dbc1158f7a914f229c456821104263452456c8a719fe08647f248a7841e085c10a8d06914b229c4528f47041e085c79848a7914e3a3c10d82231ee5229e7888f0f04523c5a452c207041a479a450cd1904163d32421c15d1511206e2bb9146902f514c71947ef9a8a353c1708d428c97133c29645839b96427413d8f5e83f31e040fc455b85c62382032cf0b1e0219c47844063ab7214f494f94c28007000c981890d00c601942ad864b0b051f4615896c28c97063c427883d21de06b49d282d32b46230ca9f88aa8b070194493855b1212000c98185830c96230454689128b07000c03193030a7201942ad8583031e0e1ca6594f5029e1ae40d387c11076473c23088c08b0706b4977892e8ab7156c98180650006160ca7b83bb1182244c0c889168dff14cc95546df8a82581a2f8c4c722bd160e00180650e020e1c006801d2aba058ca14455b8b1a01942bd80030e021b84867800300c60194981890d070e53d4006801d02ca156c46288b71272056c8c48e21039a22b22adc38729ea156c482940b001a00740b2870129ca556c2ec84410b06231c0b985f11d9226922f8c5890af617c22c1c6c51196056c2798e1b039a22c22adc00d070e53d400e81650e02160c482955b0ab6232c4a7815b0bb239fa2adc00d070e53d400e81650e02556c2ad88c902e6056c8f98e75078a39fa2c1c38729ea1c0448289412ab6156e2ec90aa89e7110c99b4347856e246a085c53f039e15aa032d361019a0d1ca7c8909068e53e4031806500060b4c48688a70892003400e8019002a042c03d434789e6019403181ad000624342c480190b060054335855b06ba0b4c07783471bbe498ca1f4347928e254445794d9068d156e06685890b0619ac032890d0ab6498c49b455b921a01942c485830cd60cfc77a892a89e701942c4858309e619ac48f890d24c624aa279c0652ba510ae26391c480cb018c001890d0856019448b891f11aa13cc4538449021513ce46a891f0e02003400e94ef2ab6242c97e88c102ca1764a3d891280cb0194484442b80ca018c0c9c1ad274901960318003121a16242c194f90cd601940c9833f03724e6c47241b989ce58cc41f9153223223020c9d4f9125501962c4858329f219ac19f873500c6064c032894d0a7e0734476875d25fa233c45986b9231225120c9c9470a7e07343ae92fd1192239445786b923122502032c90d0c920cfc842406380ca1b7c486800326aa064c0dc84c9033a156c38086ff0856470494d80c107061f4494f8063102e1fbc46784f31189205e47688d909e7192427947ef925619242798f7912711f46006801d02ca232c475894f1286056c4aa442b8856242237fc00326aa064c0dc96ba8dbf000c9aa8193099206e4ad8442b80064d540ce855b08564d540c983ab89ae4c7a0dcc4d7033a156c0dc83ab263a10ae460892712560c142778387001a007400c801500f63f8c215956f1225064e9aa81930e7614f47a5464b860a23020c9d35503260eac8ed89088757072c484419380061c049aa85550dfe13c427b819d0ab6064c0e48563124e4d540ce855b0b1a000c380857b0dbe243432583ab127223647f188c48757) (ReplayFast.packedGroup 6 0x2c4c0e58aeb27422c4c509818f039a269429e8173069a2dfc8678f9d25ae10f45c18b651ee22dc21a6c173039a26948b0834d0e761dcc86784c70dd62f14a2d84ed1ee62f329d0ca891626072c73a8aeaa713171439252718c924e8220dc6a9082a49c420d4b11954a17645884e7597021eac509401389f24e2437b8e75002616140f1800b03c21c94305808d04a94e86b4e95890e954e6e32488c4962b14e4b4e921d2b592c4e1d58b7a9623278c5318aa51da62ac24fbca6313ee2c5458992f916214e2e55e81cb14c54df629993c8a6f7146c2938416841f02dc6b340d5841e2292055c0bb07ea068406a80aaa6e718e4b48537185f20d9a9b6c27120394af65c1916517014aae0ea8ef6a4ff10ec00143cb86860f2c0d351f98602558a8f7c83f2c6546463198904a23303749dc8aef817649fa467cdc72cf2062a3fcc4d525e1175ead685112d390eae5448a1302ce0eac29987b9107e454c8bc8b810bae03a442f92ab02b22dfc28886b90ff2578406647f99c4639c41ba871f257a20ca318c63124f90eae54483ab1426175e3dc8841239e20fc8a985330aae2d6417b8159250a464446781a702de0d0c57583cb831a06fa1d5c3ab067e0d2c39a819d066e584419c85550a8a471c413912321f644848608283288d0eae5098a890f7220fc8a9911915d505d615d80b71b2505c61d591ee815f47dc3fc87ad0fee473c15f806b15de47e40c0810f0796175c0b8817502ae02ba9b4c35d1129211615f884495df01ac5778366a6c314fc2b54b47968e2d4a9aac53d244d44460f281e722214ca6a6586bd880a274235ac55505b6584435a86bca5cf0b6c815429185224c82114c8a528be08a2798c1e703c240aa780cf311e0227728a3cd251eb6089483e512b9b8e420c831c2731f8104ee09e80330275345e1398d1688730d5421c4dd39ba62c8a21cc66108713f467238feb05ce3f42814c601061d3d268958fb125ce09bc7a44847908e42d279ed3291ea135de08b93e6927f35dc6b68277127d35de16e82e11aed3ca683190291e820bac8214d6d9ada3ca413c8f3ca0c7451c7a682e520c54d269ef870b0eb54d0e10992b4a677012c2e09406a56b441c95a433b8e6a0cea752c38b1d494cde1e290c8a6673fec6c3cd871f8149462e595cc8437389c153420f841e086c11f92511fda081c7bf525184124942107cf4d1e6e089c1078ce9047e3c62996c21b1e9a3cdc1138ce884374cb468c821b1a114cb611093728ae315c432853299f6e09a47f853219f8255ac7fd443387120e2c2198002a4370924a5c4fbb86121c7a413c33f29b912b60b9921b0c9a0bcc413837b21de12b2760c6a50b8a1aa2752c3891d82000a713c661000653026e0c18f02e63a9402f4d8784d6371a4a4c9491b0e389c1358dc09c4f3eec6c3c27904da361a627cc4f1c4d4c0e24196c89f2f13441ef4f3990a207c401b81369e573e8413b8fcc9dcf3c9c78d8f369d8311a421a4c7398e63b02768cfd11e7209dc812419b804a3b9a073c0e703353b067cb8f2a9ad700947608d6b1da13b060128ec09ad709a474e4943928635aa7cfc037295a1c2c38f4f958a8612a26c6c2791f2934fe71b82791a7d35067cf8d8d04f23f2a4a3c94704d609cc72749479a8209b46a64945928e25127a5d32301993c7e76e91aa9e3709a41368f649b3709a413a8d8e9b034c0c79b4d6b9b3635ac13d8f1a9ad735ac1388d809c5f3cdc7d08271242931cea708f1f04da3d22627ce2504da38ba61fcc3f189e2fb2628d66d1e9638ca627cc4f04ee319c16e8c72989f314416e8c4e987f52c49908c3f04f230d2990c2dd04f6319a988d3112642391c1718fd0a6430ba416e8e44a6233caca3b8e26802f005c00480bea6073e841378d9ea5df22b480e4f1d800e3c72976cd791e6e09ac79352cb806a058a961c2791e9120ce41992c1a5820bac1768e32a583399c1778f4ca57b4dbc8ef52af8b6e4e0a94dd0eb1f6609a4136826b1e9a41849c28db8a52308d48ef5289a82634a2939c2711c9d3e5ea6f8f969c4b390471b82771c4949c601f968aa4db193450a5263816e5892921c2ff02b213bc95e521f855e041407c8d38a4330abca28827704ea373a90acf0906ee4072906c3252241482e2d686088ccb199437e9628885710ac94151fd8d7249025a3cb510bb22d1a8f9c88f0f8a068a5a1cb43140d479e2a084f52355474e16a95c0a38b0fc49444ceb8a0633aa396c1c922b9144e39685130e913e7627c945a9e6714e4ac14d9b92863ccc7ce826f1b35466629a872b060a1bb4948518d86c61fcc3fd918b235249ca8c4cdab1e8209bc7d4514785ba0b847b344958d92482c906849486070c0c547512ba5ce09cc13d8f1e9e6b44ac8a38fdb05ba3cd28a3c2eb05c23ca2895cfeb1e560b947e8510f86124d2438f510d8a724b02873c3751da90f2e276880d239e4cb41e54dd98b3e00b41c94cb19bb203f40828cb09bb3333407d8dd8a1cb09bc61d50c98432424a855c6d10d6d424e0119564a0eb13d41d24d63804a358c760826f1d393fd62a092269fc7151420b4d978006506433544dd8a6659840d143bba7c60eec26e84e314911cde39b873923fe365a7ccd2db0c8a16cc8114f7b89e250827bcc1e303ca0a9a7b9d43926ed3dbe00293209e973d3416f8f409b17362c6774f47a19e))) (q (q (ReplayFast.packedGroup 6 0x20a64af872b105138d61a083368e47041c9918722903b132426b871c8e47041c391881d0ddf28540b087350dde45ca40ec723020e1cd429b835d248e1ae417b93190f6f05bc4684747815a56da391d171103a1d1c50d819d17120d7439182f70f6e4a12441c72b22e920765cb91670fa629323e1c81d14211c8e17b815b11060d8425e87228f5b030422889268d0b0bdc1b342d98a7e153c39a819d016e1a12083c0cd0f8603c4083835d05b24574a8081cf0916059c29f854f0e6a067405b81610d0b3544608957c85b31f0c15f82d90f5a1a1422889f982c238d2342d17113f21a143b547ad85b21f0c8b8815b0f5a114471a47ad857e1dac3428aec85b31f0c078835d03b20afca8491c3018205bc3d6845105b11eb63d68a149c6b02dc26e490f8a8a46ca3e1c10722e21f0a438c95b13064e9c4d347c386ba1f0c27c915d10e221e63b681ce90e3122c3e181670d9a0ae44ad853706ba056c72a82d7040a0bdc86583671cce1fd4127823722a617ac7408e35034612441e290928f871f0c15c887924120d740ec83552766030407689a710e2268a43cd23310f214dc4f78345142a12dc1b148798a6e056c43c8aed216e21243fe836705e6243a919c53706ba234426a926d142a42dc41f915302c2069c3a19232a4db0d74468816f0f5948264ad853702b621e44c147c385721dac1ae88d102de28743d6c4e311111a161a281610ed1137e22d86e887df12f43f987f52316454c92a876686bf14dc1f74107819a0d7c50d84df06be45c45cb89ad02b614dc43c8af306aa138c0ad82bf0a6e5b3c05b87c10f86454c8e7882b0f5a1fd4248864d23ee0e3435c82f306022cb4342810703060304904468580ba4aeca97435f819a1a1426f926d06be4a3e3958161226949f62278449141e4f045085135816e47ccb4e435f8a6e256c0ad887913060d540ad853710f2260c39584f90c665a74442888f231644d443b87670dd60d7a43bc6470c92268c22d967287df21dc1f7864ca4db45c493651f5860201a41e8516789c653f2416c2831f811a1626f86848ed720b457a468586ba0764245816726c90d7e0ad872b0a6e1dac98b84bd23ea0d7c34251178e42445c3924493a532124a44fc5a7171d137e8b8889f09be2e5c50d815b0a6e1b3443c8af289bf227c8b886cd02c21b3ca7e910d095e137c3fa889724da1cac8b38767019a2b9c32492ff15d24ab456d526da9fa138c50e4bc5978a5a7244fd17124da46fc44f8b8b0d9e459a936c35d24da1f4c57988d1143649e60b78a16a4db2e243a3c6cf0e8d490e8b28a1a905b20b49d38a1c905b559c3f88a4c8e8f14dc4169243111e14443a352438a6e21dc4168a1b143a223c8a248d1833a2342919c5110a1e2874b068a148e8f1d1c5c48191143520b68d4882d216e49b2914d1bf15e147f63678bd8a0cb41941af904ea37701ac2218d28a2e345dc0b0835d061e4c0424581671ccd3dce24587410d9e54b27b8c359051e398277cced506be3be27aad0c105b5325664a91ba86b30d648684e61a63e32561ac84d725e12c961ac819d0679246e1fd84090a590e3e2df838e92231cec8cb490f8916059c1ae81d313de056c17b8e14913f46fc5c4486395da1f5657987d382c2218a3c3d6471711037e06f95f28e87037c8b8468589c61d243a1888f111a1ae489a8869030a4adc342476d88e65afa15ecb7f14260af4182820f02ce0c3c0ac8e668ddf19048fe46c38e6a491a289c53902b239820d2c539034912d6b4f8872815f02bc066442b833a1cd41aa96ad0a7e4bd448d86430eb102be5098b7f057a10ac18280af0d9a2694ad480b72aee1fd2057c4ef057a0c1421580af15d605cc25a93db17064c6c8a4951327ea21cc3e9950f113e19dc3b644b595d6153429f820f2ba60d5c868931d039e19a4375847916e22d948e483a90bb232549b1442b819a284c5bf82bd060a2decaf287b8810b11bc0ce81bf0156132426a8085258d06a6323842a819303b487140af96fe284c0668b81057a2c4c06489a5060a244448780af219e2d92064c30501921b345c1907f15d503263668aeb02e6063c48789110a720c14239960f16e2032459282c52b521fcc3fa87f721de454c8e792d103521e1c3ea42bd841e2d620abc44f02da203473a40af889e02ba065c1ad039e23e2064c1731e66055c0a8854d0a720c1415e85db06ce1fcc3fa87f721de45e441d92d126f2543c06480cb0d861aec25a86ef0a2649f273ac4ef00d648a25e2d2332b512c46255939e91ff149c2948336869b1c7c37a86e6841f2c441a68b130a7a2f1447f8735067e4fc49b08a630ebe2694205820e978b2c4c1a68bc529aa2dfa5e2cb1116260d349e6929f0a7a547c57591db2a72132406091d50ace269422d8b8117064f6c3958b65019a4e6c5b84b1196260d349e6929f29aa14f40d68bc50e6a0cfc9f893610ebe269421e845b0816359c05b8abf16222b025e2ca8916260d34a6a8e7516fd27de29c86c7251d0d3658981cb069a11c499191872d7e131c8af89f716260d349918b7f15122f145894bcd8a7206943639650869b2a241a68a13067e059c93c4bc5942607344d28ab1816e490a1a6cb13039a269429e83ab27420d344f1938b157e2b0c560916109f2433c7ce92d7158a2a94558843d0e5619240638ed31e2a3d54462434d819a) (ReplayFast.packedGroup 6 0x14cc27487b9107a20fc424925922a61ff40d8815905ee285c42f928703460d9c25d850f00ba02b415781372bc6038458541b18f7221243fe883f22f2454c41e918b24b213a4299815905ee285c42f928724aa068c1b384bb097a143c02e8749015a0abc339813f026e578c785931708622c3a0c6caed02bf28540b9815f17ba0d148f0415faace4a5a061c0850186057c0d880cd021a063437b855309ea33842ac9628831b043429986f70aa613d467086652c5219a445e818d142106c60af80cd09ea1bdc2a98ce12c5206c4477919a83631bdcb1486690cca13d42a98ce10a660b6445c89f5031b11142af883f22a606340d842d98cca0d5c27a86f70aa63384299873b0f7220fc8a9818d2d5a06c62a984f50a8246f43f6415f97122bb40c786f70aa613d450a8ce1122a05ccb14919b05ee48c427691b516cd054e8c081b122a612c48f7410d82e6285a061c085020e45dc5bd92bd15d502160838085021a030c04a9501134a059c16c81591425030e083808501860432062c2bf0d09030e0619323135a286c06690cf057e0bdca9790ca81874c8c1cf84290d9610b445e80cd0aaa067497e90cf0e560afc45f88bb141e49f438686b90da6458c3f68885111a16f4434913502a6057c0618a1101da0ecc87140c3a316496432483a9267e109c98b8687018a030c1f686f10c611c36894814f22691b2e0ac839f085210b43959135019910b64ad80cd02b20bdc386834312b6056429d819d09f215548678877134213b436580c101da268c22083a908591b2e29d92f1218205bc7bd81850d7244343d9442d8e5610b4b2488150f621b2c0c284bd267110a69918b81134a0e7c21480cd27821cac5b8844924e110a621485e188b60fc41aa80ed0ff210d2214c0cd134a1cac5b28b7107a3113c938439f873e5b6450e439f88524c8cb6c90cf02b20bdc06682bf07a201ac5b7410d810a041c086839f06ba0764468816f0bc2542407680c1142e1f0a2f0ca1712b515b60ce835511b90e7e589835d03b2269c48b8915142a056417b842f0e1a0d0cb6990b901c603040b792c7056e47d486585e1164e01745b38605073e4d7a1d3c4f50e390436083810d0ada0e9a46ed6ad259d21c636c86c28adb51c4252804311ba0d7400d8f23258e23421d3c107010a04341d3887088535b644d743a78a665b6427a819d0aaa0d740ec892b172e26bc50e89290f72150441e883f24b21b2c4a58d612a122de4060844708524b7c1d3856d16dd252e06682f72c6d21c6b6c8b8a8fdb120c47a854121be56122b6c5ff08da15b2394c6f9239a437c96c46cb8906143c1f587290a590436b6c8b82810b1b2c042810716261fb408686d909ea150c06e835521825082086ca1506ba03741aa88d12182286c086830b14020bd492486b922c622443fe9562821b286c26a8533021a20fc8bc91630d7221c2086c55d0abe139421e8a0f01120432438c4f510e1063628e818d236d1fb63f6835d24f22342438c54128411fb6083808516260bdc3f6470d8e1a12ba3f6c4f501ba0d5486087ed0a861b64a1047ed89ea2e243958bc502f20332257d17d06c212f425792528f0f10d400140858d96021204ac555033a1cd43f64085820e021404a878710c713d40bcc54101ba02ac1aa82cd1d4a4bc486081790efe007c86c91188eff078c0f282a4810b041c042854506ba4afc3c386d9094a13d4a10814511a10ebe23783ae8ab322f48cd4085820e0212232c61f0c8902161ae88d101560d5426484d502f205dc3a1800308ca1e1c2a0877f149a295c52988cd0a6218cc15c8085003e28dc86c83a30ab20d04b32477f86aa0d7446884d50e86000c0b7877f09d213b44a58085178d1e1e1d58bd48eff35d4444446586ba234426a8743000605dc0bc8355015603740ce873b192a5ab400f8b130746466c8f34107820e058423282b706ba5b3c8a987f5216a0d9a1f7c2f7057256a432483ef111111f6001808288cb11f423283450fe2041c50c447d88fa041c4d5447d88fa041c3668af08e8f198426f447d88fa1d1c08392288ed7068c05b89aa8e8f11f4083872386ba42d450c86ef9b96234223ec107170d11968b88b95020f041c391846508fa0d7493b86ee88fb056c083872308ca0d7493b81d309164ffa232c4650e4645c423e8a1d13de0bcc83f8a1a88fb1194179872322e211f46b2810726461c8c431447d89c6056c1798537234a2bd2232c1070e460d7423292770916059c1ae81d327f21bba232c1070e4645c4232876b08fa42dc42487fd107e45e48a9853709222bcc4f78adb1bde056c180874706cd11f68b881070e4611f43b5c76b15ea4c8c8ba4465a2e2041c39184650efe1e1c85b883f22a612444f7815b2d9d1e1e8b881070e4611943c3877f8ed61dfc99191728eff0d0c1ae80f1039e3bac1638ef8892345943bf8a1a88cb11948b881070e461dac85b883f22f217ac8a9855710e2124475c924313dd3ae685b883f22f2454c29b815b0efe2bcc8c68def0e8f09e40d144918a6e0d1457989ef1bde056c248862d03460e343a3476b8aae1daa232d171020e11943c3c1070e4611f6991847d15da1e1c50a447d868a2bb2232c601058e3b1c5c589af09f24dbc882846508fa3afc37a80031d7145d6ab39173963a2f74b238a4c9d03389c1c593ad000501e62f493dd00f1)) (q (ReplayFast.packedGroup 6 0x3baa43ac3791ded1f0e17d8b268f674be45c34769971210bc5c346838dda47c2217c6c702b2443443a87b326290fbe0428b5a8797488452a42d389d617644fb4179839650d2086c0851419041e6a7820e81872d8c042c179010a04341f7817906ba02140d681d301860b4c55889a6810b041c1e583ef06ba074c06180850d05041e083842e8e470ae492e41078eca05e41f7835d020e1c8c3b4887f05721f0a43fc3ef26d11da644a8b1a885f05e40ac842f01860c141f7808506ba4f548f882bd0a862bb446884c902de05dca0294208e4705e406184ef07de0d74444816f11a22bb20ccc177033206fa1e5c723107e454c299817901860c141f7835d250a1da40ac816f07951f467ee82e31e6d1f0e58e9267162d193e2e181fd2b5e193a344cfe1091a3faa2a5c111013e4ec412a44bf8a82395a0bcc7c301860d741f7817903a622e20bcc0c30d121bb42a587c307de02141ae88d1099205bc26a887f09ce1c8c3e8884110921ff45008179019a0be4ad441799196283c45d8a11075212fc2408179057922ee234843882e305c408e8e608d130fbc1ae86888f8721fc391883f22a614cc3e1895b2b5a063c4f747c392b60fbc1ae81d910fe542406080ed0f8522e616989ee90ff0fbc50a4689912a2872341c35d05f255d2318c40b1b8d178622084b18bb212c210dc2010435144e92f870887df030c1f78085057a493c41787fd05f20bc4b12827526e112ee41787c72d9d12c6324868910ca119e92c918b163d0fbe86780c305f212c406184ef085e178497e81590a2622ec25d917b0c6223cc39a846707de2c0a25dc8bb09e2030c25884ef06ba10bc2f084bb0c62453458446318c62030a289c4b106ba13c421785e1097622e4594853b0186073c878959d087a144c341917b130e16f44c44683917217841ae84f1085e12ec4d7451393161a0c4e744b18bc222e41ae84f1085e12ec45e8513146e12c44f9451386ba13c421784bb117e030c28986ed23da577c43f451386ba13c421784bb117e4bf44668513147e1cd423345138186144cb0148bf965227ec3418a52917b256434189688bc3030c17c88b92796268404280c30a7610bc59488b92796178445d81590bb2526a45dcb29019917861ae896312be17642f0896923920c3c82d45e18dda47b441d816d0bc2258245cc0f106ba22e40e7842f09e24a0a45cc08506ba0c3c06182f909e214ec2b2842f090653ec1fd8b1886c30d8458296448ca3170c32844918176124221cc0ed0871224e1b990e6911b00a449a487984f2250243bc11326b10e562cc83948f9f43143e7481f8cea430a40ac4cf123d1fe610c9658885b0e2421647cb8e762c923c4c6f52155044608888c28eff00a44814769a49a030a39bc20f15311c8e42780c2810b1c04042470d804658fa383d5d5176d018e23980628473086411c44978b6e125a378c59b19b10d9615f83648d97057491646bf88863b4a315cd312d5203e465144b1868a12c406141ffa1be53043154083833e444c04181ff05551a1e21189508d070d1406182f90963478c85e95db029e1fdc2589129107649d2318c5d92c0620ec9e98acd0e0d16f6ac3816c8abf47749da45138a7613c42209586885f030c380835d05f20c3c2af410781860c14363851302b214448868f3310ea4c4a061c0c3020d0d6e1ad83ec873f4b1c2b640c3873e030c27887350c6203c429d854f010a0d7472b80b7216a5a621cfc631073e0334061847106ba021450c90b5061e10bc1a09046873f02145c9835d01860e7c2de8b950e5618c427889d128b610f49388b748b7b06742de439f818618c4078835d073d16f6a1285bc8ccb03743bf86be8c6302144d583c9018516f639d83571c69157e1a0904e8ab33b24303450d83862f94994446788e614ec24183f126aa119c0cf8aef2b86444a05ac53922a645e405a9154897721e48a8449188ea43da083c085020e2dfa216c57b0b1a3a02214c389071649fa213c35b2a0d0fb639b94168187021450c80c307da02149e78a1687db030c042872281872e1c042c0c3264602121cfc1cf2869057e86f84570b25054e88987ec81d703ac8899354810b054c061808509f20d7443c943482a70214061815309f20d7443c915c82a7041c0a991772636063c5c080cd14262e0c9458893103e1f2c33991791209054e042810715d5030e061815310e2041c5894153810a030c0838b1302be0e7c252814f07da0d140a943ed8a660fb4252814f019a46048a987f5107e4bfc9be855f11ae2cbc4d7844516de4ab45bc439f884e033447787350a661294a388043029e1b64b168ae70896235c26e883f016e454c4c181a724aa0e7c287946b15d1109e1f68af482bf057c1f6d471070e129436c854309ea1bdc91e934b0e5e484c78b871d0eba186c8ac83172156006c2c9415f95da559c252814f019a2e2c15c876881870214061835d03aa5682061c085018624440af42d982e60bdc8a5415f82be0b341f6415f85b2057a1f6c35d03a62bb4579853313de13a40ac82f70f72285c943883d107e12ec02e925922a64b4c42f81a315d2143ca8a43b386664f4419c439f8906150422f83f123ce489c06d8387222506c62a08edc831b1a0c3c488670a1a472a061c08506ba074c061818d03620b6616c810d0922295a16cd165021a28720d8caf313de) (q (ReplayFast.packedGroup 6 0x524472472d82523bda286cdc70e5a555c28646df82f203ac0ac8e7102ce06341e583c900363dbc042892f0dbe1ecc01d8aef269205247ad902d27c20b7436c8d9c8f67371c3969557058a511a396d0830eb609ec46e43cb82b239c40b385431e464c1c6e380b70f661cb4413955707951ece6e38c89191650d44e8855f1eb6511c13d826f21063f041fc873529f64c0c0e7832f06f2413c16e902c8f53058c3b7954e8ed30d2447f44eb9d96357413a8e9687df00cc66543358c424b6a0d2c53d09d506360bc8c89191603ac0ac8e7102ce0fbc0d28335031a13d41648ffb0f9e3d6ca2382770076420c2a088f50ede11920c6c33501d605e40ac8e71031a1ecc7fd876917120564738842f0e562f5c3d486331eb6555c84147b3834a0b241f74335834a03c41f780eb02f2056473881670cda0b547fd87b309ea1f3c7ad944703de09dc841854108ea104420090771dee41bc90183351a491f3e0b391dd148201048d581630ede0d2428d954e8f6703ac0bc81591ce206345c483ef034a0b543b4817901d60564738818d0f651da60d283ef01d605e40ac8e71031a2f6c5ee885f0d8e071c8438769148200eca2341a587de03ac0bc81591ce206347918167260e371c05b89cd034a23d488183cb9eb60f2ca2343ef81d605e40ac8e71031a0fba36fcb3703d243147ad418d9e46059ca1a89d10abe3d6c1e49307031a511c6e3837904f609bc82790831f820bac34d83f90c421b7c843418d82ce157c7ad89d1087a13c47918085260e371c05b827b137a26ec867863728b6420c29c8ea7136226dc4d984032cca19241d4818c8ed329140b14745807600d48e9472d810a26d40ec80b71c2e0e0c6ae45bd863e43aa280d5cb08c905e62de833f01d616f4280820f09c605e45c593ab171114062de833f01d616f40bc876909ea1cb428082f317162e24576818f0e8a1ae42a088f52c16508c8818f288a031da427a848301d616f40bc887f06121f3c1ba85011d4521fe0ac8e67112a3d34448887f1fd92256b108a410e3d224663c827704ea09a48308db91f661f0e193920c8f5314e413b827523e61d22396c76901d616f40bc815906961cb417987c317162e243d481c7059e0e023d4c72b134e1ea405b80cd03464dbc3e388ca8f5344d44d3472d8b7a03ac0ac87690e5a29143d48eea90db084478c472d838e0dd41bb872d1cce3fb413a88f522063d323b4c0eb0b7a05e43b4485f97b62c743d58bdc8f53388c44988c902c63a8c01d95108e5b399c6dc83839e464c1a0d2c9cb25f227220bcc15902f222f40d2820f02ce0e0c39681cd1c451cb69fd815906ea0ddc8b38e671caa0bec57989ad165a3b0c15d86b926de03321c1c1cb27f506960bc88bd09f2056429d950b22fe2744a1581cb06ee10f40d2872d031e18dca2d80cd070614e4395885f243a57821c1c38313591d16b68885e8e5b2bcc4c1872b226a3d2a0d2c55f0a762e5c4d78af5016e06943e3889109d61d120bcc179041e0cfc271831102ce05643718ef50e5a4eac5c94179867e157ca8584f10a7605e4a12886d05fe230c5c989ab15e21ea435c88d690db14ec278942b0abe542c2a785691e9a0ddc7f6929b04ea0c9c25f8db882f305640e5817927fd1cb64618f7317c116f6075808516b60d043a085bd10da1cb445f486d8b7a056444a830f1cce0f240b3482984ea4b0a341c085164516f61a0853f0a9e1cd40ac80850b7a4574a8081cf033a02540b38c110a5a0fec6a880b7133d16f6061830f112a02145af83410a7e153c39a80850d060af427884bf0c6e36e44e880b70b7a26da286c2c9288d14060f48b26879707a4161899485a707a41598e9081d7285450e810d01d60b4c45e8107219e1f3429f84f10abe18dca2d833f1eb60f2c2758dc7016e09d44b2895f0bc22582275c4f10a190f2e4b18a39016e031c6e392dd1c0d0b4e16980ea870714045bb42d385a613e499190cf1f3a1db446c8f4b0706259c2808a3c8707063c3958b1512b50b4e0c782d30796083a169c4f12a1618dc1c190cf13a2516c21e82d30a0228f45e68a3a85a725944b3895f0dda1cac169438394a2258c5e68a4e81d703ac45e80eb09d6041c86787cd09e22744859945b087a256415d838289d7041c27890b30c6e27ea075c0eb041e20a427c90cf29aa4c8c3b681cb09d627fc94789fa9053083c371816702c2119c74544eb9052259a233c6cf148e2952075c53b2a1603ac8bf92d7039610f422d932313fe25644fd89f50e5649c2075d50b09e213ac075896512b2259c36381cb22c64a7cace888512be119c4b0438393fa27cc25889f481d713c429d80eb039615a2075c0b709d613c41c1853b2876120c4ff89fd0e5602d489a8897029e4c3c71888b313ea1cf407544eb89e218dc4fd8a51149e072c94f8a3109d6546c94947a9ada206923d3cf571b8609bc7de47459af236e46cf82eb04ee1d12280c18f018e249c3d387a910da454c28095ac820f0cfc08348dd94823d6a45ec33f1179235e9f0942b1e51232e448969a91870bfc5ca48bf810a2d848ae928d2a0122f6b1c8106903302145af43cb87961b3cb68926e82d705ac324937711d612f440c889b262d22ee45d899300de26c245dc06b00d22cc22dec43d09e211ac22d89b10b7a26ca45cd5972609225617f90b491133dbc92b487f86ee) (ReplayFast.packedGroup 6 0x2e3c70383b904fe3f04137809d1b8e102c208907720de108c01885a5072620043ce8657047e349232bc04901f6033a156c12505ae383c1b682ac812f00b484180970cae3f0413890271eb51a1e83783852106421483e9087293e3e2c31a804d1c1e381a32bd0270cad18d60ee866f0b7e184ca4691af0fae212c41a86bb0c69195e8418f5b04f659dc6e34239809a1684309948d0fae08e48378687080a19c483b42399006170c0ed8385118e20d424586c10d56195c8434097a10a420c0168d25012e1bc47e082731b8e00f4a69907d0b2a19bc11c81fd0fbb08140f84239a9a641f48798405045e41dc7c583c704711bc669290830c2600b413f8f8b0de241f42ca866f043207f43438dc700461f7470380f301322732378d6a10059025e69290852106184c0168f5b0b4209ec1388dc71f821bc47c5820b012e41f4337885583fa1a1e202828312be41da04bd0850b86082c84182711f8209ec6e38613005a1f7470394950fae208c04b906f080a41dc3388686812f200c841827b1b8e16840ed8613070a2234463883520ee122c36086ab012e102484388270cad208e051824f209e0ba473882c5260d1f76141802c8de3420c7ad827103f23f020fecd25132a41ba0fcc27f005b3fec0fc87dd005a41dc41186f1006e16cc4d0907d0d0207d41028233048e3e2c000906f0822371c6c381030536381c6a187d90fca0b0414c90648003170434085990782179442988550fb2200c0fe8001072526864d086f1904600b483b87dd1ff63d6c4e4907d0d02511c9908295053610447c58e0720de0f0437849c98fba208c30d802d1912322c2d385c50d1a511c990831d0536100420981e506561cd46cb875d21aa10d485f83890dad208e01690770fba07e47fd9085104652b4353894b8cf20332411d0851ff632246458f5b288e4c84208906f00621694411907d043e0f041c995232931208e2098401065608fc08882aa805b1f740fc8ffb0806102c8378dc7005a252c01b85b31b0e52b40fa907d04663e2c41190850536381c04c80f51392350a411c1f912961f742d9803703ea08cc7c582050816371c201906f005a3fec4118e07013203d44e6d495139355fc05c482383f2252c3ee85b3006e07d4123840b1ff6361c94e82971045252e3ee88398816511a3eecffb21061fe44e690772106272483e85951ff619f44b381f91296273c7c582130b824f5c14d8e07053203f46a187dd0fb220e43f285e505820f04832906f048e43ca4e7c29527ad252e4e489cd0d5241dc7fd908320fa19f40fc90850c264f5c4a58f8b04261a1c0888e069297421483b8293129527368418ffb03f21fe44e5c8c127ad27264b389a1a95a07e24a5ce072be2108c55a492984f6371a328c2771ff507e67fd8d25129619444949077020a17a46e38d8703f241f411583c71282381c14990931f15250601180992cb64cf405c41f99a4a3fec4a58651125241dc2f48dc70046361c08292911f16012c1088941210a0a6c7038099017207e43cd49418422012c2f48dc70046041433c95d70fae1f6c3ec87990f261f9405c8937058202641e18e0720de0a5c879824920c917a60828411297641bc10280290786250483e868103be1664486933b100e3e2c42c82310bd2413c951817f148239c2494c5b303c2100c205906f1b8e361c01480ff0c4224a4842868f0536381c024809901721e6c3cb88050f3a077c83e85c5019e108414c8d96925318842058dc701fe100c8378029080e24a483e869723624a447c5804b0422575c3ed879300ea01c41dc87350eba2904738817f209e092438b860e928300a410282351f16012c493c0750f1a1e3c3ec8803072615bc0fe46519ff6420c32887f984f2371a328d083129634947fd93d7139241dc32882951f163bec83e83e9290e1fe2411d0651505194669289c920ee041433f90850c26268487982050ca241f42ca83c71282214c42c87d91046575cb4289268ca30814082921b046a3e2caeb86510fb2108c3f28e0705820a5c83249c99a4a101483789a1210a0a547c585e313473bec83e49a1a0de167c6928efb20fa08ac4cad66503be548c4a0494b9a4a259ca238ffb1eb60874013840b082241dc83781050b4a0f0c1c9932110121e5464880751c0e012c4a5498b903e24ba494c6771251262608e8ef6930f371c479908292d3371c84182791ff5047e08f8ef692cf3fecb0a9082924f249c7c549618d024ad24afc6871c0d2566692906f2cca2546014859919224f74a4c4651abae56bc328494b85263e2a4a0c66f292d24d62d98cde922b026407b8914925f0a1c703492b87820e4a494c22b01fe09ac7e08023078a1664a4c933b10b23e2c3c9965b124f0a4c70349158782245248fc28f1c0d24562cc90f4905b1654b53409b81360264416491182263bda482c12f1ded240e09a8ef691ff1bb4289482d905a381a479c27b1eb523be4b689d900d629ca475c71500ad23968ee906e91bb138c7a248d784de3d6a1cec39d1541232e3248a929187599483e48bf92ba287c0368a0290d729f44358a7e916725b44ec8a751e2a29ca44ad5bf13d122461378dc690ff0a247c5485fa5661fca3e7c2892d451ece33e8595235d1b7e2bc85870c8914366278e2504d249ca1e5c2bb096103ae0c6817901d6056473883cb0dbe143401d81630ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d6a08dc51d225d023e0478dc70236047410682c9210609ec7ad802b010a2ce46ac86331679083608e811b011e371c841802b042e083208ec11b011e371c841827b1eb63abc08e4217a1e602dc4cb8633047248ec4cd420d811e261a08ec66d1b8e3e2c841802b1a4a008c08e907d0b2a43cc05b96652675047634e965d008a106208dc08f1b8e3e2c841820d02360474692823f120a085c8418dc7023a0ab4692423fa1063e2c0478dc70236047469296a3120a1a1a08ec215209e3bdc10b8135023a41dc703802f047e421210bcef706f20b5a08dc08f1b8e3e2c841811b042e3494757811a842f086483e869d23ba1062106c08f1b8e3e2c841820d042e3e2c08d828b1a4a241408d872d1f150a2e0f0821920fa1a7434985ad20ee19748429441005e0a2c703420d811e371c7c59083041a085e10b84e7120a3492273c20b04323d6c83e8781210a3bdc09a811d20ee00bc70342179f16139c69282d70ec6213c83e8217125721d4827484f8b5a337a3b1c92b05ad139e10a84e6841b023c6e39083059a046c7c5820d1a4a1cb6a56907d042e139e343904e841b00ac0428219042a41f4827869d20ee040477b8379137226f44da84e72502213a08dcf8b1eb65a8c105820d1a4a41f434e869320ee42140178e0702361a1e77b837903b10ab666f94ad0b6e1c7a146c51b0ec508e628d932a811f023c15686870592420c3438285210a3e2c05190e1276200fc0198283051a3d6c8378d251c0e178c105823920f91a1e39682d68b432ecc0428ac6855b023cb4a8f8b2106534c01e94b721e641f40fa906f0b2a178c2cd85751a4a1a1c1568217209d0a362a2882683fb4d2c146923c811f023c7c582cd050a421484180a3276202fc7ad803f006616848378d25041607f483e869d07b641da047d6951f160b34879906f29a641f484193b10b36178c34f8d2508da023a495c8752d45247e5be8c6e923b247483483c71a3524761e083c31a3d22be457907891d7338c690827119f1231e4638f3b05be38b2463c2dd05d23962425c84b20e521863c8886090b321646c548b39c0234dc13d8de0915f3d4c1388fb890b32164106821919c522366f082711bd121667a98d1f04163e12425cfb704e23d42416c29907d91bc604c80f3105908ce11982310de120d607d8dec900f27b40358aae8fbb19a400181e5053238723e7c6d3227d1e6e4598a588dd309241bd45c38dd2170a3cbc5411d911e062d691008efb4b1c0e246f1a97e0dea374c10501fe36f2028c0511a3a03f465a46c19e2a299a26fc4df098a516a355c03d008a10722e1ccab020634a21eecc8718f6123460241fb80d62f2a0fcc5cb0e3623aa0aac27720f1025e1e2895080a3041407c8dfc8063170c4a7949c805b079486f402b805a00ac0aa8031126a3494b50907d00a2086443f4051805a00ac0aa80312d4241f449a8d2500a2371c04d802305123e2c0258097080641dc08083c701724cf403a4097805a00ac0aa8031126a3494b50907d05120f647c54051926a349420894d3297641bc83e822f03be3e2c40085c1123900c6015802d02aa1a446448c8b1eb600c410287cf012e34941448f8b041a41f42d396b90e4e51841ee871509b207e47e088910066049402840979eb6082c43f40319eb60554015802d012e349435581f91f8222441448f8b1eb61004092828f1c0e1b0483e85c1006259540fd46c18c361a442d385c504a252a418e96b929f210d433546bb850a515a04bcf5b005600b40aa80971f161aec83b81f91f8222440258027082241bc2d283c3072620243ca807501f6247a35dcf5b0d5705542058dc703f2515a0aac02d0056420c0aa907d0b3608fc6e3459b82823d6c01e87dd050a3f0430b859b1a4a0a247c585c105123e2c1428fc11c1e381c04e90f903f5166e1448f8b0b36050c83b459b880a0f662f1906e82ab420c015802d02aa371c016802b047f0a1483141f9805a0a140154155a106534c7ad8141850a581204bc02b051200b2015c02d210a025c01589351a4a050483e81551f1608640ed8dc70136008c2f1949d20de1f5c201879920ee040405c41db8b7e3494205841120ee41bcb3286750b3234540ef4155828241f40168097005624d4692822f297643cc6e3906f2cca026c2cc90f501e624ba0a0c02d2d4200ae04b9085005a3d6c11f907d03f23e2c0158e0705063f041378dc708161044018907720de201c33a83c110b233b2015cf5b047e41f40fc8f8b041a076c04b9085005a0134a4a87d70f32200c0188dc7013600ac1ec80b901ee41dc201906f070a231c3be848b028205547088e708063166c205841120ee41bc018892a83f3421411f907d1eb6166c04b802d03f23f041378dc70816104483b906f00620f041c98801106e262a1ecd07d1a4a451c0798941078e59942019076847f3d6c04b9085005a1a642d3823f1f160f647e0826f1b8e102c208907720de0f6c69296b904a21ba415696a31c1e381c2118a7487b71694018820b00960f0cb1f948c87b300b404b8f5b047e3e2c34c90850506381c02686ab1b8e026c01586bb01721e6c3cb87810f3a525406782052d46082c21084231a4a41dc09983db29560f641bc88ae8d7703cc07b8d2520ee3bdc12883db25511aae01680970506381c842840b20ee57c42118a86847f169c34c9085050e) (ReplayFast.packedGroup 6 0x1dee000840b1b8e349407982191046000204dc56f042e34947c5888705063f0414790850c32215483b877b1b8e026c69e8ef70fae0de4a4e8215209d1dee00094bb0ef63d6c01f83db20dd215600082831f82102c6e3826f10a9221e000856f042e3e2c6928e0711ca42144439077120a082c10a8f5b227a413a482c42301f6012c000949d0fb61e4c3d1878d019e0f0c04d88f3a0de10446e34887910e1086000840b1b8e03cc04d804b293a1f6c3c987a32cb6033c1dc84211dee04d423f48e58002085c39390d50b8a186c33594f90639221e1058855ad423d6a2b7c2171f16349401580851ff608442b79085105a41dc00088538816200e40180008adf3e2c10b856f1ff60004427c29b106b4c849c28d868f1b000449b80751b8e009ca5d8f5a8adf34947fd8211005602140008e070f1a41f42b79085105a41dc2058803a896511a3c6cffb1a4a03e4108802b010a00046a189610ca31f6c83b8793081634946e394472cb643ccb32456f8002186c39385c521aa19421eac3b904220f5441a906f0f1a1e3c01487d91006524c2b78392842f0b0c10b47e7878e012c00083e90bc61f6c8378793082224dc6e342178fce08146928f8b005602147fd821720ee17a641685e9210920b6082869c8bd33fec000829b264217a46c3421780023fec3f382051f1634940158085042e41f412c93851b8e03fc41690852bae19dc883482d85364cca10bcffb0002102ca2382171b0d1946328866a8fcf0b0c3f343d988060f623f3c02b010a3e2c1028e071ff6349407c882d20ee258483e869d210a00040e087e7109d1a7633c869c906b0ee41ea8c91005241ba416ce07105a00040e087e7106a213e30d86510b8a181c86a866a906b0d24155482d9f163fec69280f9040a000483e8259270a371c411d093102b100cb3247e786124e4238ac29d06fd18d6004803b25cd173648e863488c7200c3f34057a94600542e591310b4e182c27d81e30c3632b4a47805683fb186c2d3831d0aa217340f194610e4e07f440a871483fb118c97184fb071214640fe4715a2621c9c65687150e364a923fccde904de3782302c60519550e5601483948fbb19a41518d968f0f2ee40428ace8ec752040ef46e98cd2000c0f2882c8da33ed471d848d1f7d19461a88669000653e42d383ed22c2558400d8f308c9f186c0f085b31b2d18d68388d1d078a419a309d4270a59181667c826f19c503d630280f50c250e261c4838b0f0d18163028d368c2737b407b8ff08c0b365407e8dbc801f003c9db45fb8c02512a07ac10301ea37f22f2c32b0555171e61d8c5304ea2fca2e1cd471b7612346e245a18b8634046ca81011fe1167e300830904ad166e62590e517e516563688eb489cf16bc8ec424b9d7635720fec6d70b8d050e36b92e0823b07f482640018002050c14a824b0002047411a907d2106050c13f86a11ff619f4066411d8002050c14a90830002050c13f8ffb210a19cc066908304fe3fec08e86a080af473402b424b9eb6420c328814304fe0002116c22d1255050e0008143049510fe11e829f06f5092eb4a90831f8209cc4288dc682875a5411793d682831ab4a8e408b8052008c6dd405180a2139c680404d800a003c05f40018002420c026808b1ff605040a187f8842f092494e4143a106050c1028f8b1ff641f433e82171c0e09dc0888f5b1a4a178c47242178056021495a80f901fa349446090768287420c7fd827706921ba47ad4141a7ae022e02682c300010136841808b1ff61fe4026907d2106022c7fd867d005602147c58001040a05040a193d70cba044407892b51c0d050e841808b2c310506026907d2106022c7fd867d0b2a00ac0428f8b00020814692825d04b2012c179803d27ae19749a480f1256a381c14d86a1210a24c42d08bbb0c26193c31a8887235d022e84180010116371c0a0824311e505060458dc71f16013483e908300020504831907d210619bc1429084828334940158205016e050c83b82c71206023a045c04d210600040458125048600cc8709692811741f42ca8f8b040a050401e877b1c0e085c045866f0b364212045c5c1011617947e08853050a1f64a4a9084842f3494b3283c7080a41da0a0d07d1f163d6c10b866f0282421210bc595040a09c42cd8fc1210a184c42a404da1061d8c7fd87f921061d8c7fd804d0cfe41dc33990850002085c2fd85f30c02259c9eb865d0c4e117c3ee866a809b1d8c7fd8001042e180484185a10ff2181401580850c022e747fd8f8b2106081402689671c0e092c69293d70cba0a6c08b908520ee184c21f8030842f420c3b18ffb0ff21d8c7fd8f8b2106000410288230cda19cc33f908520ee1714202906f0b3e259c12582491a4a2c1c02580290772085a411cffb1f16420c0268e0712ce4f5c488865c809b00ac0428205009a09dc7ad824b1a4a03e487f82c08ec7420c00082451eb61d8c4944781889626d23b1c001048a3d6c841827110463f02396ce0104da37a234ed1072bad1a1e01e801702c6238232ec0a32761139e41a8ff0855b0f145b481de85173edca318dbc841b1e743c6408f92f202144db4001811e3e2c106907d05163fec109908312ce09e48798dc720de272c0009076851734944b3823fa1e60f62106c08f0419085e1c99491100108367fd9083023b09e413b8dc72972)) (q (ReplayFast.packedGroup 6 0x454448409b9a4a015c000808b05063f042058dc7013641f440a90c8813700042058dc7048a235a045c0570046349401580851c0e022c7c5823b20fa026c84280b320ee19d41e38423019f2e748698ba68167015c0458f8b047641f41178f5b1a4a009c10280ce8137015c43f808b840a022c83e8d2501361f9c83b409b8ef6381a045cd251c0e01241028023011641dc04d9085084652543ed87a301a23bdc0d681d28137381c02b8e89011641dc6928057048a3d6c0138001009208141378dc7082241bc1e189268117015c1228f5b00020814692840b0842371c35d908480af34940008ffb0116015c7fd80231a4a00ac042809b01663e2c1509085023e41f411586771671047e04d8057016649447c540b3804600ac04280571a4a3fec1088993166e2ce404d80b320ee11140708b32816700ac042811f1325026e02b8ffb0046349401580850002026c059907d04562ce433b9085052a1822059c09b00ae3fec6928c8b191200042e59131028602cc83b809b00ae3fec011802b010a000459c8b37132619e4222908503fa2cca059c0570002169c04d85cb0c1644c46448c8b1ff634940598143844e0a42059c057004600ac042846f1325026e6928e0700ae3fec011802b010a00047c582111672026c83e8d430d02194204dcd251ff63e2c10880230056021402b89010002169c0a1861b0b8a1c9c04d829921aa365a02bcffb1a4a000402b808b81fe04140ed405780ae02cc1498151011641dc7fd907d0d02008c01580851a4a0f1c5ce83e3000210446c3415180ae02cc11a8293264102ce045907700ae08147fd8d25005602142f48f8a8117015c7fd80230056021404582a1210a02cc83e8677023e26da059c05701160a4c04582352641022e69280011f16022c1ec907c811734947c5804b03ba00040e08057040a3fec011802b010a083484295d70fb61e4c11686212362102c20184070e6a371ca23906f01161d7405983850f0601c452081511ce108b69908d870492045c2a5420d8c361714218829b0cd60a8c3ee864f1aee22a202bcffb0046349401580850002381c07c805720fa083483b8681078e26dc5ce813908220f8a106c05720fa3fec7038205000208341199084841b083414a856e841b015c83e8ffb1a4a381c07c8205005602140008f8b12c20f6483b4057840a3fec02b9085028608d4106894b20ed083641c800082873fec70390850002349407c802b010a322c6448f8b0d3a41dc21f8621236215141fc85e480af015c7c58235052a4c8202bc5c50002186c2d38e0700ae0e2404d81e50b260c7475a8595217e4354374866a8137000441a8ffa80af3fec2e280010c36169c69280f9004600ac04283d50c0e15bc0f2831d0a8a102c20181430006243c455402380ae0b2c02b809b050e34940008e07042e026c02b827f1f82008c02b8d25041a08b483e420d853a015c04d8d251916322400085a7225a4dd47ad82210521008e692809b00ae0a747038455210a083483e8049004641dc1e3881f10c21e32011c29d00ae349404d8e0708aa4214106907d0002102c6e38023019d083602480010b4e2e3c1dc827f1f8202742b8907708461e3410686568ae302741dc80010816371cb2d878f0c3234f222ac0570512026a14ec2c300ad085e07d80f303b718c483b40cf9a4a381c0248001080641bcb32876280af026c69280011ff6015c0ed8217043a08ac7ad907d2976172c34686971b8e421483b85a1019e381c1498d86819f16cc33680490132108c06787a5104a17ec22a83b90c19085e0ed80570136085c70382a124a21a9c149856e842f076c02b866d1ff63494015808501f2085c84282c10fd21f943c8879d053a41f4b178958853b0124000869720ee108c3c680cf07860264479421781f20124336802b010a0004347868d20ee41f41e3878d0f261fac16041db81360a7410280571ff6026c0008e07042e41f40ed90850d4e08ce201895883b7085c11940579ff6026c692802b0002015c83e822b0ae2076c06082a10e2a421433b8b4f0b7e208c4cb45bf838e2b84503817309d24b320edc5711ff6349402b907d0456026c0008e0701f216fc842867712b2265c0ed8403027118267e0932104d652ec6e345bf852a4c8400094bb100515c604d8571053b0a4c14e837b04624c822b8cffb1a4a015c83e822b0056021470380f90c1242142df867712b20b043f487e510ae20dc3ec9077078e108c2b894988fb3100c000460980ae08cc04d456f9ff610fe000840b1b0d08ce14a82332641015e7fd809b1a4a322c64480010b96169c02b8205044e1824148c1f9209d015e04d85cb00ae0a442b795cd087e026a2b7cffb210a41dc33c80010b4e172c7038423042e2d34869860a887f08f414e837a852300044298217846a08f4148837a80af000421f80568137026c165809b0cda3e2c692802b010a00047fd8211042e41f42b790852bae1f643f282c1104703fc443456f9f16349404d8ffb042e41f4108866d00560214000868f20ee041495a884f1c0d085e108802b010a00043468697210a20b483b409b9f16349400082170ade026c83e82191046421442a8e0705063f0411f888783b6371a11fc26f047e3d6a42ac2190096525421087db20ee1e4c07d83c70f19208e1478d250432012c703877b20ee03ec1e38f030f19) (ReplayFast.packedGroup 6 0xc471835a81af0c1486789d1150a13b421e84f1090653ec1fb82b725921ae411640c193b625bc05a808d0302030421e90cf03120adc035830501ae3dc4730835927b20c3c21580e30cc61f2c67f8c9721d2062c4a140d7860a13b406b80e50d9208b647f85fa8303433c5548aab154a0c148fb87f71076473c15040c1811a02d429e90cf018227a44f3895713be278446c8895057e425c258811fa39227b2060d6bf09b6131c04690cf263e06240608979097225d44bf82b90bc103060b382b70182035c22180e502ba39e2072cabf02ae2b1206bc305156a2aec376887a81832aac55782f9154a1b2447f408d816a14f431b864108e24f34262832d011a1854ada90e3007e039405f408da79a02d4238832d0c6e13c426390cf011a2a0c0688641263e1cd40b392410d7203044ae9263144d03060ad864d105e1e2c3e381a3016e12e44dc89bd08aa1bb40c082f101ae0f1c13d8e76811b021454780b5010a4f34238832d0c6e13c426d84c9098e13049d18641219e53ec98f873507ea490435c808d018227b44ab86ed056e0be428940c182ce021418280c112fe12e44d286ed02ba39e424a83c3198903061828167010a0adc47f8aaf29da2aec4038443198102360c5808c816b02d408f80c0838326e45cf8ba909e62bf2060c0b50a7a03040e785690197131c40740c1816a1cec0e080cb0a7a433c2a7931f033a39841ac84c7099a1bac29680c10aca0a6c1f5843d0f962a0ca1280d1045a28945138a1f14522884382881325bd08b65af808b16c1032e05a80cb023f19a426f40cb810a2a3c05a81c1010a0544065896f010a276c0a88085045a047c533422d860a02148678e6106b24c7c06086470dd60a6c3e5822d284a193a116c30509de021436293bf0a2621cc15f9259156a246455441c1816a4f3431b9443039d02d629e831d047e2d8c0e0823f219e15b439580b5153e26e45dc8b9f07a22ea205ad0cf045a03444e8843d0ca2267c39580b7016a219c44b80cd261e55b4a224651952a27744b88a9702ae2a72116c72b045a14d49dd888523164bdc1ce815b079628921cec39d153915b651489bb177a2eec5d581571741070611f8a83047e11c44e88b6103822d7a11fc53d047e0c7622d945b0ad6131406481ce847f08fc867856d087a0c742fdc085155e27b456b897f15762b4c73a8305240e204218ed0cf010a08fc18e456da19e08fc4e880850bf619442b645fb810a18c402e8651155e27b456b897f158a2aec56985fb060a48fa328c085063b0c74318464f957e21ec552431d863a0332318cad115aa2b6455689eb12fa055c55c456d955e27b44bf91bb157508fe23889d1010a05445498631047d0236146930d011a00442b64631810a2a3c8cc89da8c1b031c6fc42a9a94e0aa21dac15d0769084639580850c1a08444eb460d868a5a5c106460989de1bb436586c919d5070638080d103821c04068822d02b60432303d6b1151117ee22091e48bd3138c91b815b1d6d16fe5368a610962297a2b8c18916bd15be18e8a828a972be40428a628a232614042896a8a0325bc270c085133d12e64d8808512e5124e17f8a1a88ab11544ae43cb92ba28ac50f8a212b1e0f2a21fc43f14491186b0090b488ab0bfc4dc443f85fe2ee2218d6811dbe0bbc7494421999a3b3c1128e9087b333446ad80f31bb50f562418500879f3bd44f543858a92567a073d38701cd0d9e31982bb016e3f9c2058d9286c705cc0c788da85470214542411f8e8202141ae80cb023e25ac15f808506ba0c140e780cb06ce4a7c3fb8a5f101a473c151411f86ba047a0a1c08502850c76395808512de18cc18e8a86818b0214062896e86c31924224874a863b1924224874b10ca219c92c918b22f21d9c6f784b90ef10b6604289e7010a2b4c8bd8a6685470c1415142a18d920a82151c5d900d6113c1e742a182ba118214ecb61045a056c5414291868a0bdc0ae82d90a2212ba11fc085151108ce0428a5a845b138436285350925089e0428a92842f021418286c52802579c1b04211810a1cac0a1969683b70c140428ad903b629aa106c08513b507f607e8103193d07760808d3283b705ccab941c1811628aa067d16d019d047608e8ca8831302145474151810a2a420a1c34514b5047e04289eb0196275a08ecd1719ed034615e8736819f14d49dd40b389de0c140b987b4813705cc1a283630fee473c0c4951681171b141af406f80de01a40368a3280df26fc037896480eb2aac03789e880af03ec4b7402b968a2822013c08514dd00060118d2500ae009c01582831f82000483e82d7050e04547c5823f1b8d000602b80010056009c0118989295100ae02b80231a4a00ac0428e07011641dc03a907d078e026c84284230cea033a04dc2891f1608643f34075811641dc6928e0700ea008c01580850136421421180b3136a26cc86995f88167022c83b8e0701364214211802300560214afa8b568137015c01380010b8a1c9c30d831d08b20474335408b80ae009c01182d71206015a013c02701e2008c0ec8ef680eb085c000402780ae022c143808b00ae008c01580851f16026c83b80d1210a009c7ad824520fa19d44c489b6804f3494102805701160a0c7c580d1210a52743ed8793013641dc0258fc1004600ac0428027016601d43c089b681a3022c14780568167))) (q (q (ReplayFast.packedGroup 6 0x13e40c4408b8116004c065876c81170234009876d09f24fc40e481cd08e6274404580d1057a0844562408b8d8a022c7618217053a2a82045c08b14ba0844536408d80261db427c93f1039a023456a80851779023600993f1039a07243b684f908e6274404780cb0119031655c8085175502d657f808514d5023e15e8ac2811b076c14e8bc0802714f4867808d09f24c8c2b2945b0ad2023ca1581cb06ee0cfc1b580b512b613e421e800300260314064c557031903164eb89ed13c2277c4f389eb0c921cac06394c9118a05ac44286eb0a0a584c39040b58a7a023427c8569011e0daca159323219e516c00183770026031405a896e818b14f404684f90ad2023c1b5942b2646433ca2d800306ee004c19f8557031a14f404684f90ad2023c1b5942b2646433ca2d800306ee004c0e58565087a2a140668a8700d62a4c52d864905763322047c53d011a13e42b481cf2db2023c060c20d1419023e05a8a83011e14f404684f90ad2073c8678f4b012a25bc542806b018a2a2417b83b4811f155c0bc808d09f2516c548808f0ade2a4a047cf4b011b14f48678557011a023c22d945b0ad6274426384db03960cfc107938d018203244f489fd1abe2952064c20f02f229a456a8aab12f605cc03593308183023c046853d08b615ac4e8820f067e137c3238557019205e406040cfa8b613143a340c193d603044f640c9867e038a060c72b019e4bda047c0c11432023c060895a811f0304047808d0a7a433c06489d1286a13c423881cb06ea0ddc19f836b016a1cec3b987750dfa1bec2ac8e311e463dbc75380ef01ca157c12f94a50ffe281c17e836681cb294451a8a3d13fe124c2ec860c81930304047808d041e059c06487410d8a1b8c0b08e8a81930cfc18886e3148e124c0b08e64818303944d580e5011a03048e0808f0a7a433c06489d1286a10f419f836b021614e439d87730eea4f3c37d86471c62053c578818f034e1ef43e094c9239e3cbc5e1410b8006433c0858953029e532c1d083ec8193039404680c12382023c867820f09c6047c3a080c91abe2c3208fc08f011a083c0ad80e501824704867833f02172f2c5e784f31641039604680c12382023c001853d219e153c072848313a250d4278847106ea0ddc19f836b0216047c39d943b0ee61dd437e86fb0ab238c47b78ea702ae01040a0876f117214b20abc25f294a1ffc3d58980823f50d41b5833f09de470486789c31382263c2a483a902e61cec3b9815905fe3a3c37591a50f6213fc418410b811a0394a1a836b067e0ddc1ba89d108e213c4060808f0a7a433c085811f0e761dcc3ba86fd0df615647188f6f1d4e157c12f94a50ffe2d3417f8366823f0234072943506d60cfc1bb837513a211c421e84f101824704047853d219e1cec3b987750dfa1bec2ac8e31029e3dbc75386470abe097ca5287ff016e068c3de87c12992203456f8e7515c1042e04680e5286a0dac19f837706ea274423884f10182023c29e90cf0e761dcc37e86fb05fe15647188ea709e2153c2af84bf016e097c6c9817505662d42072c08d01820cfc29e951f01c7083c1ba81670dc63bd206bc18f02e617a2064c15b0976056c32692e92d5613cc5e540c1811e02d62ab8178811f276c547808d067e02d4046808f018225bc54391c101ae296a060c08d016a023c277853d219e18c4060897912ea27144bf85d907521104376864902da1cac99293391076203444e850723da594c3c240c18182032455a8abb0dda0bfc43d40c98192299c06bc2ff1e2903262ec81570d7e29b2060c1cb241e15a2047c4ef219e2aa455689731546030455791c114be023c107943506d61cec3b9877505fe1b1c3758647096a1c22060d325113621a41b040b5811a433c9e6863708e2072c1b584c709e202d498e820f09020cfc1bb84ef018225ac4be897512fe05cc29a86c507521a8a060c20f067e030455c888315750306107833f06ea110c371816712760f3a05ac20f067e072c5568a5f011f14d4362817325c9023629e80b5011a116ca2d856b065a1314064408d811a02d486780c1010a039408581cf087a4a0c263808f12ba28945138a1f144227c408f83a9031e1cbc9b3408f8182021407281cf286a0344867815b0382030404280e5039e50d406880b5011a14f4867808f01ae47248fd83430fe24fdc57b408f810a023c0718b9c81cb030404280e51419047e04283ca81cb030427080c1103203040428003011a02d4072811f019a06040688085120e109a0c0c08516ae113c73a880b0bd6493a08fc0c1010a3d1a072c0d70181038e035808502b610fc8b440d78aae03aa060ca83011a02d429e90cf0182073c06b89e712ae27844eb88950366047c78340d78182073ca1a808d016a14f486780d712f214444bd84b912ea26940b983050bb20e1478386ed239225fa06bc10b087a073c06b8aab0f0e2adc534806b057e06cc66481a915ad035e94184c7060a035c8fd834301c60d943608ab481c70c145548a5f1546217c8fb40d785b20afc2fd91490b7d0306001808d016a433c06080d713d2279c45a895713be278415f85e1084e27b206bc0c113a210f42788003011a02d429e90cf01ae25e44bd88a3097225d42ec830507521c3c0b6842712fd035e060808d016a062486789d1150a10f4278853d060a035c3978f632b16) (ReplayFast.packedGroup 6 0x481203dc003070e0e2c0844015801a007400c80151212021403d445d8006117433084328acb102cb5f455d87e6187c20a455988fa04da0e0c1c124d51536b348ea28a970df40d181d08a9309941cf4531a58a556444c86b9239e450489444f3855e13cc27f451194e629d453e85e11501143e22484431739141e0428a588a07489480f90a90d02427a061c0c3200e404433890128187030c33d86752031030e061900889ff424433c867f214513ce33b8681213113b65fa94b489cb52cc62244e185ca3a5226fcd1906f2342226ed1dd08ea56dc35485f92705136e2418541017a566225cd641097235aa266c2731f4112f690290e11e5912ee8ee8f1e84970a1412544b981464c1a214c285050610a225bcea31e1209ec6b344b589d213944ef44b18d925a921d4c399075111f6070847c85a70bfc9c082d2892b17ccb0f44938df24e221b2cb2906c912464b7801b134d12064ed801b1429119e2ee8bca88c3473c41d96b288af3dfc67982211e3111565e991fd17a110fe33d8ff2869b0d3439244399936323c2468c1084130824674442d9ec2416c1108d2a88571cec8898338884f2c6c0838a6a88433bbc3408ef087eb0d8c4c843cb803603aa115cf8f0432425a10ec421043a331c1158e9a840f081c1e5966b10d90f3e6978d27091a3312103c3cb19d2081c67943cb9a1259ac79b436190d62a021a9d1ff26390b6e2bc82da843f1acc672421d8842087c10e8cd6865b1114228897485a7006c4f784e9003614cc2ae8841107627bc94284bd279e237c57942a1a846442ca10429d9d260b7c74a428d8c3619aa0dec5450ec1041e10791bf020e083c00d87d483470b249c8419382c25b3a0c1c08516ad05de44983ca82df513c77040e7869e039a069c2af06e60f2a061c66f2015006e06981590186021400d87b9107e454cb67899e81a70214506801b81a60564061801b06a626a4b3787b9107e454cb6789ad01d226aa00dc0d30f7221048e78159107620fc8a9801b018622f43b5925b262a083c35c8543238d006e06987b902b2006c41f915301865b3c4d6401b81a61ee441f9153018605bc0ac80e90dfe459c35c820f2d9e006c4d5416f81a61ee441f917901860a7406640d381a61cec92580cd01a659bc061828c823f120c7fa40d3823e461c066834b023e0674069833f0e6a0cdc9be88490f5e1eb486082db22463ad208fca1d023e286c9158a18823f22f450d819d018615542ab80d30fa6083c27a811f02de0d841658177119a006c2a088f5021a3b741848a0b079e0dd416941778e5602dc00d86b922c6064c44784e523521f149a081a3087a111c0a78439227628b200dc36109ea120c0ce85550a8223d443e91b928423dbc00d8177065a23b20b7c0c314a60a849a0883f22f2458c35c80b722721372086c4f506ce3afc3f640d392b6030e2a3855701860ebc37783f481875b640698557021a030c1d786ee8187034c0868085120e2424061816f10e22d640c886b90379030e069816f010a043427480c316c24eac0748b5910c62d7a086c10d01a705bc0e382d5069e0374930847501a505be1fa84e90a8e14cc2ab80850f7220fc4209153239e030c06680dd02b223440b7928528fa060c6e9805d034e068c92a82c50a1e02b4a3591ad02710fde2a287430996489a1fac54702190f3e1e583cf004609d4a508f5a87a34a8c82743cf919e008a0c6c1c7069e4cd40c69402879721d47fd406981e201a211ec0f3128107e611e81f8877b122c23343b5802641f217cc27905f1039604280e48197021406543afa602118204bc22b012d0ea627d83ae8743488c0264385841e152a1b3c6f50f9d0d96009918486c31644216435b8e621e221acc0132689020e7bc8082865b1334394431d855e24fa17ec73f08ad0be64a688788453081411442f18a7638c216cc0131ff50a864b1844d088e28c49e08a3882770feca7d40d3871204ec069429d823e46444d7428d9436047c4ad41bd8a8a190423a8491248e14ac1468731017a17dc96381bd26a507061a281c0835b06b45ad429194da0214580425f881e449211fd451243222b490a422da4324bbca2842179b02366c976421188ea1a9435385ed26e5076e6c7827b1e4d073657d808514c907063f984b721de462c282850329d506ce5e0808515b106b60428a8a8353393c800848d2035064e2989156831b14742648664830f064c47c416d810a05b20c0c1ad0779047e29c811e82eb0ddc786416d80262a2a0b5c0251e11056e1a889130cbe3de20abd01d1e363f3208fd37d107e454c8bc85d6821736e47f6827920c1039615c82b712f1038e4e8820e80db01a4477806d13bd032e17b89da811f053c25294ec80d301a4477408d8fee5462045ce2323ae3c32009c08b00264fc40e6810d13b6022e009876d09f2136c9f881c9039a11cc4e8808b011e0234042853702b62bf485a91a4811b1db427c84c727e207240e68a9f14d20a444078ad68117004c3b684f927e207240e6847313a2022c15e80852c020d8c572408b802611cc4e8816701161db426d84c727e207240e690cf1506203c04680cb22f62b12065c6c902e615341829559155e53b4a008186811b0c142a58a6d02ba1b2447f86091d160abc15c86470ea61a94533408b8026022c046408f857a2b02046c76d09f24fc40e68b5f0eda)) (q (ReplayFast.packedGroup 6 0x11d406e872703c206741aa80ab0d811c9e01e80370271174e2e985928cb3021400d8bb48c63477420a404583c2007c35d8045082d136e6d58d5105ce3742234ce551fba0b9c81043d7a2de491206dc54107ae11a41f880db0cb21544318861509b6570a390d0b70d9e55ea38ac9d100261b64b5a94708d974c1c6178f1d0a8235ca253c4a70d951c3e092818a8da33924368826d2ae241aa1cac3951aae2002384cc8b22411c1e2e5920a8daf515436b4705995e37246bf85e31b991bee867860e8ddf041c54746e992de041c4d3402b80de00aa36bc545238d1b2e2e1820e8c1343cca2588510c1117eea5285fa8b8739242e182791cda41ac24690808c4f3bcc74b82771d950b567b7946685a7189c2c9416385aa059c3a288f502c6052416986d30dea1cf435b42d39c4e0842074c0e905a515260b984ef0dda43bc8c5920125a24bdc2118c7c8007000c2a444db8006136a1cfc003073d06f600181bc81cf000c073435380060d4a086c0030219084600182108d8f000ca20402d800600b2360c0030ef9057e001815e8107000c04141ff800607fa35fc0030fd91aee0018aee8d67000c8e646a38006443a34ec0032a490fb600183ec80fb000c03e468380061c1a31ec0030c7919a600191e88ca7000c3294665800651e2331c003222517f600185fc8cbf000c399465180061b5a327c00323fd18c600190de8c4b000c312461f800642ea2c9c0030b25007e001801e85a71f340758a8a81d303a416986128c2b000c23a854109065742309d22b1435183616a815386e6054a0edd4332bf609c40ed42d381d21c049f682d3152103a65cb80e90f9a2e2a074ca1d01d22a4a0c6c0030319177e68e86751a3d15f6a818a330bba2822233c46717be177c5e444678bb6119a216c57d2b8d10ae001842a844710b43068223044a3462306d2651e99182611c950c82ab3d4c0aa8ff28bf7528c35045f982c6059c02192c88bef135426492a68be7485c142920485f7374c17a82fb141917ae89b8b9b174a11045d9455ba182448a14ec5eb0ab60a722f5ce131c2a0b7470545e98d0629ba2f0c5af2a8d175e0d883408bab075477581d502dd157663c8c4505ba31b222bcf5f05d6428210ac21517d9115600984548553315462e8c028363054c36f82a9127a16bca178c972c3613d431085410362085c20881c32c863124208840b0ede1572154c45705521754794883306420c8c18f8c2f189a44822eac45702a6085c17ec31f1e510aa622b815304c2085c20884010816104c2ea803b185e059c8d5876f02c6130c26284c702920c6c17e915f070221dc21a82a88bab098410b968d041e22c41348f671eba1234719445782a61b7c8ee93a9270a555c22b820f116216fc13584259ba210946e445bf9f9e390c2468fc48b7b312c62f826b17ed054e0a982c32895054e36f81532c363ca4672883282eb3d9c1378dd082a71b7c2a0815302ea54ec22b864523ba18842de417582a61504aab85bf0baa12641bb8eeb02ea0bac75145d5ab960f54322862109c916feaab8153064a16f61bb967e8b3f37342c8cf6104de3f2222bc5411c5650bc25441538822150436f8153285e12a401d8f23059202fa0a9c4110a820ddcae486df29a230c4001803b01aa3dbc0a9421584d630d2104c45711420854104458f97de30cc13a8c468b1b0b9c774423f8b1a350411f848d1a7d1636136827312650be62c6858f05be0be471b458f9b1a360a2c6c94704da09cc16f8d908b17391c13c8d448b1332bc13c8d088a1b25142bd82df0a1912162428589204a0b9c82f4589890a0bb416f903e8af73f5c6d3826b1f4d117622e8e868adf09cc13c85bd1f4115b616f8da68a1b251c72044859d0a396c1708e6288fb5884743831f08bb0b7c82044339ada3f5c13a8da688533b9c174850c876715b44a1438b9cba538c77343899ada38cc16f88a6870f0dd4b20434f86e63ca218ecf35063a3b444148db705ca35ba152c013234108fe7cd8d8883cf09bc7a641e3a16e474446e41b99d463b841728f0c82132114aff40d5821203544834157916e205a084c08511a50356888833f02ae44440dc8369021207840f180d511f9055e0f0911103720da408481e304ae162c2be81e70c02055a0dcc10903c2078c0dc823f0b3e079e492858f0afa1b840f38920847f07940f081e311fa0a9410b8111040d079e0f281e10d8e40847e782691ecd06e6084858b0afa055e32281e503c22494066863302ad0426888858b03c215f40f38373124a0b2c32280cd0c66410483082dd1ec901ee24f8416803b146ca0740199fda3ecc1369060801b0974b10825480072354001801b11e2000c0dc800c8007000c48b4015847e0ddc25b400d802a248a001c00308b623dc219838905360a3c009800d003202fc9994015802a000c22f8591001a007423e8388802b005422e800d003202fc001838b090a01ec076834f27664bc42eb85d529f616242c6857b0c8a04241ba92ea80f7003400c80bf0af601ec1d98387058615ba1d9c07b08ba16242c6857b0c8a0d2419f8735076501ee22e800d003202fc001855107161624242857b069210a42eb85bf0c8a0cfc39a854506fe01ec30945d7801a15ec0fb45bf801a006405f810900260744b20456f83ea04242b6c3771ac50e1e006857b03ee250a084d2170852) (q (ReplayFast.packedGroup 6 0x329c357826b19ea08f6192829f0a5901e617c81410e02042c1799455040a1c2c01b802123ba4abc52085b70a32194ca6882ff075218041fc825d0c520b7c03c8d2919fa34346858ca7071e09ac688829519e901e616f866d02fe01e47ea82ad1fa501e6336873f04d603fc3478293277226940b08079206240d46f983c3047901e61568079078e40ba39fcda5055a368a347cfa5055a3e8a314d4550e1600dc08582f3028229048ee82ff0752180412e83f90cda1c0410292af0d4e0a5422e84950c260ab471e826b1a91184e65d826b1941125671f826b1a9511767268cbd055a392a17fc2f90a3216dc52091dd0ca6063422e810a812f40e468790331fae40f404b8df485f305040c6810b05e61c2c01b92af28aa29040f0875305f243ec286862909290be63aa874f0ea6063408592af148243ec179850d05f20c942968c6705be303a17ccc6505be30320a0c10b0d721a3c0a0834122be004c17c82ff2a96184c50a456d8ada3532347c10b067e0eba17cc01317262e1c54786ff143106360c6862d02164abc52085b721f60be20c6c31f02164abc520868f04f20632347c2f321d506366d582df1aa1042e3a092af0e1600dca2a818d021608c4124873f23ba405c34790048e834abc385803728aa063408582310492342439fc73f0b1234b239fd1dd0e7e373c07f8f93214e4cdc847473f84f237346e482790d7f178c6bf46ab98b2316c296468f8bc63dd22c5cd8f04da373a28ec10b06ea4abc0c684979ace3c2413c8ed482174abc0c6810a892b125432844178b16398a14fca4123ba0ea4385803728aa1a3c14f418d948247741d4893d0ea6105c3858037255e147434784970d5e1aac37195a70976130c32c8013272e0d041ba86bf031a3fb46dc90550796040c4b746bf83a203a468c905320aa0f0c5b546aba8aa1c2c01b8a4123ba0ea43a984170a3a1a3c24b86af127a16dc32986ad0d560d020fed21f03f91aae300837529ce1c9426186590d4e0a5494d468f8ea60d041b58a4123ba0ea428d87530e1600dca2a8541080e4a84371833d0c02539c14a86a68a3b29048ee83a90e1600dca2a829f0a390ea63a983a90dbe38acb0d429f8ea6150420386e30682180418494e70d4e0a7c1c0451da55e1d4c20b8a4106821c2c01b84970dbe1abc2db91dd0ca624f4a2a851d0d1e1afc19e468f86820d743368319070208c412486a7053618ac6ef81771e0e4d0c759451d86821a3c32c874109860c6425d8f10882f477495794550a3a14a419086ab0ea60c9424b86df082e1a3c23a873f06821d0635f954d07011cfe00994268d7f0da494d41438522050c57246ab8e16147429486aa85a7171416943a98ea6552464b439b848e3aba0e0c3a903820e6c35f473d83aa3a82399c01303b11cc639882eb05ba31a2398cc4105c230da172cc7505ca30e2299c18f0a66435a0b7c16f1dd51cbe39786790cfe42b2397d09d0ce719cc84f46778cee1cbc7f38fd705be393a397c72f0e620b7c728866f1c991cc67f2866f1fd11cbe7ec866f1fa919de33b86730cfa39f481d82df20b119de82e872f05be39ec33b8e828e5f40e433b903c8e53004c240472786161c7a38cd0290615077638c84990dc503f607e80f7194906b607d81ac820b34e408281dc8e471d4c0ab46d39e4e390c1778fce886310c4a678e208d83296402b8a708d17593462182e51935138677484e11dad1a166368c4505ca327232cc4072285194e35896428c931f4472a44459862173a0abc1571e82111482145eb9ebe39e4171903688973d7c85082ef1cf111161778e5e8757193cb1442f785ee2e9422489b485ef114422289b2841b46fc1d541e38bd6021422541c18da646d20d7c15110a200940c3c31f0a99060660a8bff05c6306a0b6cc1718020b8c60e4151858a009418f865d0a9904267d7905704e636c2072c2c5061902ce7d482e51f9d023e3f987f521de462c8bc91831ad1015e02b8085151205b404281e313b5015e0b6805706ba061a02bc151041a19641a1808500ae023c91e8a8e811f015c10682f7038205cc27480850c9221c404787230199015e10682f7038205cc274808506ba004c0c0805712fe042448580cd26122aba02bc659068605cc04280d50ca6039434280b30fe61fec87791a9282a592c2828057035d1966274817305ee4c2a324c08503822b5a2fbc0851555156e2ee868a89e718fc3cb935087ef5a8438f41ada43e34e40798d988197032c54140dfa036403433d9014815702ac00d81ac81571ca406680ab0c8e037c4658a86835b151c0d640ab8e52151c05580cd07ee0d043199085210612d62d9911487ef1b3405585470cb22a421f5c2c503e90e760ce875322460cea0dfc90f29764712055c5470a8a03742798609058a004c0ce8355037e133ca7d83eb0156078436084c9287a06644648727087a477403e85f70e52033439a83f707960e7415c84b51caa279455e44f38a8a037427944ff833a0d54a0644f38e6a06741aa875d0ab60cda25ac3cb096a21243fe872f09e61a144ef44f3879620f442492590ffa53fc32484fe873b13cc54d8a97152a0e749a3938e8e5f1a144f044ff8d0a27b2225c44b15661104553444b8896111455144b5896a158211fc23f035113ce39b801b1759030e06184f30cfa13fa394c2cd0e5106b636681ac8e53) (ReplayFast.packedGroup 6 0x5502068cb4108b22d2a067c32d12ed016e26784cb0912016a064c88d1c01031e9af95fc818b1fe469b40c18eee1dd4263851b0ad102d6a2a855f0955026e0f881f300120b6a047c5af0822194a046d1df28961a82041c2130f65000e0f2800280eb109c05a406f807a18d2036c467168d01ae0bb8eea80d30ecc90b40678596056a030c39b1f3d009e0f282d2801f0cfc306400b858a020a003c00f0016001c29e932308e2004c0308027137225ec23b80e300d227444c687f101ae0d0c0378b111331009e030800712de11c400380610016003c013806725f6038c4cf406780c2001c1b289ac80c314f49588365001e2d840058067004e018429e92b1001e11c40098a830a72063c97d8b59120e036c5ab806b0d724514442888f0a921f149088b5480d7063c29c8013225246d40a78b55034e15243de40678a7a4ac4007932300ce03449de8ae480cf14f4958800f06ca2d84030853d2562009c007800b0d9a4bec52e4061a646003c29e92b116bd009e0078007272e14f49918061004e274c9588bbe80c3001c9cb853d06ca275495881b2804f003c00593970a7a4c8c013806125622a8459f8539060e019c5808ae327962e8c25080d080cf0c1c55084ef0a7a46941b1814f01a244ec27883cd17450186013800f0016001c9cb8471137a25fc4ce80e300d20c1c1fa4027801e002c003939708e2004c01389bd12fe038c03482d10d8a12b44c84027a72e14f49588b63001f4e5c11393230312002c18286ed001e468c119400f8d9a0214003896e8017030400387cd12b5001e00395b10992470c007400780c211c44e88007004e433c007806901e20b1c049806d001634a2013d0e3098a18da005c00b004d0186867800708e2004c07880f507de0142013c00f26460d949cb806900c2110c0358067166228140138b4880c30d9403480c500c22cca005c00f26460d94034800b08860314030809b00ea0342030d397010a089c03089e08017003c9918365272e01a4035806700160214113802713bd002e033809b01a2002c50f4075818a28845d4800b860e2a32003c00f00d203c42388013000e4d64005811900ea433c0789359011a01b6078829f010a01b2046ccab0c0a338c14182751a0101d6879945d0831002e16380f1000e4d6423880130b42433c993400788e2004c04682c700ea003c0db81bb011e031c005801301e2001c04682c7019218e431f853d0a9e4f9c200866880eb00f403a40c992924ec479640c7801602342c08575058e086a04dca9708862a52047c00f01e2001c141829305364c8c034808d011e04449d8830f04a9023e991800f00d211c400986a70e320ebc7ef8dad0206411a03ac0370b4101a60e593cc80cf17dc5cf400f819e003c9cb83650191003e033800f14b5019e078853d08e2004c9e6847705962744033939305e612ac049879b0566403c26f844300d1003e541800f272e4c8c5498347151d019e007806703062a1a033c067264611c40718a8714224bec5ba4067a72e2de2007c36516ee003c033406b955a02145d040678a7a0d9423b8b6c801f0d945798365002611c450d80c708860ee4078806b1a52003ca428dfc80b7016c00f4061a64601840c48027804e466415886ed09de0c04366808523f2144c3fb86b9239e25bc30393c480c31cac042932306ca08cc1a28173020a0c043e488e711d247e415891a3095e467c3fa808f01361bcc0a78505032a065c8bc806100ce01d489d87490f062b043178572820b0d140428a7d0a6204120fecd732761023617f853d26460d9404692b103f9023615e82ff264611c41b280130752038c4238315071e3d0c22e81e9029e29f44ec8a7f14e225b4230808c88bb004c49c94cb0dc50ea617f932306ca004c24581670dc60c4449c42bd85fe4c8c2388365002627440b386e3057a05847168e6f03d212c20fec013165207f21c7c01306c244cc2da90fd2abd0d8600989392046059c0a4942c83fb1b8c0b381fc80d301a44ef42ff88e20ab687988512896106214fc8bb117d08f661d8c8504ee314a0fec315127106b66588ecd1bba03e466a4105810a29f44ec830506c229da07ec1051a5203f40fe8cb2820b06b4082418d9a42340413b8ce28217006c53840978c3202741314079948216dc3859455255e477401b818d02820be42598079071e22043578097053e042c6618be3047a184a14fc701040a393c1d4866d0c021172085ca4128aa063417c838f254222042c3810b05e61c2c01b92af053e325c28680cd08fa097414a8676853f0504a2a86010cda025c380818d040a4774520829f1ce60ab473d429f82825154300866d012e0be41c788810d5e01e42db84b30e0208148ee92af14820a7c1568c091a9209ac11e8e3c853f025c17c838f11021abc03c85b709664abc5208495181608f204bc2f9071e22042c392a1028206340859455040a47749578a4105be0bfc0bf8519012e325c2b6857b206603fc486847d2071025ea2a870b006e042c17981410c0209743368a4123ba063417c838f2542220416f82ff0a321abc03c8701040a4abc2db873f04d61a3c19282950526025c14f89550699146638082051fae3f4c1d4866d0c020ab47ea42ff85f20e3c950870b006e0bfc67e438f828247745208e2a85ff01e42db82f9096606343858037255e4a844408d0f17ce))))) (q (q (q (ReplayFast.packedGroup 6 0x66c014819301da18fcb4a82832da5064e163802901da16dc04d90c50325066e0038029059a0b2c95541979bfe379465a85e31bf5064e816908705ce39c20c6c1e504ce0eaa0acd07d20de3e2c2f18d2482a33d847ae8f190bc633a2085d40d05020cea07bc62128b103b601482c703e654ac16582c70bd100be198968680530b2c16382fb01da004c16582c7005205640c6810b166d00a616582cd01da06bc0dd82c70052191c348828505120a3c34a86610d2600bc0f48151032603dc0d590f31d5e214438241939ebe08ac7578d2882a338246f18deb04e6214469d402f80262cdc56e81b5166500a60d780ed00260b2c163819b005e00a40f48b3716762cfc8a78b34805300a416582cd035500be0a8802f0d721b0a017c2c705960b3407681af0052066c10c819303d2004c16682cb03aa1cf40cb8753005d064e59a81bb0326004c3168641166e1c8459e419380262cdc297869f0bfe2cc442d883f22a6064c5384219833600a416582cd01da06bc0dd8013058e10f40ea8ea303d22cdc59a89f90d8108567b08f19043233a20cdc2cb033621c41a0419b80520b2c16680ed035e004c16382150436089c0ea86410335089e0098f4d03d22cdc59d8b3f24562cf210dc01306820754132831f053a13849838753096d085616582c7061906de9ad833c805306dc0144213a0820b9c74341d79f52390c1738fce836f0b1c16581b6837705e44de41b7a8aa5a84393830c80530b1c428944b1d5e43ccb508013059a0b2c014827f03ae3b947718eab0bc633420d7d26702a100be6b18d531d3a3a7c74c828304fe37540178e8c83573a8c00981d4832f004c1a081d50e6a305c32086cb035e3a72076c15901da0bd40c6c1e91e9a0b2c163830a82b30b1c0a885450c11054616583408277004c0a840ed810a004c1638a79010a0b34163896d058e0b2c09d815905f603b4a8c918f010a06342b084e913b106362238a7482b30b1c02b85068277021416682cb058e04ea0aac179133904ee00996d30d810476009834102760752084c179137a02144bf409786ee0d02014cf49021225140149027023900a60608155128a3d2401483c5031a025c1398dd91ed220241178795218a38e41438de701e60124378815900e5025e6bd8d85045e51548628db71a8a165c1438801051234d420f80971b69063606085e302ab3d240aa827323ba3eb20aacf4923ba36ba060c9451e9236cc81391dd023a41441e285990182417ca2a822f1efa1c341f440c1a3ba41442cc86b90182431404d848481830f14102822f1efa17046eb85e70d920e52036c06d018100ae05690cf000e0bcc00980bd006600ec0c69329041e12ac307802b02aa29ec3088dc12a060332060d0cf0a7a06ac0dd8013018248142af87df0956107404d8768818314f40d581bb00260db41bc80c1286a15a414284ab098e485c3b990f3047101b629e81bb00da0de4a8f406d842606ac0368473002619749eb406d842611cc86780070356065c0dd82f322ee004c2a98f2d06920dfc39d915f2a620a542b184bf0dd6083c1f784ab031a183cac0802b11de05545a1806d245e15f20d5c1bb0026001c0db8379035616cc41c82138be25afa0dbc00704260d6429e80130ad215ac263840b036e16cc1a8877704960dfa109c007037645dc2d781ab286a53e49f541ab83560dbc21691150d8d06ee8af86fd037645dc00390cf2ad2131c2b287cd00260d44a7c837b085a0b0c1f680930b5e16cc1e8802b0c0a0a1486841bb8026084c1a8837b037607842db83ec8427004c1a8837b042606eea9882850375084e06a87cd22be131c26991770026433c1a883ed06f616e42d682c301260f441f2802b1a4906ee0099694836f191488a87390ee106ce463955e832f004c29f953482f305e4009896f0922260c299895a832b260c02b899e82f3004c3b2815182f225da05ac4f900260c241bc9205016a43cc86284a681af120c0a8820f004a06dc5ae81b701ae04a439981b729a630bc0a88197090600943ef8c7b17d2247c64183c5145d035e0d98483004a1f7c2908517082a06dc2418489025a51240cb81b7007a06cc0a88483032a438406b41b7804a120c3ef81b30a42145c20e41b3aaae06cc49a8197123e054424181948367065caab893d18ee30441768c9a82a332240a881b3127a120c01287df087106ceaab81518a42145c24180250fbe1074617803d090600943ef81510e1632320a8c1b3002621440a88377196d06ce01e8483004a1f7c38583dc832f065c1208850832f090424180250fbe148428b944b0839020e0258082804b47740124169800e0332012c1e10906122426584c1032e11bc23581b3007a4e149578851270616b41f283b1204e007c0b480a3189606dc10781d9004906de646826d055106ce0cb846d03c2148424384cb0a2e130420e93df289600dc1f296a10bfa18ec9d485bc832f132c26083e1295a0f7a0cac20f144602144f1418181fe4cda012c025270a0652012cc15184230bc1a0818117fe0c7c177802518561d4c61341958cba0094613418986ea24b20c1c58f042a09bc1348bf082ef38ec1378e2c82e7512c03c936e82b70de41ba93328233310c622852c820b0bf4a2341039272052481140e3a7be18c206dc0e9041e1bbc5648bd906be2922067c0cf065a112455940d7804a) (ReplayFast.packedGroup 6 0x4c14f829d002e446c8919666853f004c2dd89870f9a004c01f90e12d290a76009898685231b8c1b04287a70a3bec93d4279848a2e4213bc5790b02182a139c49f0936508c0dc426584ca19fc21f4265a0e219f47f8424b89a20f92106c167236a0b520f7d29f0fbd07b68408f5904ee3fe20e6c03727bd066613281991c420b7c76f419985c20bb4709417982f2386c7068cb90bc638620bcc27302f20b9c758824b19b505e66678ea90bc63b6209dc13b02f21c844ea40c18996121c2e9405780ae03040f741438026074c0cc820d11a1015e00980c103da015c0e68a6905220e140a195bd2325083626485f883fb035c0fe41ed83da2a7a060c08501d60834060415d9e0202140ae42739e0a0b9c76d42659dae163470a419580260a0cb69819507b202dc065424b8bc63bf20aec05713ae05741c240e9a30e03a2124cc3f063e13b211fc12902d5089e009831f044d08e635280cc846b120cafb422b8aba3264622831f27c9089e0e9816e843b052418b95050ee507b6009873703da2a820fbc55503ed084e0cc800283ef004c0ea8c2d182e0bac60f41efa6022a0a0f6d14f1535077611a870682c712140b1827903de3f4204bc0972621058e0b187ee83031cc40c04189958202145d7418185ca318a0a8c2af243206042c58dc700f247746e8818902a237240fb85ad063e37346d582e11b720e6c11886bf195d0606157827904d6420c7e68079215e0604020831f0425060613c908323ba423c1578079215e09ac7e681f703e216b418f90a720820b84830839b046234b40c08f9282a301040a84189a18a054618f84da819f033c04282f681df0ae417b4015802a0d0204bc1ed071100560ee809b01de025c1ba8c510716025c077809b030606240ee8375002a028c1938325185e4c1c095812302ce157479f849f0a82047c24c821d22be54c4388829502a209dc16e9060843b0334397862309264d720f6c27504ee36cc16e843283bb026c077809706820dd418f8c731286447421441898682062404d80ef012e0c7c7174189812e0d041ba90ea8307026c1a0837505fa0d041ba809b01de025c7928c7305d63b9a04dc0ef012e01e48ee834106ea06240c181dd041e07b410e809b04f20c7c24241ed812e03bc1a08189030607741ba80792c421c7c0f6421d847e0c7c0f78689082d07be0f782ed05be3f6a0f7ce5305c239120f6c1070ade42ba0eec18903064774077834104720dac1ba809700f215040e0841d0952131c1f883f3220658843b985750cd603342b792152cc6429a0c4c34106d6477404b807901de035442893830aea15dc2bc85ad0d46062406681070a82070434391c5098e04ac98e866b0185041e10784550d9e1b240838ad48383150425d4189a7060d04428809700f216b41ba80ef032607040c490ae8383197414a812304b9064e85880cc831301e4810826d1f9d060e04b80ef0306162c6cf418386820dd404b8079063e37446dc82e11b55058e0b18da905be36da0b1c2ed05ce36820a6c14d073d055612491de813709ac13c809a81df0d04073c3750361031e296811905de3042060c01315f62bf452e90dd0709026e7e5809b1c82440c2bc90c52c423f1c06380c105c233947d340c7a3ba3f0c1cd80c719f5026e8ee8fc305da0b9c7d88fa7073633ec04d80c7849208c47e385e31ed901660bc897e80ab326463082771889004600887530eaa209c0b386d9061d004606a81dd03da1c5c1a08309002222240b382d5093e11bc7cb81c0802307b41a083090e2e0dcc179851d06ea0774009801100b2059c7b78f230906127424f9307295e031c8638054818f06748ed83d5018d01662a38059027e04dc23780d90a12431c0b3848300a90166617911b02ce3dbc0a2849f00ab11140c9401183da0d041ba80d50022446c0b1801680230d041b481ed0e264e74184871706e60bcc28e837500221ffc8e981550c5601647b7805480b307b41a0871706e60bcc28e837506d2155425c893d03120c94193829b0cb21a9a02ac1550c5624b414d80a7272a03ba008c34106d207b4389939d06121c5c1b982f30a3a0dd40ee80d503de08740738059002201542ac822a80b30164a5285fb218e1a9c49e84d908ea060c149822a843b0014a5286a708ea05543158293125907be0f683410e2e0dcc179851d06ea0872041ced51e123c1c759808319b907b6187824b01da0bcc28e86e306ea0d74336848309164d7489981dd01aa3dbc79182650076446c9838145029203c4279861508ea1b849ad86ad044e07b43e184d90d4a1aa41db829b07a649a20f6cc17183230940f781e903da0b04231839684cb092c07682f30a3a0dd4abc806a849755241798c9704960c3c1ba83730a3a5902125d11b002e4fcc01d876f2a92325c371849d09064d7489980d505e629041a0837506e647141a08c971ad630a4193891b00ca365c2d48233819a01ac784867d1e0d08ae3158154831306241534227828e4fcc19e41898caa196c06a87530b5e389c42e86af03120d0401d83690ede0cf20c4d55701da062488f421b81da0b5a10cd0cf252a116c4e8934e80bf063c32690db00bd05d60ba8fce842b078c06641bb8a1e2e9c2278b98836b3afc2c941afa1a21dcc30d864e8357197c30f875e833707a410a41939dfe3c1c66e85e31d6503b600382cb059a)) (q (ReplayFast.packedGroup 6 0x6c407484d904060edc09e83d304522caa09ec013265a2c9c5378a090dfe2d4a09bc48323d6431c9b54117812a0c641c0801303a1042e0329557012a1b8c0824097864e0354a7c81b1063218fc0d7409580ca0254aab8375063e00440dc4095812a12ac04b80cb80ca01e42ce93de812b0c7c032944b0129025e18f809586ea1532032c0cb00ca01e41c3806500f2032c04a80d5067e0c7c18c83250492025c1c08167002a120c1b3849d09ea1b6c75f815e81970d2404a80cb012a0c9419f80d50026042c1c08015022e16a42f685ff026e14542aa851f03a204ac20d836703fd04de04a833f02160e0400a8325022e16a403c80d5021a059c0414117864e004c93d86a10d52074414d83fb0812155432581c4821701e41ba8011030d02560328141045a01940a0831f012a0dd4008854c812b028c0328141067e0c6418f8381002a4e6404a80bd024604ac35280e9052a57ac9968b2a812b4c1c6284065863e003404a80a70536042c032811306ea4c1c7144065826e045c3528064826f4c1c2184095801a0c7c04a810b870e0c7204ac00d063e026c0518095064e0c9401d8c2f260e3dbc0b38541236a042c1ba8091027a246c20295548123094c048410b801a0bf204ac00d063e0cfc085809506ea005418e80a324f64c1a04ac00d0129042e006831f013738a41ba8430801b032c054800d02aa0dcc08581370536026a09bc33f0d42064c083859d11c1026e054800d06ea0dcc09b8f39013504de08580a9001a4774a1484aa821702a4006837506e605541cd82f3064e0c9486283bf0956026c085829b026e04f448d84c30381042e35082328137197424b400d81520cfc18f831902160e0404d814302c6588486286a10d520a6c0068013119243040e8400d82620a540064143850e1972085c0a9063e0ddc0cc80a905864312065c0a90196042c1b983f6821702a406580f7063e042c38f962102c5042e18f80a9019601848ee815506ea0c240f981f1218a15d4002820302f103de4288efb1f75032e054831f064e0c941a781570d0a1a2c116816704be479a054c31901260c9c05480f701960c7c187819881ef555c920834081970d0405483270632035400992410b660fb405ac1d301560762054c31f02ae0c641a081430371025618f81b8812726a4020408398a2551c419406d98d6310c1718c10808301040368095068101b60208013079601b404182f309022a241e580131516138c00990b71082473c3db81848107059c03680410796032c733406d80821ca41e588428083004c0e9804102ce05747114041812601b4020808280db01b4041c4a5068101b600981d309ea09cca3883408083004c0e988c900820524770870b2aae1c04786827905c23bac0368231048e020a049c01303a60d0427a86d90a8651c4a1190f3037101be2ab917701d501b60208cf0805701bc27c802b0eda54048ae806d07f200240e78013012643ec27f40938012004c023819d0b8e5844085406d8e6a0a92023d4fb039d00ae205950080130024a6a8009286a004c1a4831106f9007e29e856a8013004c004855f0126511c00380a90012007c38a82c30df60abc27892b90906153c015874d0cb214ec20184a3028e433c3e68ea71ede157c0e5801302f6173c42c800909e2001c00f8715219e01b4a2d8557019a03ac288401f8012157c00f80130126011c054c0090abe0a74049c0090f9a0692015c00929ea14ec00989d10056100c866402b8012001c3e6942d002e44a40a384f10a76157c009854f07aa261a004c02b001101be009853f29b900ae00f81f30956004c1619390801300241bc802b06c1011e07b8644805700241bc8167003e004c015853d00de102c96b804680df0024037853d104d01be867800706f2007c06a881b0dce1b8c359858109f20b0c88b402ba19e00241bc8167003e004c01580478dca1ac40d9402b80120b0c0038009003e004c1bc853d09f200ac1b882770dce53743a696c702ce1f34049853d25ae004c00f800700120de427c802b04ee1b9ca6e8403008e1d341fc8b8f01aa153c141806f00b614b419781b280df007c373874d0026153c0548c890cb100ae06a834d0e4a165437c81aa8013004ca2380090056059c00f80130aca13e437286b12ccd002601581cb003e1f34009854f047a12f49028005001214f410c90cf104e1b9c37185810dea13e4b15402b8396007c3e680d5002601bc25e920503da1d6c0028033007e14f494a948b00564b5c02889c68057004c796856304ce1f340099205219e001c25e8009000a08f40e5854f06920dec255802b0d6605ec2e4871c80df007c003853d00264c8431091c70c89007e00f855f02ce01b400380cd00de004c00f85b70b661d6c2d691dd0abe15dc2ba87cd041e052c94a90cf0cd60fbc05a414b803e157c107806d000e033403780130b6e16cc3ad85ad23ba15dc2ba87cd0b86409c94a90cf0cd602d685889c7079e0ef436786c903f501be00f85b70b6616b42bc857701aa1a8c38f8851016a535200fc54f003e16bc2d3853d00de0a7c14884f909ce45ac96b96110aca052c1fc92f302b50a4600f85af2b2e190c148801f0b5e565c188429f803e16bcacb94d506220d82037c01f0b5e565c00981672055007e3e68013130e013414f96950146005c06a801f0b5215e4037429f8f9a) (ReplayFast.packedGroup 6 0xd4041911d0ede06da034c02900c20064007938501ce0242030c00d01ca0064014800d255e214416784dd030605aa014c00d0052026c032402980320034007821700f601e48ee955728961674034820f036222c42df817304d6041c6e840198022003406a801900c2022c1bb836b06ea0cfc10b807b00ca01e40d891dd2aae16cc316869d0b3a083c014813a81171ccc03040698b3a12aa030c019001a59fc00c8061001a0d045b9816b23ba5a8410d87532aae090438f8f9501162e140c44061801a0cfc5b9816b2cfe0dcca2582d10361009e39a92408033006400b911b004e006400b911b06ee0dd419f8035255e4e1434380f7020e03a201ac06d10663144209808e804f00340b5938528ea0dcc0484019801a004c0ec838300324e140b54019a8ea02cc2a640118032009c01a8011012a0184036812506821c3c11581a10e6a02949d785450d9604641748c1080c300640138061024a048c04840618032009c01a801100d20d04030875303ed01a600c8035002201a204ac019004e00d4008800d18f23ecc7a6827104d241847f6812500c201a688f883280c30d043a886ca8033009c008800d204e4e1400c94ad001a0254034806104da3f22034c027270a409c9578035002201a48754095804e4e1481392af01d20b8401a904100d30d04191924080c3009c9c29027255e03a417682e1270615dc2ba8035001a0354136867d1c863ea41a083230a1618f40664027812a009c0088db91af20ba416e8d511b56052496540358022009c00680d5006a2fe46dc80611af201a417582dd1ba246243a983212862178408681b080c3025401ac033006a4abc813938500c203a407793b11e46238419f810681df00d49c2800d024605aa074c00d1f9e42bc1369020806b00d400680e580da026e1bb816a806b004401a80839066447479440358816004406a85af127a1d4c0d886390106026c2ae831b006a1b2c983852b2b2a043478e4035824654da008c0352b3600441b980cb86ea0242036c00d1dce01b47954011806a004409181252b360246006809080230044059c31701260c3a008c0350e66566c008854c81233b14a948ed4806b00d4065406b801a085a01ac00d06e60e6c10b401180220c3c179800d06ea0e6c762952900d5004600880350612083201ac01119ce00d405980cb22363dbc0b38041028a13d437b871d09b20f4c04840cb861600341268247042d02ce2a98040815300340ba409ba862025caa340838106314404b9430804f02b404d800d042e03b404d800d015a076c10b80cb0166009c88f80a904de1ccc7514027815a026c00682170166076c072824d004d039610d833f02a5032e059809b015a003410b81db04a21a648ad8027043502ce04d80ad001a085c097967e8153003479380b31f9e1b4c0a482eb1f6638448d3821f074d026e0568095a04e00dc03dd3df00c901b60068ee71e364db2032c00d02a240742668d9e80b3075c26d826b08d100a645883cf01fe109200acc9d02320bbc609400d801a005488f80a8802b003400a83730052009e19f85d6801b005418f8027015200341a7402786320c7c00a802705060164049806518a2039400996d303aa1532032c0930026004403282c52da61752032c8471e9a07a42f44059802a515412082c504864abc141802700265b4c0ea81951acd009e00a837706e60c7c161945502dd00560138059223e009c03c80150459009e02c80a8802b0164054802702ce01e418f806d00f2019400a875300aa1d54192831f064e14b491383fb00f6153402c801303a501ee02c831f01460c9c06a8013029a033405e864901de17aa00ac31f0029019602c83410ea601e418f926700f616a4354806d08ea019203dc05900f2009c3a9831f0632024c93380a3064e035411a8065017a053402b406580b20c9405183270212062c032811d1852246a032c05900261a9414d96d303aa06b2013c32701aa120c032807b0ea61b7436a8755063e0c6419280270386130c4aa815f07f63b02013c0a3004e02fa03dc05906810196032807b063e025200ac0150a99025600a80790a9901ee032807900b21b6418f830f18a101961938059002600ec18c82130022016403c8226804f5774013935280b301941928059270a10042098411063e0c9c4aa807b127a14b404a84a30022157204ac06500b210042098325064e0c7c03d893d0a5a0cfc9c286e302ce03a41ba816c80f71004209895508224e148d5816701350166032807b00b2025418f80e9020a01e406581071d163c3c16f9042820b025402c831f18a103a603281b1063e05cc628409781aa03a202cc09500ca188406a80970362016431f816701d30d9c27a81b4812f019403dc7570ea6471a02cc0652aae025404b8327064a06c418c83810216120c03d8555038e19647b7805901d2495c99683cb14dd03a604a8381038e0194aab80e925963a9c860829b265d03a612a829301f901661e5805880f701940858541063e02540d89557022e11d4074851f00f60602074c065022e3dbc19283270216047c2a08483012a06c431f831f012e188406a87bb01d204148d5935d2aa604da082c4c5098e126435b85931c4e506a074c065064e042c24183250f76025408b94c71ede025c08f955701d2126408240e98a82120c0d8863f23561ae4370935d0d5a))) (q (q (ReplayFast.packedGroup 6 0x28c086404d8aee15fa00bc009002e0d2409e4017802e008c0828271002e034408c828302aa0dc436f804c82ab005c068811906e20554310827105990466011809a81a31cd406882ab03a103462a291c70046000419481190046000414183290d6201367aa81d0802f0164011804d002e03440aa401780b200242008413002e1ad40e840d186e2020a026c00901464c1c13886210046013496d8832809b028c20583490802062c02680d129f60ac2068c119058609c4011848301a2324a086c18b02190bce17980b28047008c17ac00910a20992179c06d0cde03ba177c52d0e9a1192011c34900450bb635e93b480470b0c004802302321a1c25542e7a9a6486c08c41a983521a048529089091a39ea172c0df212a19f484d42658046409c086400d801a0992171c00d1cfd065e006819685c300343d34159801a0562081c00d020505de0068176847b003411e428b801a0a2a16fc00d09d50b6e00688ea85af00344594051801a014216ac00d0c090b4e00688ae85a3003442542cf801a4d22166c00d1f310b2e00688c2858f003436842c1801a17ca15ec00d08550ace00685de856300342a542ab801a4ff20dec00d03790a8600682a0834700340d142a9801a168207ac00d01e90a9e00687a8854b003479e429f801a1a0a14ec00d09f90a4600695d4819300340644287801a36fa13cc00d28c909de00693e084e700349994271801a4e4a135c00d1af9099e0068f1284bf003461e4255801a3e12129c00d1b8909260068f88848f00343ae4241801a36ea11fc00d1bf508d60069044846700348374231801a3ed2116c00d1fdd08ae0068eec845300347c04227801a419a111c00d0ebd087e0068dfc843b00348364219801a3fda10bc00d1a45084e006907a842300346e1420d801a380a104c00d2095080e0068f8683ff003471641fb801a30ea0fbc00d1eb507ce0068f5683e3003479041ed801a35c20f4c00d1e9d079e0068ce283c7003479641dd801a351a0ebc00d1809072e0068c06838b003471d41c3801a39a20e0c00d190106e60068cbe836f003473541b5801a2fa20d9c00d18dd06c60068c70835f003461141ad801a2faa0d5c00d066d06960068bfa8343003468f4199801a41220cac00d1ff1064e0068ff0831300347c14187801a36f20c2c00d1955060e0068f50830300346f2417b801a3ab20bcc00d1eed05d60068cee82e700346694171801a411a0b7c00d1b2905b60068d0082d700346f84163801a2ff20afc00d1c0905760068dfe82b700346f04157801a34da0aac00d0665054e0068fb682a300347b5414d801a3ee20a5c00d1f55051e0068cf8828b003465a4143801a37da0a0c00d1a2504f6006837c827700346f64137801a371a08fc00d1c0d0476006837e823300341bd4023801a003c0e6802281870aac0ee80c2822f00344b3410d801a008a068c0cd0dd21144227844901a20824a518222820f003483840c5801a0312048c00d033a0d5419c404787e2199a000c00d008e5a54a2c93210c8204a49f88000808f003402387350a8a1d7491d810728b2005c1ce92aa808f003439a94690a8a1d7491d8107012251642058401008e15aa085c00d1ddd0426006859a820f003400485450e6a51649908107004632246b9870e820f00346454001801a00040929458820b0034a2c40f781ee2a7c18389dc81ef021418140ef801a4212074c0ed019902560068c20805f0034a2393211916024c01793e1012a599a073c00d1a4903960068ffa80ef090410d407182fe00c2025c331123500c6a4e87db0f261864025807700e2110c22780308197108c32b40c7878651fcb2d40b3801a420a055c00d084102a60ea8058814b00349bf409b801a511a04bc00d0b9902560068a41288e02543a6800d223612240a38708812b003452093210b5e0cd4200841303ca028c983809503fe00b4243800d1916003401d832b0f5102560f285810cb608449ae4093801a3222048c02b0469023e0068c7e8117003483b4083801a4c8203dc00d0e5a37b203cc00d2bb101b6006907c80d700344d14069801a3bc2032c00d27ad0186003806101da07640144061801a261c00680ed097a001c0068033004501660068ef680830034b4a4029801a189a00cc00d148500560068986802700348954011801a0002007c969001b003c1a087350a8a0044006938508021d4c00987230642005489080c71935004e008800d001e0d043a99385003202f439a8c2f223a1dbc3429120801b0064008800f06821cd40069241255e08fc0364011801e0d0439a8019001a00a403581db0ea600440098f29043a01041628847006b36e40f38fb2802700a40358019058a003c18540118052003c1a0800d03b61d4c054864109ca01ac2a287350022004c96087230642031c1f883f907fa033422581e307c6093c1854029801e0d0400c800d23ba00a401a87530832015e09a816a806b0064007805906821514304824123ba1cd413c87590c8618ecaab8f9500ae0c5c01a405982e202aa02bc01303a6066201ac00f0032035401a40298032003c1a080d500ca0be403d86430c76555c2ce8029062e024c01ac3530156015a014c00d00b1003e19f8019005201849c2800f00d218fc31c8079019600d404b816680f301a4030863f005200640079385017a0034048836b06ea) (ReplayFast.packedGroup 6 0x434079801300160a0c08f4013804200fc009406381f604040ab405b9a52016c10f403f80c600c4202803f0042438408682db05a203ec9ac80c880c7002c0768011219e0bb43ef4031801603b4010800b019a00c401f812d025200440f780df0b560ffc03140df81660a7414282d10cf60b4a068c285009901ee00890cf07921f7a018c00b0062033401080b300160b0402686710b0601c609a84b6809b084413d81f280630b148794021809a01c401880210b62002c1d183eb000101360388031004200b420885b100164454322840307320e8c03d82c5009901ee00582d5042e07d412282b30199013609e90f3009a09e41e3859e80e300840168399027a043420180cd0087113c0454031804200b4208800b0506100c1cc813d0062043403880cc806300842d8802d0732100cb0e800b04fe0b1487980d0804300b420885b1001601ec09e87df074a00840218403081a0ff401882832c3a09fc0668071021a0b14068c07501a2066a038c44f00e234a2068c60f2a020042038c05b089e087a01ac2c500e900c609e800b04f2000416a83c72b9248e488a859f2d6e0134170889f006a081403880c3006205fc0bb81dc81870544137826a806300c417481c480e307fc0f8807104cd01ee201802d081a011202dc0fb01e6061a028c2c500150116b388010805b03b4005c045005a104403d800b002100f60ec80851565002e03d8051005a0114068803d012e169c005961d0826030c23c813c801700f404b80d10a9e01ec028802d008a029c06f85850b8a172c05e80bb08020004103873500ea016c089829723aa002c4aa405b80b6179206fc03d2a0200b403d80a7012e014423c956881a300b4022840b008a00b4a5d807b019a025c06885f50b8a04f4077811881a3025c03d802d01a213dc27c956881a31db402840c38232068c15280d1078609a40f4407b80a200b4022811b027a11ec070802280a300b4022810d007a014404f93b1005d00f6016840b008900b60228117007a00b432e9359016604fc016810d00f603e407240618a3e038a016c0b3008a037c0a9816d019a086400685c5017a030c2d5968b081e43b40308efb03c60a6401686650541030e06f816d018604f20b6c153219e00420a9c0df008a0154061802301c204f209fc16d04da051a070c09727de52e206fc4750309034611883c302a50116022800e814f14fc008404584e6034402280a7012e04e414991dd01bd029e053818501a1029e02280d1054604e414d86a6808b18840688045027a029c8d8854501b311e400840a7808a04f4068846f0136180c156404581a201140e88138808b039415480d1054e04fc06e80a70b4e0a6c0c680e101b2074c31085570a9e001c8d880cd0a8a1cd41fe81e1011e02943dd819f0089078615c844101d60782077c08b0cf203ba154c0c3054f03440e8c697030b11cc00840d1821a0344154816d030a162415b82bb016e02cc0e882a388061a5c23682cb027905662028158852b387c0b94219852a19fc3388218852b19cc0c94145828a0604105815a84e308d40b883c10331046e08d82ca81b7036c0ba41efa1e207ba040c081027909961d6813c84bb13dc09e4259ace204f203bc29b051e09ca004c00900ed03de00480f6816b002405a41bb801206ea067c009019d08f600488d084670024b69421b80124fa210ac0091761075600481d4841f002410d41d38012074a100c0090615073e00481ce83c3002454b41d980122e920e8c0091539071e00489f0837b002418941a980122d6a0d1c16d03ce09a40a340df8ffe096403a405581da015420891dd013501560768055000e4774004819d03a600a202ac05523ba03b4017405580aa03b40074095802a024c3dd406189f641d202ac0550822101406f85b900c200b40768ec080c303b4032405588224774030805523ba104411e81290129015620883ff081e14b48ee80ed00a9025e04b83e30279062e94f813c82cf0fc49ab813c82cb229403a4155801215c209ec2a300122d52095c00903b104760048b6082371a5c0614119832605b41e1822c821b002428040ff80122a0a06fc0ed0045036e7c883c51f1902a600480a881a7214400740d181ca03fc09b40c38466039c1e1808a815b00241714075801217a2033c12900b1017e0048214802f07840f2800080130024069826501a6477402f820f270a005c1648349023a04ac01e801d054e238202fc05f0232019c36486cf019a461c5c94067827a005c16480d310a20d2408e8123091612ac12e816723ba017c35c93850232044c095866d01860a54163405f81a64e149578017059200241a4811d025604f402f838d091601d408c80d3007a036c08d801d00ce06ac0b280cd05ca037c33f81a880eb04f400b82c90692047409180d303c21b5c39a84ab04ba4e0c95782010af206f202fc13d002e0b24069805f230e03348ee92af270a400c845867d2119017e00483d70232122c1dd8155091e20ac445805f019a4e64086405f80122a2c24580170592002406880ad2b56292c02f807482ab14d429b8aca827b034c1a482e68233034c17a80170612068a086c0170012036a069c0170592008a068c0170696071c08e4023805e045a00bc01700b20de4011809b01a2028c004810c81a3008c00b80d30105005e01180170082002400b8023002a)) (q (ReplayFast.packedGroup 6 0x3b401680010092011401881c1000a04940268031009215140fe91dd00390126026802d009101360268051926a0012026c02d008a0414205808a805b016c02880cd005a0554026846b027a018e2ec83b480b70144066802d02aa013402281070bb20f9c09e405180b60a0c11980a8805b013402d820f008e1884141827f050a079401680450056014423f86430d660304a9381e50c42190c359840309f6187c328865f06b6449c197824d04961962028c23300a10136026805b800a011402d812f0215016e099800480af028c387800480a30754085404d841e012e128800480930114145803103b500b61f8802d00920a14141843b0996117c22d8735246a06740544049805a00c4000402d87e215140248001005a0b1487981be805b0fc4024802d000101261428283086d0116025813d008a043422780e8808b0114023c5450e6a088a022c643002e03b4025843d0a8a012432f8045025204542b5804700bd01160248045087a4dec07685270096017c026893500f501260248529008a019c076804b087a3f8c8ee805f009b000414292d48093013400b843d00a2154491a922307e2122406b86bb00923f8a028c0ed0096017c022c04527e101362a282468097012c002812f00b100e601c8004809703b422c80cd219e033a024c74d012901160978004807f52b4002403582460012018c0050266090c107402d841e00861218004802b2a44042811c8027095c0b2400b80aa4dea004cffd078a401a002c02d019a004c004800b00420014a6982f28027001400580130042534c00a40098026002c002802129a6025c205800b000a004c01094d3012e04b41478285041e08bc10280b3032e00240a381750342185c04e8d548013008400293830016001414280210026534c04b812d041e08bc1478197001201ac01f8045006200d2022c2350bc605e201fc2310bc60542018c09d006100d601080050016004ca698097025a083c03585b7045e00243eb83e901b6092409e8703232a0552018c0b30c2e34f2010c00b00420a24018800b00420a1434980410b4e0132018c005002600d2010c031001609fc0104031800a004c018803582b2025a018c0050042028c005803f041e093c01881e702820ba498381b88063002c01f8021000a004c107824f04760a0c018804504be07ec0519307006a3142022c20f049e08ec1418031041e093c051930718a2011417481cb03ae00d2022c1b3036200d6197804a80630434051930728e603ec0ad820d047e0f6c0c04021808207dc0028013004200540d681b5006200140058035041e093c2098001028246c430e944d05d206e201ac005001604a40b9402183ee004c0058021012e00d401f820f049e08ec1748050806b01040098021012e00c4002800b006a00fc0248057078604f4209804480af087c0db809f260d012608680fb0382023c0db93070142104c0008b8c807f0014033800a806b089c0e18035025208aa01ac03b021a03ec9ac823e804301042058004802b102c04b40058026039c00288fb002a00fc09b8063004207a40ad803500ae025c13c85a7009a0b841e18099009203cc21180cb0f421e7c3d288050f221e644128393072201cc05c84530b46064202bc021000a00d409b80e700c6056c079810d00d2002a01ac015026e039c03180050042056c079810d001600fc01a80cd0c5a0abc130827d0fc6219c16280c900e900d601f8621026e039c03180050042056c079810d002607a400a8097030646c41e180a701b204f2010c021006a01d2028c171046a08241ed8178806b014401a803f00e218840318137002a039c002800b021a083c08080f304fe016c0d281630286096c2d391b1014e0fe4175815f05ba0bbc197816a806b01c4031813701ce004c0058035021a083c02b80f3049e08dc0c085e302b900d601a802180e2018c09b801501ce004c00288fb0016081410581eb041e09fc14281450452080c04c818500420622038c13704de00fc00280e7001604242728071044a088410585910296030c0fc912c80e304dc0738063000a0314079810d04de004c11885a511f6002c063827900d304d48ce4063800a002c1418104809b000488a403f81ce004c00288fb001602cc0ed803f00e2160c1e180690506018c02640698166076c03481010efe201441083c32d0a0342038c00501ce002c09b807103b60434079806985060b5a026c2d7009207b40ed80b304fe0a14135804d04161744a4e403f848209ec0f44015800a0054018c01300161a6c34c8096800b04dc00580e7000a00fcb5080130016025c034810d016200c4114818104aa0a3c14181df040605444008619083e098a018c20f040a043405880df006205740a6828f0426186487c949c81bf043405883e90bc61f5c02b823f0fc208c4147821d0c32098a034c0f1024208fc0ae9337030100fe07380050026002c079810d01be025c09a803f02f603cc8648068807f002c0868013007e025a06fd6a10015032621e846f0ab604f202bc10d01e60a0c11f403f826a0a5201ac035001500c608680f305060572002c00b045e09fc107800500ae002c1178013012e16b49ba402187861efc0654005801608bc2d981f5000a004c010800b045e03b4107813500ea0334237813d0bba227c0344021a946025a009c0e7002600fc09b40138062) (q (ReplayFast.packedGroup 6 0x90c126800f000609e40058281009e16c49bd8663053e06ac0a488328007003c006800700120274002824301d2000c00a80b1000200ac04080290026167c33a82e100e60142009c00f001a001c004809d000a090c0748003002a0004016808100520a0402685b1008a189403f800f001a001c004809d000a090c0748003002a0046058803c80030004004400d8012001c04e8021001203a4003844f0006003c083800901d2001c227800f001a016413c400d8012001c04e800f001a4d34126838d01d2113c0018285053a09c40278456801b00240748007089e0034004828501d2000c0078227053a1884024400d801e09e41688411044d0026009800f00060034008800f000e0aec0018411001200cc05180830022003c00382bb0006104400480330802104c016802f00c2005c30e8d730151004600780070022021413940118006003c2814003800e007c00980110006003c29e803f008e02ea009c00702d2007a008c003000e093c0088169004e014a008c01f000d000e003803702d2015c01b802501aa000c0098031033a155401b800f01d208e4011801b295a0064209840129760044334401982d2003c00380432511000e00785ad0b52169c2d581031066007420c803b0005004e01b8019002600e2018c037006a012c07480310045012e01a80190026034c011403780aa012c02d803700730014a568116806f00dc0258007089e003c02082850316059c01e40378096016c003844f001e106401b80388097001c02e804b0139017600294ad0105016e2d3804c80b301040854055801e022a028c66d0519002e336800a802f19b400b40478cda011a024c66d0091013e3368070809b19b40354031811a0332017c66d00cd00b6336804e805719b4026402590fa033200dc6390199006634980cc80271a3406640118bde0332007c00f0026004400281cd0135003e008800f0027004c46080048027102c03280118062004c20580110209004e00881db00820062008c09301da001c000862100b601c41fc840705020a0c066805900224bc4050881d004a018c0aa4011814e153c0be8276800303b40004007800e026404b80790021002e0358278800f001c002809100b1001e002801b002602bc005919700aa1064003802f005600b404a80b500b100aea2f8287014a00ac1e08045047a02b200dc0cd005e0034281805f00d216c400d80af050e01dc015868102de017409d401b805e00140c980a500f602aa009c01b0026001c0668155005e0014006850300d201b42ec805080db001c066853d005a02e403a807b0bb60a1a00dc013000e03340aa802f00fa01d42ed801b011d0146017806c802702b4009807d010e0d54978950909ae203c05a8022802705540178075002603b403780cc802701d40438155005e01443548023011252ec00940898d52517c0114051856a033201fc71b2d7d00be04f85a7005e03b4035805101120412017c09f007e00ba04fc09f015f001403d805881130224002409f883201540004095814a00ac1e0828680ff113c03f408f837a0662042c29b01e901fe04f818a80f3023c02c403d88a2112401e406f8bb601b200dc01b01ed017600d891480a7006c07f40498b62014a00ac283051e0b842cf867504f10006066800100f20052021c4430085009e15f82d8803f028402c401b8002005429c801b000e0334319806f0166012402e801f004e063c03f888f0f8a069c0a7816105e202ba03fc01b0002001c0378015019a18cc0598049285e155c075873b0a7a0214ad5821b09e20d5c150405d8002006c003806f002a03343198155000a017405b807f0036001c06682bb016e000403780150c6602cc024942f02aa14f404280b9012a08540ca804104a501fe15d844f0bb2043c437884c80e70d5c039401f803601fc04b801e812b00dca7a4057814e016200dc057003602b202bc0850351010e226803c8083010c04a840b00ae027401080408087025402180a10129010e003853d019a010c05d40458992135402240a3814602a201ac035019902ee012825881730974012856681630fc41328434815303c405f40a781e20752050c0f10255027e07881ce813b03c4107402d805a043204cc4750219025e239810c812b04a40864091825e0432047c13102190226092810c810f0374086407f8392043203ec2c5021901ee091810c80c31454030407385220af2001c003012101c6000833480d70004b0e4069800212d2033c0012211017e000911480b700048d8405380021912027c0010859013600095c88093000436f40478772183a022c3df027900de1cc813c806b180c09e402d811204f2014c0870279009e0aa8085002a10bc0e3402588d604f2006c00d0165004e07e8139021900060238005039a00a400280132cea00140e68000802f52b42658025009e10d409e8017056e06ec04740178a4a148c62a8c5707821aaa009c013006a009a004c3e3027a005c01680091a0900b61e083c71a05005e1f18017027900ae12081e904ea08b2014c02d0135009e016809b000a00dc1674017a00e341c1e18ffe8027011401680bd0026009c38580288027011400286410e6a4e140098489033e06bc89040138176049c00b807d0d760e8403f8053040201d401680131d7a183c015805e808b00b424b8045039a0012022c2df005b) (ReplayFast.packedGroup 1 0x78007001203a40068005000201040c5805502220042000c00901d20004016800d000e027400280810052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32294 : (runProg 6 (evenMask 217) (s32294,get4 s32294 0) p32294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h26 h27 h30 h64 h76 h78 h87 h90 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7669,(R u1 Z3 1)⟩,⟨(R u87 Z969 87),(R (R (R Z4940 u27 27) u76 76) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1979 102),(R Z6172 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2672,(R Z7141 u30 30),Z2672,Z2672⟩⟩,⟨⟨Z177,Z3866,(R Z7792 u30 30),Z177⟩,⟨(R u87 Z1176 87),(R Z5087 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6580 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,(R (R Z7286 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z366,Z4274,Z366,Z366⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z6820 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),Z4768,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1676 u128 128),(R (R Z5696 u27 27) u91 91),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2512 113),Z6959,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,(R Z7532 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R (R Z7687 u64 64) u128 128),Z35⟩,⟨Z1003,(R Z5014 u76 76),Z1003,Z1003⟩,⟨Z1996,(R (R Z6258 u16 16) u30 30),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z7186 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3926 u27 27) u91 91),(R (R Z7842 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u87 Z1193 87),(R Z5156 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2202,Z6714,Z2202,Z2202⟩,⟨(R Z2888 u128 128),(R Z7305 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z389,(R (R Z4502 u27 27) u91 91),Z389,Z389⟩,⟨(R u93 Z1498 93),Z5310,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R Z6852 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3101 u128 128),(R Z7414 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4840 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1774 102),Z5759,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2529 49),Z6982,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,(R (R Z7577 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R (R Z7729 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1026,(R Z5042 u76 76),Z1026,Z1026⟩,⟨Z2055,Z6344,Z2055,Z2055⟩,⟨(R u102 Z2774 102),Z7223,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z300,(R (R (R Z4076 u27 27) u76 76) u91 91),Z300,Z300⟩,⟨(R Z1226 u23 23),(R Z5180 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2226 107),Z6758,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2956 26),(R Z7328 u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z406,Z4680,Z406,Z406⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),Z5385,(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6905,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3158,(R (R Z7443 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z774,Z4874,Z774,Z774⟩,⟨Z1849,Z5788,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z7005 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z149,Z3821,(R (R Z7765 u64 64) u128 128),Z149⟩,⟨Z1042,(R Z5066 u78 78),Z1042,Z1042⟩,⟨Z2080,(R (R Z6492 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u87 Z2823 87),(R Z7248 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4172 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1311 26),Z5204,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2245 43),Z6781,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2994 u90 90),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4744 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5670 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6927 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3209,(R (R Z7482 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4914 u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,Z5872,Z1885,Z1885⟩,⟨Z2649,(R Z7073 u30 30),Z2649,Z2649⟩,⟨Z3519,Z7645,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7674,(R u65 Z21 65)⟩,⟨Z991,(R Z4949 u76 76),Z991,Z991⟩,⟨(R u102 Z1984 102),Z6208,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2676,(R (R Z7169 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z186,Z3875,Z7823,Z186⟩,⟨(R u87 Z1181 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R (R Z7291 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4476 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1457,Z5284,Z1457,Z1457⟩,⟨(R u45 Z2307 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4777,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5700 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z6964,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7537 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R (R Z7696 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1007,(R Z5019 u76 76),Z1007,Z1007⟩,⟨Z2018,(R Z6280 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z7191,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4010,(R (R Z7847 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u87 Z1198 87),(R Z5161 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2206,Z6721,Z2206,Z2206⟩,⟨(R Z2892 u128 128),(R Z7309 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z393,(R (R Z4510 u27 27) u91 91),Z393,Z393⟩,⟨(R u93 Z1503 93),(R (R Z5359 u27 27) u91 91),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z7423,Z3105,Z3105⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4845 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z5771,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6990,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,(R (R Z7587 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7736 u30 30),(R u1 Z89 1)⟩,⟨Z1030,(R Z5048 u76 76),Z1030,Z1030⟩,⟨Z2059,Z6436,Z2059,Z2059⟩,⟨Z2795,(R Z7229 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z315,(R Z4108 u76 76),Z315,Z315⟩,⟨(R u87 Z1235 87),(R Z5184 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2230 107),(R Z6765 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2962 26),(R Z7333 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4704,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5389,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6910,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7449,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z812,Z4895,Z812,Z812⟩,⟨Z1858,Z5812,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,(R (R Z7626 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7777 u30 30),Z158⟩,⟨(R u22 Z1096 22),(R Z5070 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2085,Z6528,Z2085,Z2085⟩,⟨(R u87 Z2833 87),(R Z7258 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z344,(R Z4179 u78 78),Z344,Z344⟩,⟨(R u26 Z1321 26),(R (R Z5251 u27 27) u91 91),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2249 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2998 u90 90),(R Z7360 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4750 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1652,(R (R Z5676 u27 27) u91 91),Z1652,Z1652⟩,⟨(R Z2484 u128 128),Z6933,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3234 u64 64),Z7491,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R (R Z4918 u76 76) u78 78),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z1889,(R Z5994 u30 30),Z1889,Z1889⟩,⟨Z2653,(R Z7098 u30 30),Z2653,Z2653⟩,⟨Z3547,Z7649,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,Z7678,(R u65 Z25 65)⟩,⟨Z995,(R (R (R Z4995 u27 27) u76 76) u91 91),Z995,Z995⟩,⟨(R u102 Z1988 102),(R (R Z6230 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2680,(R Z7176 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R Z191 u76 76),Z3879,Z7833,(R Z191 u76 76)⟩,⟨(R u87 Z1185 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2177,(R (R Z6669 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2870,(R Z7295 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z380,(R (R Z4491 u27 27) u91 91),Z380,Z380⟩,⟨(R (R (R Z1463 u76 76) u90 90) u91 91),Z5300,(R (R (R Z1463 u76 76) u90 90) u91 91),(R (R (R Z1463 u76 76) u90 90) u91 91)⟩,⟨(R u45 Z2311 45),Z6836,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3080,Z7401,Z3080,Z3080⟩⟩,⟨⟨(R u45 Z625 45),Z4783,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1753 u38 38),(R (R Z5704 u27 27) u91 91),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2520 113),Z6971,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3353,(R (R Z7560 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7713,(R u1 Z45 1)⟩,⟨Z1017,(R Z5025 u76 76),Z1017,Z1017⟩,⟨Z2032,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2032,Z2032⟩,⟨Z2745,Z7200,Z2745,Z2745⟩⟩,⟨⟨(R u22 Z250 22),Z4044,(R (R Z7852 u64 64) u128 128),(R u22 Z250 22)⟩,⟨(R u22 Z1212 22),(R Z5172 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2214 43),(R Z6732 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R Z7318 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z397,Z4575,Z397,Z397⟩,⟨(R u93 Z1510 93),Z5373,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),(R Z6885 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),Z7429,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4859,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z5777,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6996,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,Z7593,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z7750,(R u65 Z116 65)⟩,⟨Z1034,(R Z5052 u76 76),Z1034,Z1034⟩,⟨Z2069,Z6456,Z2069,Z2069⟩,⟨(R Z2810 u23 23),Z7235,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4124 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1245,(R Z5188 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2235 107),(R Z6769 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,(R Z7339 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z460,Z4720,Z460,Z460⟩,⟨(R u87 Z1607 87),Z5413,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3193,(R Z7455 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4901,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1863,Z5854,Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,Z7633,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z162,Z3854,(R Z7782 u30 30),Z162⟩,⟨(R u22 Z1102 22),(R Z5078 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z2089 102),(R Z6536 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2843,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z353,(R (R Z4208 u27 27) u91 91),Z353,Z353⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R Z5255 u27 27) u91 91),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2269 107),Z6801,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3011 43),(R (R Z7365 u16 16) u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4758 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1659,(R (R Z5687 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R Z6937 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3258 u128 128),Z7506,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4927 u76 76),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6056,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2662,(R Z7119 u30 30),Z2662,Z2662⟩,⟨Z3613,(R Z7654 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,Z7682,(R u65 Z30 65)⟩,⟨Z999,(R (R (R Z4999 u27 27) u76 76) u91 91),Z999,Z999⟩,⟨(R u102 Z1992 102),(R Z6248 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u49 Z2694 49),(R Z7181 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7837,(R u1 Z195 1)⟩,⟨(R u87 Z1189 87),(R Z5151 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2197,(R (R Z6700 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2879,(R Z7301 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z384,(R (R Z4497 u27 27) u91 91),Z384,Z384⟩,⟨(R u93 Z1494 93),Z5304,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3094,(R (R Z7410 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u109 Z657 109),Z4796,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1768 102),Z5754,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2525 49),Z6976,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,(R Z7569 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7723,(R u65 Z65 65)⟩,⟨Z1021,(R Z5038 u76 76),Z1021,Z1021⟩,⟨Z2047,Z6312,Z2047,Z2047⟩,⟨(R u102 Z2763 102),Z7217,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4054 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1216 22),(R Z5176 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2222 43),(R Z6748 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R Z7322 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z402,Z4600,Z402,Z402⟩,⟨(R u93 Z1516 93),Z5378,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2339 45),Z6895,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3145 109),Z7434,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z756,Z4865,Z756,Z756⟩,⟨Z1837,Z5783,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,(R Z7600 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7760,(R u65 Z130 65)⟩,⟨Z1038,(R Z5057 u78 78),Z1038,Z1038⟩,⟨(R u102 Z2076 102),Z6474,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2819,(R Z7239 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z332 87),(R Z4156 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1254,(R Z5192 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2241 107),(R Z6775 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2984,(R Z7346 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u26 Z471 26),(R Z4734 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1614 93),(R (R Z5666 u27 27) u91 91),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R Z6920 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3205 u128 128),(R Z7459 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4905 u76 76) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1880,Z5866,Z1880,Z1880⟩,⟨Z2645,(R Z7056 u16 16),Z2645,Z2645⟩,⟨Z3501,Z7640,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z166,Z3861,(R Z7787 u30 30),Z166⟩,⟨(R u22 Z1111 22),(R Z5083 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2093,(R (R Z6568 u64 64) u128 128),Z2093,Z2093⟩,⟨Z2850,(R (R Z7282 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z359,Z4240,Z359,Z359⟩,⟨(R u26 Z1426 26),Z5271,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2274 107),(R Z6809 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4764 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1668,(R (R Z5692 u27 27) u91 91),Z1668,Z1668⟩,⟨(R u113 Z2508 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z4932 u76 76),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1972 102),(R (R Z6100 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2667,Z7132,Z2667,Z2667⟩,⟨Z3617,(R Z7658 u30 30),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7671,(R u1 Z18 1)⟩,⟨(R Z986 u91 91),(R Z4942 u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1981 102),Z6186,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2673,(R Z7142 u30 30),Z2673,Z2673⟩⟩,⟨⟨Z179,Z3868,(R (R (R Z7793 u30 30) u64 64) u128 128),Z179⟩,⟨(R u87 Z1177 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6582 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),Z7287,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z369,Z4280,Z369,Z369⟩,⟨Z1431,Z5278,Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z6822,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,(R Z7388 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4772 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1678,(R (R Z5697 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6960,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R Z7533 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R Z7688 u30 30),(R u1 Z36 1)⟩,⟨Z1004,(R Z5015 u76 76),Z1004,Z1004⟩,⟨Z2006,(R (R Z6260 u16 16) u30 30),Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3978 u78 78),Z7843,(R u65 Z226 65)⟩,⟨(R u87 Z1194 87),(R Z5158 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2203,(R Z6715 u16 16),Z2203,Z2203⟩,⟨Z2889,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z390,(R (R Z4504 u27 27) u91 91),Z390,Z390⟩,⟨(R u93 Z1499 93),(R (R Z5353 u27 27) u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z6853 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3102,Z7419,Z3102,Z3102⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4842 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u102 Z1775 102),Z5760,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2530 49),Z6985,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3388,Z7581,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R (R Z7732 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1027,(R Z5043 u76 76),Z1027,Z1027⟩,⟨Z2056,(R (R Z6346 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u102 Z2777 102),(R (R Z7226 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z304,(R Z4084 u76 76),Z304,Z304⟩,⟨(R u87 Z1232 87),(R Z5181 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2227 107),Z6760,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2957,(R Z7330 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u1 Z414 1),Z4688,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,Z5386,Z1572,Z1572⟩,⟨(R u109 Z2361 109),Z6906,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),(R Z7444 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z775,Z4887,Z775,Z775⟩,⟨Z1850,Z5799,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z7006 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,Z7614,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z150,Z3825,(R (R Z7768 u64 64) u128 128),Z150⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5067 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2082,Z6496,Z2082,Z2082⟩,⟨(R u87 Z2828 87),Z7253,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4174 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1315 26),Z5205,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2246 43),(R Z6784 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2995 u90 90),(R Z7355 u16 16),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4747 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5671 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2479,(R Z6928 u16 16),Z2479,Z2479⟩,⟨(R Z3210 u128 128),Z7484,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4915 u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,Z5964,Z1886,Z1886⟩,⟨Z2650,(R (R Z7081 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3528,Z7646,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7675,(R u65 Z22 65)⟩,⟨Z992,(R Z4951 u76 76),Z992,Z992⟩,⟨(R u102 Z1985 102),Z6216,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2677,(R Z7173 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z188 u76 76),Z3876,Z7825,(R Z188 u76 76)⟩,⟨(R u87 Z1182 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2155,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4480 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u91 91),Z5294,(R (R (R Z1460 u76 76) u90 90) u91 91),(R (R (R Z1460 u76 76) u90 90) u91 91)⟩,⟨(R u45 Z2308 45),Z6832,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3076,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z591 u16 16),Z4780,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5701 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z6967,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R Z7703 u30 30),(R u1 Z41 1)⟩,⟨Z1008,(R Z5020 u76 76),Z1008,Z1008⟩,⟨Z2020,(R Z6286 u16 16),Z2020,Z2020⟩,⟨Z2731,Z7192,Z2731,Z2731⟩⟩,⟨⟨Z244,Z4012,(R (R Z7848 u64 64) u128 128),Z244⟩,⟨(R u87 Z1199 87),(R Z5162 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2211 43),(R Z6722 u30 30),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2893,(R Z7310 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z394,(R (R Z4512 u27 27) u91 91),Z394,Z394⟩,⟨(R u93 Z1506 93),(R (R Z5360 u27 27) u91 91),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2327 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),Z7424,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4846 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),Z5772,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2551 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3394,(R Z7588 u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7738 u30 30),(R u1 Z91 1)⟩,⟨Z1031,(R Z5049 u76 76),Z1031,Z1031⟩,⟨Z2066,(R (R Z6446 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2801,Z7231,Z2801,Z2801⟩⟩,⟨⟨Z318,(R Z4116 u76 76),Z318,Z318⟩,⟨(R u87 Z1236 87),(R Z5185 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2232 107),(R Z6766 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R (R Z7334 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z449 65),Z4706,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1601 93),Z5398,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6912,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7451,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z813,Z4896,Z813,Z813⟩,⟨Z1859,Z5814,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z7628,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7778 u30 30),Z159⟩,⟨(R u22 Z1098 22),(R Z5071 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u102 Z2086 102),(R (R Z6530 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2834,(R Z7259 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z345 87),(R Z4184 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1322 26),(R (R Z5252 u27 27) u91 91),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2250 43),Z6794,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4751 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1654,(R (R Z5677 u27 27) u91 91),Z1654,Z1654⟩,⟨(R Z2485 u128 128),Z6934,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3235 u64 64),(R Z7492 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u22 Z896 22),(R (R Z4919 u76 76) u78 78),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1890,(R Z5996 u30 30),Z1890,Z1890⟩,⟨Z2654,(R (R Z7106 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3550,Z7650,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7679,(R u65 Z26 65)⟩,⟨Z996,(R (R (R Z4996 u27 27) u76 76) u91 91),Z996,Z996⟩,⟨(R u102 Z1989 102),(R (R Z6232 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u49 Z2682 49),(R Z7177 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3880,Z7834,(R Z192 u76 76)⟩,⟨(R u87 Z1186 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2178,(R (R Z6670 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2873,(R Z7296 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z381,(R (R Z4492 u27 27) u91 91),Z381,Z381⟩,⟨(R (R Z1464 u76 76) u91 91),Z5301,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2312 45),(R Z6839 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3082,(R Z7402 u30 30),Z3082,Z3082⟩⟩,⟨⟨(R u45 Z627 45),Z4789,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1754 u38 38),(R (R Z5705 u27 27) u91 91),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2521 113),Z6972,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R (R Z7563 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7714,(R u65 Z62 65)⟩,⟨Z1018,(R Z5026 u76 76),Z1018,Z1018⟩,⟨Z2043,Z6300,Z2043,Z2043⟩,⟨(R u22 Z2749 22),(R (R Z7201 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u22 Z255 22),Z4048,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1213 22),(R Z5173 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2216 43),Z6736,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z398,Z4576,Z398,Z398⟩,⟨(R u93 Z1513 93),Z5375,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2333 45),Z6889,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),Z7430,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4861,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),Z5779,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6997,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,(R (R Z7596 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R (R Z7753 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1035,(R Z5053 u76 76),Z1035,Z1035⟩,⟨(R Z2071 u38 38),(R Z6458 u30 30),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨Z2815,Z7236,Z2815,Z2815⟩⟩,⟨⟨Z328,(R (R (R Z4142 u27 27) u78 78) u91 91),Z328,Z328⟩,⟨Z1246,(R Z5189 u78 78),Z1246,Z1246⟩,⟨(R u107 Z2238 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,(R Z7341 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u26 Z465 26),Z4722,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1608,Z5415,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3202,(R Z7456 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4902,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨Z2626,Z7050,Z2626,Z2626⟩,⟨Z3467,Z7636,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z163,Z3858,(R Z7783 u30 30),Z163⟩,⟨(R u22 Z1105 22),(R Z5079 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u102 Z2090 102),Z6556,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2844,Z7274,Z2844,Z2844⟩⟩,⟨⟨Z354,Z4218,Z354,Z354⟩,⟨Z1413,(R (R Z5256 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3016 43),(R (R Z7366 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4759 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1662,(R (R Z5689 u27 27) u91 91),Z1662,Z1662⟩,⟨(R u49 Z2505 49),Z6939,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u128 128),Z7507,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4928 u76 76),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6066 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2663,Z7123,Z2663,Z2663⟩,⟨Z3614,(R Z7655 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,Z7683,(R u65 Z31 65)⟩,⟨Z1000,(R (R (R Z5000 u27 27) u76 76) u91 91),Z1000,Z1000⟩,⟨(R u102 Z1993 102),(R Z6250 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2708 113),(R Z7183 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,Z7838,(R u1 Z200 1)⟩,⟨(R u87 Z1190 87),(R Z5152 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2199,(R (R Z6710 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2882,(R Z7302 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z385,(R (R Z4498 u27 27) u91 91),Z385,Z385⟩,⟨(R u93 Z1495 93),Z5305,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z6849 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3098,Z7411,Z3098,Z3098⟩⟩,⟨⟨(R u109 Z659 109),Z4797,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u102 Z1770 102),Z5756,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2526 49),Z6978,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,Z7571,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7724,(R u65 Z66 65)⟩,⟨Z1022,(R Z5039 u76 76),Z1022,Z1022⟩,⟨Z2048,(R Z6314 u30 30),Z2048,Z2048⟩,⟨(R u102 Z2768 102),(R Z7218 u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R Z4073 u27 27) u76 76) u91 91),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u22 Z1217 22),(R Z5177 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2223 43),Z6751,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,(R (R Z7323 u16 16) u30 30),Z2947,Z2947⟩⟩,⟨⟨Z403,Z4608,Z403,Z403⟩,⟨(R u93 Z1517 93),Z5379,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2356 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7435 u30 30),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨Z1840,Z5784,Z1840,Z1840⟩,⟨Z2574,(R Z7002 u30 30),Z2574,Z2574⟩,⟨Z3439,(R Z7601 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3800,(R (R Z7762 u64 64) u128 128),Z139⟩,⟨Z1039,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1039,Z1039⟩,⟨(R u102 Z2077 102),Z6476,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u87 Z2820 87),Z7244,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z333,(R Z4162 u78 78),Z333,Z333⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5196 u27 27) u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2242,(R Z6777 u16 16),Z2242,Z2242⟩,⟨Z2986,(R Z7348 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z472,(R (R (R Z4739 u27 27) u76 76) u91 91),Z472,Z472⟩,⟨(R u87 Z1618 87),(R (R Z5667 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z6922 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3206 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4909 u27 27) u76 76) u78 78) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,Z5867,Z1882,Z1882⟩,⟨Z2646,(R Z7058 u16 16),Z2646,Z2646⟩,⟨Z3505,Z7641,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z167,Z3862,(R Z7788 u30 30),Z167⟩,⟨(R u22 Z1114 22),(R Z5084 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2094,(R Z6574 u30 30),Z2094,Z2094⟩,⟨Z2852,Z7283,Z2852,Z2852⟩⟩,⟨⟨Z360,Z4252,Z360,Z360⟩,⟨(R u26 Z1427 26),Z5272,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2276 107),Z6814,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3037 107),(R Z7379 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4765 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1673 u128 128),(R (R Z5693 u27 27) u91 91),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2509 113),Z6949,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z7526,Z3317,Z3317⟩⟩,⟨⟨(R Z959 u23 23),(R Z4933 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1973 102),(R Z6134 u30 30),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2669,(R Z7138 u30 30),Z2669,Z2669⟩,⟨Z3618,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7672 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z989,(R Z4943 u76 76),Z989,Z989⟩,⟨(R u102 Z1982 102),(R Z6198 u30 30),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2674,(R Z7143 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z180,Z3873,(R (R (R Z7795 u30 30) u64 64) u128 128),Z180⟩,⟨(R u87 Z1178 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6586 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2862 u64 64),Z7288,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z372,Z4300,Z372,Z372⟩,⟨Z1432,Z5281,Z1432,Z1432⟩,⟨(R u45 Z2301 45),Z6823,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R Z7390 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4774,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5698 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6961,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z7534 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7693,(R u1 Z37 1)⟩,⟨Z1005,(R Z5017 u76 76),Z1005,Z1005⟩,⟨Z2008,(R Z6268 u16 16),Z2008,Z2008⟩,⟨(R u113 Z2719 113),Z7189,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3980 u78 78),Z7844,(R u65 Z227 65)⟩,⟨(R u87 Z1195 87),(R Z5159 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2204,Z6719,Z2204,Z2204⟩,⟨(R Z2890 u128 128),(R Z7307 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z391,(R (R Z4506 u27 27) u91 91),Z391,Z391⟩,⟨(R u93 Z1500 93),(R (R Z5357 u27 27) u91 91),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3103 u128 128),Z7421,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4843 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,Z5769,Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6987,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3390,Z7583,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7734 u30 30),(R u65 Z71 65)⟩,⟨Z1028,(R Z5044 u76 76),Z1028,Z1028⟩,⟨Z2057,(R (R Z6348 u64 64) u128 128),Z2057,Z2057⟩,⟨(R Z2782 u86 86),Z7227,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z307,(R Z4088 u76 76),Z307,Z307⟩,⟨(R u87 Z1233 87),(R Z5182 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2228 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,Z5387,Z1582,Z1582⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6907,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7447,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z776,Z4888,Z776,Z776⟩,⟨Z1853,Z5804,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z7007 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,(R (R Z7617 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3826,(R (R (R Z7775 u30 30) u64 64) u128 128),Z152⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5068 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨(R u87 Z2831 87),Z7255,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z341,(R Z4176 u78 78),Z341,Z341⟩,⟨(R u26 Z1316 26),(R (R Z5248 u27 27) u91 91),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2247 43),Z6786,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2996 u90 90),(R Z7357 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4748 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5674 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2482 u128 128),(R Z6930 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3211,(R (R Z7485 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4916 u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,(R Z5966 u16 16),Z1887,Z1887⟩,⟨Z2651,(R Z7086 u30 30),Z2651,Z2651⟩,⟨Z3545,Z7647,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7676,(R u65 Z23 65)⟩,⟨Z993,(R (R (R Z4992 u27 27) u76 76) u91 91),Z993,Z993⟩,⟨(R u102 Z1986 102),Z6218,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2678,(R Z7174 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R Z189 u76 76),Z3877,Z7828,(R Z189 u76 76)⟩,⟨(R u87 Z1183 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2175,Z6638,Z2175,Z2175⟩,⟨Z2867,(R Z7293 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4488 u27 27) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1461 u90 90) u91 91),Z5295,(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R u45 Z2309 45),Z6834,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨Z1731,(R (R Z5702 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z6969,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R (R Z7551 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1009,(R Z5022 u76 76),Z1009,Z1009⟩,⟨Z2021,(R Z6288 u16 16),Z2021,Z2021⟩,⟨Z2734,(R Z7193 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4016,(R (R Z7850 u64 64) u128 128),Z247⟩,⟨(R u87 Z1200 87),(R Z5163 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2212 43),Z6724,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z395,Z4568,Z395,Z395⟩,⟨(R u93 Z1507 93),(R (R Z5361 u27 27) u91 91),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2328 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3113 45),(R Z7425 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z724,(R (R Z4847 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1815 107),Z5774,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z6992 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,Z7590,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R Z7739 u30 30),(R u1 Z100 1)⟩,⟨Z1032,(R Z5050 u76 76),Z1032,Z1032⟩,⟨Z2067,(R (R Z6448 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2804,Z7233,Z2804,Z2804⟩⟩,⟨⟨(R Z321 u23 23),(R Z4118 u76 76),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1237 87),(R Z5186 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2233 107),(R Z6767 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2964 26),(R Z7337 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z455,Z4708,Z455,Z455⟩,⟨(R u93 Z1602 93),Z5399,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6913,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,(R (R Z7452 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z823,Z4897,Z823,Z823⟩,⟨Z1861,Z5840,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R (R Z7629 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R Z7779 u30 30),Z160⟩,⟨(R u22 Z1099 22),(R Z5072 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u102 Z2087 102),(R (R Z6532 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2840,(R Z7261 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z346 87),(R Z4188 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1323 26),(R (R Z5253 u27 27) u91 91),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2251 43),Z6796,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3005 43),(R (R Z7363 u16 16) u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4752 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1656,(R (R Z5678 u27 27) u91 91),Z1656,Z1656⟩,⟨(R Z2486 u128 128),Z6935,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3236 u64 64),Z7497,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u26 (R u22 Z900 22) 26),(R (R Z4920 u76 76) u78 78),(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨(R u45 Z1904 45),Z6044,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2659,(R Z7109 u30 30),Z2659,Z2659⟩,⟨Z3570,(R (R Z7651 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7680,(R u65 Z27 65)⟩,⟨Z997,(R (R (R Z4997 u27 27) u76 76) u91 91),Z997,Z997⟩,⟨(R u102 Z1990 102),(R Z6234 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u49 Z2687 49),(R Z7178 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3881,Z7835,(R Z193 u76 76)⟩,⟨(R u87 Z1187 87),(R Z5148 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2179,(R (R Z6685 u64 64) u128 128),Z2179,Z2179⟩,⟨Z2876,(R Z7297 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z382,(R (R Z4494 u27 27) u91 91),Z382,Z382⟩,⟨(R (R Z1465 u76 76) u90 90),Z5302,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 Z2313 109),Z6843,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,Z7405,Z3087,Z3087⟩⟩,⟨⟨(R u45 Z631 45),Z4794,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1755,(R (R Z5706 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z6973 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7718,(R u65 Z63 65)⟩,⟨Z1019,(R Z5027 u76 76),Z1019,Z1019⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,⟨(R Z2755 u38 38),(R (R Z7214 u64 64) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z258,(R (R Z4050 u76 76) u78 78),Z258,Z258⟩,⟨(R u22 Z1214 22),(R Z5174 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2217 43),(R Z6739 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R Z7320 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z399,Z4584,Z399,Z399⟩,⟨(R u93 Z1514 93),Z5376,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2335 45),Z6891,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7432,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4863,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z5781,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6998,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,(R Z7598 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R (R Z7758 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1036,(R Z5054 u76 76),Z1036,Z1036⟩,⟨(R Z2072 u38 38),Z6466,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u87 Z2817 87),(R (R Z7237 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1247,(R Z5190 u78 78),Z1247,Z1247⟩,⟨(R u107 Z2239 107),(R Z6773 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2978,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u26 Z469 26),Z4732,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z5663 u27 27) u91 91),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3203,(R Z7457 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R Z827 u78 78),Z4903,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1875,Z5856,Z1875,Z1875⟩,⟨Z2628,(R Z7053 u16 16),Z2628,Z2628⟩,⟨Z3498,Z7638,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3859,(R Z7784 u30 30),Z164⟩,⟨(R u22 Z1107 22),(R Z5081 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u102 Z2091 102),Z6564,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2846,Z7276,Z2846,Z2846⟩⟩,⟨⟨Z356,Z4220,Z356,Z356⟩,⟨(R u26 Z1424 26),(R (R Z5257 u27 27) u91 91),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2271 107),Z6807,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),(R (R Z7367 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4761 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1663,(R (R Z5690 u27 27) u91 91),Z1663,Z1663⟩,⟨(R u113 Z2506 113),Z6942,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3261 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4930 u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6088,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2664,Z7124,Z2664,Z2664⟩,⟨Z3615,(R Z7656 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7684 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1001,(R (R (R Z5001 u27 27) u76 76) u91 91),Z1001,Z1001⟩,⟨(R u102 Z1994 102),(R Z6252 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2712 113),(R Z7184 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R (R Z7839 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),(R Z5153 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2200,(R (R Z6712 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2885,(R Z7303 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z387,(R (R Z4499 u27 27) u91 91),Z387,Z387⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R Z6850 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),Z7412,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4798,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1771,Z5757,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z6980,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,Z7574,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7727,(R u65 Z67 65)⟩,⟨Z1024,(R Z5040 u76 76),Z1024,Z1024⟩,⟨Z2049,(R Z6316 u30 30),Z2049,Z2049⟩,⟨Z2771,Z7220,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4074 u27 27) u76 76) u91 91),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1219,(R Z5178 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2224 43),Z6752,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2952,(R Z7325 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z404,Z4616,Z404,Z404⟩,⟨(R u93 Z1518 93),Z5380,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6901 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7440,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z772,Z4867,Z772,Z772⟩,⟨Z1841,Z5786,Z1841,Z1841⟩,⟨Z2575,(R Z7003 u30 30),Z2575,Z2575⟩,⟨Z3451,(R Z7602 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7763,Z141⟩,⟨Z1040,(R Z5063 u78 78),Z1040,Z1040⟩,⟨(R u102 Z2078 102),Z6486,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2821,Z7246,Z2821,Z2821⟩⟩,⟨⟨(R u87 Z334 87),(R Z4166 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1309 26),Z5198,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2243 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,(R Z7349 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u26 Z475 26),(R Z4741 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1625,(R (R Z5668 u27 27) u91 91),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4911 u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,Z5868,Z1883,Z1883⟩,⟨Z2647,(R Z7062 u16 16),Z2647,Z2647⟩,⟨Z3506,(R (R Z7642 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z173,Z3863,(R (R (R Z7790 u30 30) u64 64) u128 128),Z173⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z5085 u78 78),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2095,(R Z6577 u30 30),Z2095,Z2095⟩,⟨Z2853,Z7284,Z2853,Z2853⟩⟩,⟨⟨Z363,(R (R Z4266 u27 27) u91 91),Z363,Z363⟩,⟨(R u26 Z1428 26),Z5274,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2297 45),Z6818,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3042 107),(R Z7381 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z573,(R Z4766 u78 78),Z573,Z573⟩,⟨(R Z1674 u128 128),(R (R Z5694 u27 27) u91 91),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2510 113),(R Z6950 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z7527,Z3319,Z3319⟩⟩,⟨⟨(R Z960 u27 27),(R Z4934 u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z1975 102),(R Z6136 u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2670,(R Z7139 u30 30),Z2670,Z2670⟩,⟨Z3619,Z7667,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7673,(R u65 Z20 65)⟩,⟨Z990,(R Z4948 u76 76),Z990,Z990⟩,⟨(R u102 Z1983 102),(R Z6200 u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2675,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z183,Z3874,(R (R (R Z7796 u30 30) u64 64) u128 128),Z183⟩,⟨(R u87 Z1180 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6594 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4474 u27 27) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1433,Z5282,Z1433,Z1433⟩,⟨(R u45 Z2306 45),Z6824,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z589,Z4775,Z589,Z589⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5699 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6962 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,(R Z7536 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7695,(R u1 Z38 1)⟩,⟨Z1006,(R Z5018 u76 76),Z1006,Z1006⟩,⟨Z2017,(R Z6278 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2720 113),Z7190,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4004 u27 27) u91 91),(R (R Z7845 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u87 Z1196 87),(R Z5160 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2205,Z6720,Z2205,Z2205⟩,⟨(R Z2891 u128 128),(R Z7308 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z392,(R (R Z4508 u27 27) u91 91),Z392,Z392⟩,⟨(R u93 Z1501 93),(R (R Z5358 u27 27) u91 91),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3104 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4844 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1784,Z5770,Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6988,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,Z7584,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R Z7735 u30 30),Z87⟩,⟨Z1029,(R Z5045 u76 76),Z1029,Z1029⟩,⟨Z2058,Z6404,Z2058,Z2058⟩,⟨Z2787,Z7228,Z2787,Z2787⟩⟩,⟨⟨Z309,(R Z4100 u76 76),Z309,Z309⟩,⟨(R u87 Z1234 87),(R Z5183 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2229 107),(R Z6764 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2959 26),(R Z7332 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4696,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z5388,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6908 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7448,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z811,Z4891,Z811,Z811⟩,⟨Z1856,Z5810,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7623,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z155,Z3827,(R Z7776 u30 30),Z155⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5069 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2084,Z6520,Z2084,Z2084⟩,⟨(R u87 Z2832 87),(R (R Z7256 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4177 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1317 26),(R (R Z5249 u27 27) u91 91),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2248 43),Z6788,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2997 u90 90),(R Z7358 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4749 u76 76),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5675 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2483,Z2483⟩,⟨(R Z3232 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4917 u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z5988,Z1888,Z1888⟩,⟨Z2652,Z7097,Z2652,Z2652⟩,⟨Z3546,Z7648,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z7677 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z994,(R (R (R Z4993 u27 27) u76 76) u91 91),Z994,Z994⟩,⟨(R u102 Z1987 102),Z6220,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2679,(R Z7175 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z190,Z3878,(R (R Z7829 u64 64) u128 128),Z190⟩,⟨(R u87 Z1184 87),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2176,(R (R Z6650 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2869,(R Z7294 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4489 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u91 91),Z5297,(R (R (R Z1462 u76 76) u90 90) u91 91),(R (R (R Z1462 u76 76) u90 90) u91 91)⟩,⟨(R u45 Z2310 45),Z6835,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3078 u64 64),Z7399,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4782,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1752 u38 38),(R (R Z5703 u27 27) u91 91),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R u113 Z2519 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R (R Z7556 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7712,(R u1 Z44 1)⟩,⟨Z1016,(R Z5023 u76 76),Z1016,Z1016⟩,⟨Z2022,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2022,Z2022⟩,⟨(R u22 Z2743 22),Z7198,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z249,Z4036,(R (R Z7851 u64 64) u128 128),Z249⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2213 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R Z7316 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z396,Z4572,Z396,Z396⟩,⟨(R u93 Z1509 93),(R (R Z5362 u27 27) u91 91),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2330 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),Z7428,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4848 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),Z5776,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6994,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3399,Z7592,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1033,(R Z5051 u76 76),Z1033,Z1033⟩,⟨Z2068,Z6452,Z2068,Z2068⟩,⟨(R Z2809 u23 23),Z7234,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4120 u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1244,(R Z5187 u78 78),Z1244,Z1244⟩,⟨(R u107 Z2234 107),(R Z6768 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2965 26),(R Z7338 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨(R u87 Z1606 87),Z5408,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6915,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3191,(R Z7454 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4900,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1862,Z5850,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R (R Z7632 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3832,(R (R (R Z7781 u30 30) u64 64) u128 128),Z161⟩,⟨(R u22 Z1101 22),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z2088 102),(R Z6534 u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2841,(R Z7263 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z348,(R (R Z4206 u27 27) u91 91),Z348,Z348⟩,⟨(R u26 Z1327 26),(R (R Z5254 u27 27) u91 91),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2252 43),(R Z6797 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3007 43),(R (R Z7364 u16 16) u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z512,(R (R (R Z4756 u27 27) u78 78) u91 91),Z512,Z512⟩,⟨Z1657,(R (R Z5679 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u49 Z2490 49),Z6936,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7502,Z3237,Z3237⟩⟩,⟨⟨(R u26 (R u22 Z901 22) 26),(R (R (R Z4925 u27 27) u76 76) u91 91),(R u26 (R u22 Z901 22) 26),(R u26 (R u22 Z901 22) 26)⟩,⟨(R u45 Z1905 45),Z6052,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,Z7112,Z2661,Z2661⟩,⟨Z3609,(R Z7653 u30 30),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R (R Z7681 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z998,(R (R (R Z4998 u27 27) u76 76) u91 91),Z998,Z998⟩,⟨(R u102 Z1991 102),(R Z6236 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u49 Z2688 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,Z3882,(R (R Z7836 u64 64) u128 128),Z194⟩,⟨(R u87 Z1188 87),(R Z5150 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2195,Z6694,Z2195,Z2195⟩,⟨Z2878,(R (R Z7298 u16 16) u30 30),Z2878,Z2878⟩⟩,⟨⟨Z383,(R (R Z4496 u27 27) u91 91),Z383,Z383⟩,⟨(R u93 Z1493 93),Z5303,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6844,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3093,Z7406,Z3093,Z3093⟩⟩,⟨⟨(R u45 Z633 45),Z4795,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1756 u38 38),(R (R Z5707 u27 27) u91 91),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2524 49),Z6975,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7568,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R (R Z7722 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1020,(R Z5028 u76 76),Z1020,Z1020⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨Z2762,Z7215,Z2762,Z2762⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4052 u76 76) u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1215 22),(R Z5175 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2221 43),Z6745,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,(R Z7321 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z400,Z4588,Z400,Z400⟩,⟨(R u93 Z1515 93),Z5377,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2336 45),(R Z6892 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3143 109),(R (R Z7433 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z752,Z4864,Z752,Z752⟩,⟨Z1833,Z5782,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6999,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3436,(R Z7599 u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,Z7759,(R u65 Z128 65)⟩,⟨Z1037,(R Z5056 u76 76),Z1037,Z1037⟩,⟨(R Z2075 u38 38),Z6470,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨Z2818,Z7238,Z2818,Z2818⟩⟩,⟨⟨Z331,(R Z4152 u78 78),Z331,Z331⟩,⟨(R Z1253 u86 86),(R Z5191 u78 78),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u107 Z2240 107),(R Z6774 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,(R Z7343 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z470,(R (R Z4733 u76 76) u78 78),Z470,Z470⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z5665 u27 27) u91 91),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨Z2435,(R Z6919 u16 16),Z2435,Z2435⟩,⟨Z3204,(R Z7458 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4904 u76 76) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,⟨Z2640,(R Z7055 u16 16),Z2640,Z2640⟩,⟨Z3500,Z7639,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3860,(R (R (R Z7786 u30 30) u64 64) u128 128),Z165⟩,⟨(R u22 Z1108 22),(R Z5082 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2092,(R (R Z6566 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2847,Z7279,Z2847,Z2847⟩⟩,⟨⟨Z357,Z4232,Z357,Z357⟩,⟨(R u26 Z1425 26),Z5268,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2273 107),Z6808,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3031 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4763 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1665,(R (R Z5691 u27 27) u91 91),Z1665,Z1665⟩,⟨(R u113 Z2507 113),Z6944,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3262 u128 128),(R Z7522 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4931 u76 76),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u102 Z1970 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2665,(R Z7128 u30 30),Z2665,Z2665⟩,⟨Z3616,(R Z7657 u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3690,(R (R Z7686 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1002,(R Z5012 u76 76),Z1002,Z1002⟩,⟨(R u102 Z1995 102),(R Z6256 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2713 113),(R Z7185 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R (R Z7841 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u87 Z1192 87),(R Z5154 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2201,Z6713,Z2201,Z2201⟩,⟨(R Z2887 u128 128),(R Z7304 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z388,(R (R Z4500 u27 27) u91 91),Z388,Z388⟩,⟨(R u93 Z1497 93),Z5307,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z6851 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u128 128),Z7413,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4839 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1772,Z5758,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3384,Z7576,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7728,(R u65 Z68 65)⟩,⟨Z1025,(R Z5041 u76 76),Z1025,Z1025⟩,⟨Z2054,Z6336,Z2054,Z2054⟩,⟨(R u102 Z2772 102),Z7222,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4075 u27 27) u76 76) u91 91),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1221,(R Z5179 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2225 43),(R Z6755 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2953 26),(R Z7327 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z405,Z4676,Z405,Z405⟩,⟨(R u93 Z1549 93),Z5381,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2358 109),Z6904,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7442,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z773,Z4873,Z773,Z773⟩,⟨Z1847,Z5787,Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R Z7004 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R Z7603 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3818,Z7764,Z146⟩,⟨Z1041,(R Z5064 u78 78),Z1041,Z1041⟩,⟨(R u102 Z2079 102),(R (R Z6490 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u87 Z2822 87),(R (R Z7247 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z335,(R Z4168 u78 78),Z335,Z335⟩,⟨(R u26 Z1310 26),Z5199,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2244 43),Z6779,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2993,(R Z7351 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u26 Z476 26),(R Z4742 u76 76),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1630,(R (R Z5669 u27 27) u91 91),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6925 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4912 u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,Z5869,Z1884,Z1884⟩,⟨Z2648,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3517,(R Z7643 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z174,Z3864,(R Z7791 u30 30),Z174⟩,⟨(R u87 Z1175 87),(R Z5086 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2100,(R Z6578 u30 30),Z2100,Z2100⟩,⟨Z2856,Z7285,Z2856,Z2856⟩⟩,⟨⟨Z365,(R (R Z4268 u27 27) u91 91),Z365,Z365⟩,⟨(R u26 Z1429 26),Z5275,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2298 45),Z6819,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3047 u91 91),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z579,(R Z4767 u78 78),Z579,Z579⟩,⟨(R Z1675 u128 128),(R (R Z5695 u27 27) u91 91),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R (R Z7530 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u87 Z968 87),(R Z4935 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1976 102),(R Z6170 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2671,(R Z7140 u30 30),Z2671,Z2671⟩,⟨Z3620,Z7668,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32294 ok32294)
