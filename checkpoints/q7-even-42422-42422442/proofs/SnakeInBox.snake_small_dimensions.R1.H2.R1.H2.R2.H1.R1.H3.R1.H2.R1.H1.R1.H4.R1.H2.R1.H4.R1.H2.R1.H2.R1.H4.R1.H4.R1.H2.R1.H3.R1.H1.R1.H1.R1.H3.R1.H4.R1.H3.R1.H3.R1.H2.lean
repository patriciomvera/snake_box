import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s36998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 90117) (lf 90117)) (node (lf 101716168335497) (lf 9298275985030361579536) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377215173) (lf 116011631378500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 3359031) (lf 110510650499205) (lf 110510650499205)) (node (lf 368681) (lf 138552290541646) (lf 368681) (lf 368681)) (node (lf 15906414733) (lf 1098994319904112696) (lf 15906414733) (lf 15906414733)) (node (lf 136904835670185) (lf 936842191719497770) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 9298023803242437673012) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 738678308946083848) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983758) (lf 103365099356196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126003272882405530) (lf 950350790235832332) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056413) (lf 7231862344203410636812) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 114361557975096) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 98967321215016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259987013) (lf 1004406082002976804) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 6936714443421567451156) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3195205) (lf 13624254603) (lf 13624254603)) (node (lf 4362412049) (lf 139654889193596) (lf 4362412049) (lf 4362412049)) (node (lf 131405666967751) (lf 1062965523287736382) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 1044938478381236284) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 1396180759832100902) (lf 8265069192104676802624) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 974937) (lf 6272640657369000624136) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 101166210285606) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 106115557138605) (lf 950340894765252622) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305045) (lf 8707664920497642422284) (lf 15101305045) (lf 15101305045)) (node (lf 13872496542763149099064) (lf 129754989428796) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 131952938975276) (lf 7315365933) (lf 7315365933)) (node (lf 119311039013061) (lf 950362886608748582) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 8707709960891962720276) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3490133) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864371) (lf 9150359772062875484200) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192777) (lf 1071979320820219984) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484331) (lf 15839002732) (lf 16980484331) (lf 16980484331))) (node (node (lf 954862087049461892) (lf 10940039198) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 950336496316022792) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 107761266884616) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 8707718980185845383210) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413499013) (lf 116557896908816) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 1071972719321268238) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 8560172032700990390284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 129756331606096) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 123158187999296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772278987) (lf 950362887414054962) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 11007164452) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113810124955783) (lf 3162467) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1099009165123027054) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 6936777502612443775012) (lf 8523751535) (lf 8523751535))) (node (node (lf 1302683) (lf 13826023502) (lf 1302683) (lf 1302683)) (node (lf 12685041835) (lf 950367282642059272) (lf 12685041835) (lf 12685041835)) (node (lf 16711885001) (lf 8707529812508821061644) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028021) (lf 9002839868166017318962) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2751782949) (lf 9150359758868735950864) (lf 2751782949) (lf 2751782949)) (node (lf 869299194305118368) (lf 1062972117538930708) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876611) (lf 10738581518) (lf 876611) (lf 876611)) (lf 14020088513050675216444)))) (node (node (node (node (lf 1204357) (lf 140204578824383) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 94568603549726) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377182341) (lf 129757338665068) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 747685509006147604) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3178813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 532521) (lf 136353669906516) (lf 532521) (lf 532521)) (node (lf 1062963874826322060) (lf 950363987596787772) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9150634525732254580904) (lf 11409817642) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114908697059465) (lf 3195253) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 8855392017465150701620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 828750301493657608) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 8707800041680603316260) (lf 7584211053) (lf 7584211053))) (node (node (lf 123705863954577) (lf 900827139132686376) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311925) (lf 950362884863918092) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826971) (lf 9002749775282748817420) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 130854232637496) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 4630585349) (lf 4630585349)) (node (lf 3020251149) (lf 116559507521576) (lf 3020251149) (lf 3020251149)) (node (lf 57729259986953) (lf 1044951123033391140) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 8707628896098669903892) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835160998084624) (lf 7379472335485979164702) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 8781650092566125297862) (lf 14161526846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 12751994942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 9150539929242110165056) (lf 466997) (lf 466997)) (node (lf 1827033) (lf 7010528434717234380808) (lf 1827033) (lf 1827033)) (node (lf 132507124957392) (lf 114360350015526) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 1135012671898681516) (lf 950350790370050062) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353237) (lf 9002839847275296391180) (lf 16980353237) (lf 16980353237)) (node (lf 136905641238713) (lf 127556100358206) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1062965521677123622) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 114359142055956) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 3473751) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 7379562412976084877352) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540187664) (lf 1062977070374420584) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177957) (lf 6789149506826970382372) (lf 16175177957) (lf 16175177957))) (node (node (lf 86871553228934) (lf 13087604776) (lf 86871553228934) (lf 86871553228934)) (node (lf 136902151184565) (lf 950340894362599432) (lf 136902151184565) (lf 136902151184565)) (node (lf 729173) (lf 130851011411976) (lf 729173) (lf 729173)) (node (lf 68727329300533) (lf 8707746001783609655338) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8412490009117514285188) (lf 138548129792016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650863194270) (lf 14966439950) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033)) (node (lf 17114816747) (lf 129757942218856) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 139650862661696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415693) (lf 1062972119552196658) (lf 14027415693) (lf 14027415693)) (node (lf 132506789404841) (lf 846768000148668454) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927828394321764490) (lf 3211625) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025331) (lf 8855364991469339918380) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 16376389748) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735787) (lf 6936804524210208047140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1288081172555055118) (lf 14228676692) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 16845873323) (lf 1062965519663857672) (lf 16845873323) (lf 16845873323)) (node (lf 761931) (lf 747685508469276684) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 114361155321906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57727112241161) (lf 9150395787665754980368) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 14161182740) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349)) (lf 139105067245757)))) (node (node (node (node (lf 1204359) (lf 1148553160883421374) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 113260301500446) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217785703672605851654) (lf 1728672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 846764700808478740) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 925761) (lf 136354475212896) (lf 925761) (lf 925761)) (node (lf 1695823) (lf 1062965523153518652) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 11946688562) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817677) (lf 3408249) (lf 114909770817677) (lf 114909770817677)) (node (lf 9002857884217955877012) (lf 9298239976024551850036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1062937482117349384) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194665) (lf 8781713118765142343716) (lf 7584194665) (lf 7584194665))) (node (node (lf 123156108132496) (lf 1144008874291871788) (lf 123156108132496) (lf 123156108132496)) (node (lf 1423205656265465908) (lf 1044951121422778380) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 2056395) (lf 6567806579146423091212) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 8707746011679214305340) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 138549740404776) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 1071972720797663268) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 8707664924895688933396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1206973497100812292) (lf 3457353) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16308936883) (lf 8855247890182446678046) (lf 16308936883) (lf 16308936883)) (node (lf 8781650092016033906830) (lf 1062965523690389572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 1062963872007028816) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5704687637) (lf 3473791) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 9298239982621621616704) (lf 8120705081) (lf 8120705081)) (node (lf 1728711) (lf 8707628889501600137224) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 8707664936990316838954) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 1004400582968360974) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 7674692288364302270476) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933496) (lf 114362363281476) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 14161330214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 130851816718356) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3318163) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 9150485872852442087464) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448465) (lf 15570985064) (lf 14027448465) (lf 14027448465)) (node (lf 16175177901) (lf 6567806592340562624548) (lf 16175177901) (lf 16175177901))) (node (node (lf 153937533927444) (lf 13087637548) (lf 153937533927444) (lf 153937533927444)) (node (lf 136352328261812) (lf 1004392885984198664) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901705) (lf 7674485122781442850828) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 8707908131370195288106) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 335911) (lf 7084261372214724771856) (lf 335911) (lf 335911)) (node (lf 4362575929) (lf 950350790772703252) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714764448) (lf 130851279847436) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072701) (lf 134156257230956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4899086345) (lf 3244337) (lf 4899086345) (lf 4899086345)) (node (lf 352271) (lf 131954818023496) (lf 352271) (lf 352271)) (node (lf 14832771269) (lf 950362887816708152) (lf 14832771269) (lf 14832771269)) (node (lf 136905372803301) (lf 1062940782262845478) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3178861) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 8559919828922833928200) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 101166076067876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357615247) (lf 16107462768) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819194011) (lf 1098994316682887176) (lf 12819194011) (lf 12819194011)) (node (lf 1007699) (lf 1062937482385784844) (lf 1007699) (lf 1007699)) (node (lf 9298276040563618513076) (lf 129754318340146) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57728185999397) (lf 9150449830861283524624) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 116009618112550) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7674692289463813898254) (lf 1925351) (lf 1925351)) (lf 1139548161054703836)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 1004396186398179364) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 10738630676) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3506497) (lf 5033287691) (lf 5033287691)) (node (lf 7583670313) (lf 138554572243056) (lf 7583670313) (lf 7583670313)) (node (lf 100949364644900102929465358) (lf 12617146428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1062950677867495480) (lf 16846266603) (lf 16846266603))) (node (node (lf 936828446616682632) (lf 3539321) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4228276263) (lf 8855337980866691924032) (lf 4228276263) (lf 4228276263)) (node (lf 9002984002601856041108) (lf 6936714436824497684488) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 134151425392676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188531856) (lf 954870336271843392) (lf 123158188531856) (lf 123158188531856)) (node (lf 16980123837) (lf 1071979316256817164) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 8707628891700623392780) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 8707908141265799938108) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 10000343173) (lf 10000343173)) (node (lf 4094009381) (lf 109962706092076) (lf 4094009381) (lf 4094009381)) (node (lf 99135754527527676485861384) (lf 14966620196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 8707691946493453205524) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206988890464952324) (lf 3539279) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 1044951125986181200) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429788193594314358828) (lf 1071984265401319528) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 98966046916740) (lf 878294295977984016) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 9150593983432754987092) (lf 4362543157) (lf 4362543157)) (node (lf 2023623) (lf 7674692286165279014920) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 7010609518202224869418) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 98965710602256) (lf 95119098552453) (lf 95119098552453)) (node (lf 516127) (lf 950363984509779982) (lf 516127) (lf 516127)) (node (lf 2089183) (lf 103363488743436) (lf 2089183) (lf 2089183)) (node (lf 1121530463204868280) (lf 8707908152260916215888) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1071979318270083114) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 828752502127525924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 3473761) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 9150666016837537234984) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353743) (lf 1099008065611399276) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484269) (lf 8707628904894762926116) (lf 16980484269) (lf 16980484269))) (node (node (lf 2080595987) (lf 12886237248) (lf 2080595987) (lf 2080595987)) (node (lf 12819341491) (lf 950357387037261832) (lf 12819341491) (lf 12819341491)) (node (lf 14564368585) (lf 6272559594774731063308) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576181) (lf 130853293113386) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1035920284480454790) (lf 8855193839290336739344) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691389089) (lf 950363984912433172) (lf 106115691389089) (lf 106115691389089)) (node (lf 876645) (lf 765699907113009166) (lf 876645) (lf 876645)) (lf 68727329366077))) (node (node (node (lf 92918464454791) (lf 3227955) (lf 92918464454791) (lf 92918464454791)) (node (lf 909351) (lf 116562057658446) (lf 909351) (lf 909351)) (node (lf 14832771213) (lf 1044951124375568440) (lf 14832771213) (lf 14832771213)) (node (lf 128108474212521) (lf 801734202898137130) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957193) (lf 3309933) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447573) (lf 7822284277342989189172) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728707) (lf 8781289765007005958152) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374758) (lf 8560136017098110894116) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 105014166282383) (lf 16912769148) (lf 105014166282383) (lf 105014166282383)) (node (lf 855787295240175770) (lf 116009215295500) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007643) (lf 6567779557548658819084) (lf 1007643) (lf 1007643)) (node (lf 9298276040562678857908) (lf 103366441533496) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7046766601) (lf 9298086833846011674640) (lf 7046766601) (lf 7046766601)) (node (lf 11953940565910645915652) (lf 122607493185586) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 8781505941087655018510) (lf 1990891) (lf 1990891)) (lf 9335178535360133824700))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 9372062961325334003728) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369674949) (lf 116012436684880) (lf 15369674949) (lf 15369674949)) (node (lf 1597603) (lf 8781713106670514438158) (lf 1597603) (lf 1597603))) (node (node (lf 110512261177481) (lf 3424567) (lf 110512261177481) (lf 110512261177481)) (node (lf 532525) (lf 139651802185806) (lf 532525) (lf 532525)) (node (lf 15906611341) (lf 12348710968) (lf 15906611341) (lf 15906611341)) (node (lf 9150666052579048063176) (lf 1044928582776586282) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 88520417992845) (lf 3482023) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 9150485879449511854132) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 747685508200841224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 8707718976887310499876) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843072142) (lf 900827138461597726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372394033306) (lf 1004393985764278284) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810587) (lf 7674584201973245181964) (lf 1810587) (lf 1810587)) (node (lf 1040503) (lf 127555697705016) (lf 1040503) (lf 1040503)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 950363985986175012) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 8707601874500905631764) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3227973) (lf 10403045515) (lf 10403045515)) (node (lf 7583834153) (lf 7600815249972386922526) (lf 7583834153) (lf 7583834153)) (node (lf 114912858267791) (lf 1071972722542493758) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 1062952876890751036) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8855365002464456196160) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 6789149491433807593480) (lf 974919) (lf 974919)) (node (lf 132507124990184) (lf 8560136018197622521894) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 139101174472885) (lf 116009215311886) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843421) (lf 9002812825677532119052) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 130854501072956) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221601413) (lf 3293461) (lf 13221601413) (lf 13221601413)) (node (lf 7315234829) (lf 136350985551916) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 950363986120392742) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 9002857866071852417044) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940485) (lf 3539285) (lf 9731940485) (lf 9731940485)) (node (lf 33538661834789) (lf 7084360464600666636328) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750363153) (lf 1098994321514725456) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 15973220462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116560313360516) (lf 13087522846) (lf 116560313360516) (lf 116560313360516)) (node (lf 8120705081) (lf 1004379691844468744) (lf 8120705081) (lf 8120705081)) (node (lf 6510288981) (lf 114358336749576) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 104465013653546) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125906229502117) (lf 123154966773776) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 1071979316391034894) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 8707745985290935238668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 130855843250256) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 131954281152576) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893197963) (lf 950363986925699122) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 765703206855852070) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 711647915559436422) (lf 3195235) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447603) (lf 8855337969871575646252) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027399313) (lf 15973638254) (lf 14027399313) (lf 14027399313)) (node (lf 7584211023) (lf 8707664933691781955620) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269907) (lf 14227767331) (lf 1269907) (lf 1269907)) (node (lf 12685041819) (lf 950373879711924232) (lf 12685041819) (lf 12685041819)) (node (lf 1117015867454554312) (lf 9002677717688710758412) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905641205973) (lf 101167015591986) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3825541159) (lf 9371720687753653223440) (lf 3825541159) (lf 3825541159)) (node (lf 106115624304800) (lf 1071972719723921428) (lf 106115624304800) (lf 106115624304800)) (node (lf 942147) (lf 8707601871202370748430) (lf 942147) (lf 942147)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1335429) (lf 1148555360443678942) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 98966650126366) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 130856044986478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 765699907515662356) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812293645844612) (lf 3244349) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 335889) (lf 138552693194836) (lf 335889) (lf 335889)) (node (lf 1062970472298791052) (lf 950367286131720252) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9150666052579047833768) (lf 828760198708920370) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114909770817679) (lf 3277173) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857885867424759972) (lf 9298113875234985246772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 846764700003172360) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 114360215797796) (lf 7584211049) (lf 7584211049))) (node (node (lf 123708011454623) (lf 900814494413422636) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311917) (lf 950363984375562252) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728715) (lf 90169349013516) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 134152767569976) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1409392645) (lf 1409392645)) (node (lf 7315234859) (lf 123156577386536) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874309) (lf 1044957720103157796) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 93468420816916) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 14966833214) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 1062957274937262148) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 9298113881832055013440) (lf 8120639541) (lf 8120639541)) (node (lf 1777863) (lf 7231889363602151653384) (lf 1777863) (lf 1777863)) (node (lf 132506990739664) (lf 8781713119864653971494) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1004393985898496014) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 101164465455116) (lf 2072797) (lf 2072797)) (node (lf 136905641107641) (lf 129755123646526) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 7231862348606289805445) (lf 3473689) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723149) (lf 109963242962996) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 1071972720931880998) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 127553281785876) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 8855301938875533361192) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 1071984268823871592) (lf 14027448521) (lf 14027448521)) (node (lf 132507057823917) (lf 8560036937906308562980) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825377289) (lf 11543085091) (lf 3825377289) (lf 3825377289)) (node (lf 136901614280873) (lf 116009215262728) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510288969) (lf 134149546344456) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 107763548586026) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526037914533249156) (lf 139647641436176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 116009215361044) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 127552744914956) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089211) (lf 130857453863016) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4899020807) (lf 3244331) (lf 4899020807) (lf 4899020807)) (node (lf 1062952877763625100) (lf 113263120072776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906463941) (lf 1098994319501459506) (lf 15906463941) (lf 15906463941)) (node (lf 136904835915977) (lf 882796797167697958) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394321764486) (lf 3228009) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996995749) (lf 9150512896649229615148) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353737) (lf 5239505895649074839560) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 8560118002699601379364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1288081174635470874) (lf 15033172003) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 12819259563) (lf 1062972116733624328) (lf 12819259563) (lf 12819259563)) (node (lf 1007709) (lf 765699906978791436) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 127555295051826) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825541157) (lf 9297969740255699828752) (lf 3825541157) (lf 3825541157)) (node (lf 581699) (lf 14966489108) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 93468018163726) (lf 1990885) (lf 1990885)) (lf 139104664527037)))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 116558836432926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893181639) (lf 1826976) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 1044923084413141012) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 925713) (lf 138553498501216) (lf 925713) (lf 925713)) (node (lf 61028331806735) (lf 1062972120223285308) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255283307) (lf 846777895753318456) (lf 8255283307) (lf 8255283307))) (node (node (lf 114909770817673) (lf 3424633) (lf 114909770817673) (lf 114909770817673)) (node (lf 9002857885867424645268) (lf 9298276004821570879540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 1098966279136378888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194641) (lf 9003074047650059616292) (lf 7584194641) (lf 7584194641))) (node (node (lf 123158188531870) (lf 954870335466537012) (lf 123158188531870) (lf 123158188531870)) (node (lf 1423205656064065580) (lf 1062965519932293132) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1663131) (lf 6789167508031340363788) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 107764756545596) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 139649252048936) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 1071979317867429924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 9002812830075578630164) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133602810945683) (lf 9150395795362336374814) (lf 133602810945683) (lf 133602810945683)) (node (lf 1712209) (lf 1062972120760156228) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 1098992669026058320) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 466985) (lf 9372026958916594040896) (lf 466985) (lf 466985)) (node (lf 2023635) (lf 93467615510536) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 97867943788586) (lf 16846332147) (lf 16846332147))) (node (node (lf 88255274414891845003001860) (lf 86871082516496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 950360685974847502) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 8560136003903971360780) (lf 778271) (lf 778271)) (node (lf 1121531563521802424) (lf 127556503011396) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 4764803079) (lf 4764803079)) (node (lf 103915460059277) (lf 131953475846196) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262138234951729288) (lf 14966636582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 134150351650836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301854223) (lf 3375457) (lf 5301854223) (lf 5301854223)) (node (lf 64325524332597) (lf 9371873823335123632168) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709085573321) (lf 15571083368) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980484325) (lf 6789167521225479897124) (lf 16980484325) (lf 16980484325))) (node (node (lf 1261056277933621256) (lf 12080930868) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 136351858458792) (lf 950350789967396872) (lf 136351858458792) (lf 136351858458792)) (node (lf 729161) (lf 8781289767206029213708) (lf 729161) (lf 729161)) (node (lf 136905641320661) (lf 127554758180906) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 127004935774343) (lf 9297870661063897497616) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702584) (lf 950357387842568212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714698912) (lf 134149814779916) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68727732084845) (lf 134156391448686) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40134926016521) (lf 3260721) (lf 40134926016521) (lf 40134926016521)) (node (lf 909355) (lf 136352864600136) (lf 909355) (lf 909355)) (node (lf 15906513093) (lf 950363987328352312) (lf 15906513093) (lf 15906513093)) (node (lf 132506789388489) (lf 1071947981517602854) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 3195245) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573477) (lf 9150666019036560490540) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609906933904) (lf 76974940848136) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773485263) (lf 7010609514903689986084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 105014166282395) (lf 16107724912) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845889707) (lf 14161084424) (lf 16845889707) (lf 16845889707)) (node (lf 679963) (lf 10738565132) (lf 679963) (lf 679963)) (node (lf 9298276040563618382004) (lf 130853829984306) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 57727112224777) (lf 9298023783451228373008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 122606687879206) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 8560136005003482988558) (lf 1990887) (lf 1990887)) (lf 1139548161054703804)))) (node (node (node (node (lf 1597579) (lf 3260675) (lf 1597579) (lf 1597579)) (node (lf 10994736873683535806474) (lf 138549069316126) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893165191) (lf 950357388916310052) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 6272631656766815633428) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 4362444817) (lf 139654083887216) (lf 4362444817) (lf 4362444817)) (node (lf 100949364644900102929432590) (lf 14161510460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 12349341752) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155233932) (lf 3187075) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1396149973103820838) (lf 9298059838636526469184) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 9003002017000365523092) (lf 8560027915313891016712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 8707628905994274553894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 1098994316951322636) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 9002776796880513089548) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466033208) (lf 127555966140476) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 113261241024556) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 1004396186532397094) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 9002839851673342902292) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3293521) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538930286643) (lf 8855301933377975222302) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192783) (lf 1062965524495695952) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 1099005863165591656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 116558232961156) (lf 878307490117713936) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023605) (lf 9150666041026793046100) (lf 66524816023605) (lf 66524816023605)) (node (lf 1630359) (lf 8707709954294892953608) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 8560136020396645777450) (lf 16846315699) (lf 16846315699))) (node (node (lf 125905692598437) (lf 105562780467216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1040447) (lf 1004407180038225934) (lf 1040447) (lf 1040447)) (node (lf 1826975) (lf 8707718963693170966540) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 8781695128555888640080) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 109964048269376) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695947) (lf 14161362986) (lf 1695947) (lf 1695947)) (node (lf 108807751488355205487820840) (lf 846766900637040676) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113809185431687) (lf 3490145) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661720085) (lf 9298239969427482083368) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573265) (lf 1099008066416705644) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368016167084) (lf 9002776810074652622884) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080595979) (lf 13087801408) (lf 2080595979) (lf 2080595979)) (node (lf 12819341483) (lf 950360685572194312) (lf 12819341483) (lf 12819341483)) (node (lf 16711885013) (lf 6567707499954620760076) (lf 16711885013) (lf 16711885013)) (node (lf 134706483601589) (lf 134151828045866) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1035920284480454790) (lf 9150341744470226436112) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557171361) (lf 950367283447365652) (lf 106115557171361) (lf 106115557171361)) (node (lf 942181) (lf 801728704132038670) (lf 942181) (lf 942181)) (lf 68726792364093))) (node (node (node (lf 110510650499207) (lf 3277107) (lf 110510650499207) (lf 110510650499207)) (node (lf 516111) (lf 123159127523406) (lf 516111) (lf 516111)) (node (lf 15906513037) (lf 1062965522885083192) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803273) (lf 828755800662409258) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361882121) (lf 3342701) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859493557) (lf 8265006135112823734324) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 78074452492296) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796814) (lf 8707709969688055742500) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 105014031999119) (lf 16912449603) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004373065187498) (lf 122606285062156) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 6789140486433576091660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 104465953177656) (lf 2023543) (lf 2023543))) (node (node (lf 101716168335525) (lf 9371873810140984098832) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295834821) (lf 116010826072120) (lf 14295834821) (lf 14295834821)) (node (lf 1925315) (lf 104463134605326) (lf 1925315) (lf 1925315)) (lf 1139544861982818492))))) (node (node (node (node (node (lf 1106053) (lf 14093884494345342271550) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 9372080975723843518480) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295801989) (lf 127557510103144) (lf 14295801989) (lf 14295801989)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756683911430455428) (lf 3506487) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 368657) (lf 123159530176596) (lf 368657) (lf 368657)) (node (lf 1062970472298791108) (lf 14161477688) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052579048063144) (lf 1062942981286101034) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059469) (lf 3506545) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 9298059832039456702516) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 765699906710355976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 104464611000356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 1004396184787566604) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8560027917512914272268) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 9003074058645175894072) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 3020251173) (lf 109962437656616) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874311) (lf 950367284521107492) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9002749779680795328532) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3260741) (lf 11476787339) (lf 11476787339)) (node (lf 7583637521) (lf 8264898036627138740254) (lf 7583637521) (lf 7583637521)) (node (lf 131405666967695) (lf 1071979319612260414) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 12617777212) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 9298086860234290741312) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856315781190) (lf 7010510420318724866056) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1085498367919587536) (lf 103365233573926) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368227) (lf 1117009268907638868) (lf 1368227) (lf 1368227)) (node (lf 139101174472877) (lf 122606285078542) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980386013) (lf 97865930522636) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554745) (lf 134153036005436) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 11074183301) (lf 11074183301)) (node (lf 33538124849165) (lf 138550008840236) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 1044951123167608870) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 103364025614356) (lf 16577847527) (lf 16577847527))) (node (node (lf 11611021453) (lf 3359063) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834773) (lf 7822230227550390878248) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843385361) (lf 14161674320) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906726061) (lf 16375873652) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 11275624488) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 950337595827666952) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 127552476479496) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867061) (lf 7674728333653995716650) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6641602578041397330052) (lf 131951059927056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117023) (lf 1098994317085540366) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 107761535320076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072827) (lf 134154378182736) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 136352327729216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415749) (lf 1044951123972915250) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803303) (lf 801732003874881574) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600770206283894702214) (lf 3228003) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 9150485875051465343020) (lf 101716973740197) (lf 101716973740197)) (node (lf 16175079633) (lf 15973736558) (lf 16175079633) (lf 16175079633)) (node (lf 8523735143) (lf 9002812838871671652388) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269899) (lf 14228414548) (lf 1269899) (lf 1269899)) (node (lf 16845873331) (lf 1044951121154342920) (lf 16845873331) (lf 16845873331)) (node (lf 778333) (lf 81373255860236) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 9002857882564526833714) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2751782921) (lf 7084360451406527102992) (lf 2751782921) (lf 2751782921)) (node (lf 106115624272032) (lf 1098994317488193556) (lf 106115624272032) (lf 106115624272032)) (node (lf 106994141370981130044981282) (lf 8707610878401625505806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14020088509751603462204)))) (node (node (node (node (lf 1597573) (lf 1148555360443547838) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 105563719991326) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 130856850292846) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 801728704534691860) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294115631238) (lf 3277117) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 925737) (lf 139652204838996) (lf 925737) (lf 925737)) (node (lf 1062970471896088716) (lf 950373883201585212) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9150666052578913616040) (lf 1044932980823097394) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857885867424759956) (lf 9298167918430513791028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 936836692550746120) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 8707908128071660404772) (lf 7584211025) (lf 7584211025))) (node (node (lf 123708011454609) (lf 900827139401121836) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570810925) (lf 1004407179904008204) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056403) (lf 8781397853597086302220) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 8707718990081450033212) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 131952670539816) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 1062965521542905892) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 6789203541226405904404) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 11289920812058490978322) (lf 9150359766565317345310) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092566125297806) (lf 950373883738456132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 13154648132) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 9298167925027583557696) (lf 4362543145) (lf 4362543145)) (node (lf 2023641) (lf 7674611221371986198536) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 129753513033766) (lf 7852679219) (lf 7852679219))) (node (node (lf 88253503491431971867082756) (lf 1144046259834699888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 1004396184921784334) (lf 532543) (lf 532543)) (node (lf 794719) (lf 7010609501709550452748) (lf 794719) (lf 794719)) (node (lf 136904835801273) (lf 130854635290686) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 113261777895476) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769540) (lf 1071979318001647654) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 9003074038853966594068) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080514063) (lf 3539287) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412501) (lf 9150449844055423057960) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206735) (lf 1071984269629177960) (lf 15101206735) (lf 15101206735)) (node (lf 16980517101) (lf 9002758795676143108132) (lf 16980517101) (lf 16980517101))) (node (node (lf 153935386148872) (lf 11544059948) (lf 153935386148872) (lf 153935386148872)) (node (lf 136902151184553) (lf 122606285029384) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120967257) (lf 720654015100207116) (lf 8120967257) (lf 8120967257)) (node (lf 112434528969722038816768052) (lf 8560226092389193351210) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592317) (lf 122606285127700) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764496) (lf 9003074034455920082956) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056435) (lf 134155988795496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4899020805) (lf 3260715) (lf 4899020805) (lf 4899020805)) (node (lf 352295) (lf 116561655005256) (lf 352295) (lf 352295)) (node (lf 13624713357) (lf 14161428530) (lf 13624713357) (lf 13624713357)) (node (lf 136904835915945) (lf 936839992696242214) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927828394254614662) (lf 3309929) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995733) (lf 8265096202707324796972) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085524113) (lf 720652915320127496) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735783) (lf 8707691955289546227748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1288081174635470862) (lf 15033720928) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819259547) (lf 1071972718918615048) (lf 12819259547) (lf 12819259547)) (node (lf 761883) (lf 846764700271607820) (lf 761883) (lf 761883)) (node (lf 139104664330421) (lf 8781713126461723738162) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2751766537) (lf 7379562399781945344016) (lf 2751766537) (lf 2751766537)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7010591488410552565774) (lf 1876163) (lf 1876163)) (lf 139104664395965)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 123155906297886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503794375) (lf 950350791846445092) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1062937482922655764) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 4362444841) (lf 139653010145376) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644900102929465414) (lf 1071972722408276028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 855785095008075832) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3449251) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825623079) (lf 7600959383852160712768) (lf 3825623079) (lf 3825623079)) (node (lf 8117540287063797563540) (lf 10738532360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161873) (lf 129753378816036) (lf 7584161873) (lf 7584161873))) (node (node (lf 1008911880453079184) (lf 1116999922052169780) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953559221) (lf 1062972117002059788) (lf 12953559221) (lf 12953559221)) (node (lf 2056347) (lf 6936741460621285212172) (lf 2056347) (lf 2056347)) (node (lf 66528306077753) (lf 8707800054874742849596) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 98967589650476) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 1098994318561935396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 97866467393556) (lf 7449944167) (lf 7449944167))) (node (node (lf 1206988890464952330) (lf 3440975) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 16308920467) (lf 9297969747952281223198) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412361) (lf 1098994320709419076) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788193594314407980) (lf 13959954512) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639529) (lf 9298276011418640646208) (lf 8120639529) (lf 8120639529)) (node (lf 1728663) (lf 9002839845076273135624) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 8707691958588081111082) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 92368640737296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 1004403881503293454) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 8707709956493916209164) (lf 1843423) (lf 1843423)) (node (lf 9187586568371679461560) (lf 129755526299716) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 136351522422836) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769480) (lf 1004410480452206634) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 765702107344224292) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81605370651179753903570950) (lf 3408225) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339638464533) (lf 8855392010868080934952) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 1071986467847127148) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590573) (lf 6936741473815424745508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 153937533927432) (lf 13087703092) (lf 153937533927432) (lf 153937533927432)) (node (lf 136352328261800) (lf 1004393985495842824) (lf 136352328261800) (lf 136352328261800)) (node (lf 991321) (lf 78074720927756) (lf 991321) (lf 991321)) (node (lf 136905641320629) (lf 9003074050948594499626) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 92370185240710) (lf 9371657637358869921808) (lf 92370185240710) (lf 92370185240710)) (node (lf 106115691421881) (lf 950360686377500692) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976446263456) (lf 720657313769357326) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 68727732084797))) (node (node (node (lf 4899282953) (lf 3309873) (lf 4899282953) (lf 4899282953)) (node (lf 516135) (lf 138551887888456) (lf 516135) (lf 516135)) (node (lf 14027366541) (lf 950367285863284792) (lf 14027366541) (lf 14027366541)) (node (lf 132506789388457) (lf 1098969579281874982) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973577) (lf 3244397) (lf 1140973577) (lf 1140973577)) (node (lf 134702322573461) (lf 9372026947921477763116) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 720654014831771656) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 7231970443788607258660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521357582479) (lf 16644333688) (lf 88521357582479) (lf 88521357582479)) (node (lf 12013887643) (lf 14966390792) (lf 12013887643) (lf 12013887643)) (node (lf 1007691) (lf 6125057699778824273932) (lf 1007691) (lf 1007691)) (node (lf 9150688575524852891828) (lf 134152364916786) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825541129) (lf 9371810759746200797200) (lf 3825541129) (lf 3825541129)) (node (lf 11953940559313576148996) (lf 122606956314666) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 8707709957593427836942) (lf 1892547) (lf 1892547)) (lf 1139548161054572732)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 139648580960286) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 950360687451242532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 6567779561946705330196) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 7583834157) (lf 138555109113976) (lf 7583834157) (lf 7583834157)) (node (lf 100949364644899552838074382) (lf 12617244732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 882808891795603516) (lf 15906726059) (lf 15906726059))) (node (node (lf 936836693155233928) (lf 3219847) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1396180759832100914) (lf 9371846814931498893376) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 778329) (lf 8707601867903835865096) (lf 778329) (lf 778329)) (node (lf 132507192074449) (lf 93469628776486) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 14161117196) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 93467883945996) (lf 8389402717) (lf 8389402717)) (node (lf 113643491687329514818043960) (lf 8781713131959281877052) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 116559775957036) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614601) (lf 950357389050527782) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 101165002326036) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940491) (lf 3375445) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579237) (lf 8855364983772758523934) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412305) (lf 1062972121565462608) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177963) (lf 15570567272) (lf 16175177963) (lf 16175177963))) (node (node (lf 116560313360530) (lf 1080971122617221136) (lf 116560313360530) (lf 116560313360530)) (node (lf 8120639541) (lf 9298239993616737894484) (lf 8120639541) (lf 8120639541)) (node (lf 2023575) (lf 103363220307976) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 8707709972986590625834) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517145063557) (lf 109960827043856) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 1044957718626762766) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 104463000387596) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 127557308317776) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 113262583201856) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 14966669354) (lf 1925323) (lf 1925323)) (node (lf 108807456308923179341512744) (lf 1062939682751217700) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299813) (lf 7379508371979579588652) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595473) (lf 15839420524) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 93469494558756) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 13423108168) (lf 10671579283) (lf 10671579283)) (node (lf 12819341467) (lf 950362884595482632) (lf 12819341467) (lf 12819341467)) (node (lf 15101272265) (lf 6789068428839538032652) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 6936804531906789441586) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 126455045701766) (lf 7600833256674315042832) (lf 126455045701766) (lf 126455045701766)) (node (lf 869299194305118368) (lf 1044951121959649300) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876647) (lf 936836692953399310) (lf 876647) (lf 876647)) (lf 14020088513050675347548))) (node (node (node (lf 110512261111943) (lf 3309875) (lf 110512261111943) (lf 110512261111943)) (node (lf 909375) (lf 131955220676686) (lf 909375) (lf 909375)) (node (lf 15906611397) (lf 1062972119954849848) (lf 15906611397) (lf 15906611397)) (node (lf 136905372803241) (lf 846770199171924010) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 8855301945472603127860) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 7674512142180183867400) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374734) (lf 8781496945983028166692) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004373065187482) (lf 950349690724188172) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810643) (lf 6936714439023520940044) (lf 1810643) (lf 1810643)) (node (lf 8523817079) (lf 107764488110136) (lf 8523817079) (lf 8523817079))) (node (node (lf 92919941079177) (lf 9150539902853831098384) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369576645) (lf 116011094507580) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 107761669537806) (lf 1925283) (lf 1925283)) (lf 2089087))))) (node (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 92369580261406) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369543813) (lf 129756533358700) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 738678309751390228) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3522871) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 925741) (lf 131955623329876) (lf 925741) (lf 925741)) (node (lf 990906280788394124) (lf 14966784056) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8855486620552901755048) (lf 1098971778305130538) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520417992841) (lf 3178869) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 9298086853637220974644) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 801728703729385480) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946257) (lf 107763145932836) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106113677910161) (lf 810740302842593320) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977645) (lf 950360685840629772) (lf 35738221977645) (lf 35738221977645)) (node (lf 2056415) (lf 8707601870102859120652) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 129754720993336) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 4094009387) (lf 113260972589096) (lf 4094009387) (lf 4094009387)) (node (lf 44535120453641) (lf 950373881590972452) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 90169885884436) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 7583834129) (lf 9371702681051725103134) (lf 7583834129) (lf 7583834129)) (node (lf 131405532717199) (lf 12751364158) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 1062953976402378814) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 8265096213702441074752) (lf 3825639465) (lf 3825639465)) (node (lf 1777875) (lf 8560036922513145774088) (lf 1777875) (lf 1777875)) (node (lf 132507124990160) (lf 104464745218086) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 139100905971885) (lf 950349690858405902) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810645) (lf 8707691942095406694412) (lf 1810645) (lf 1810645)) (node (lf 136905641238745) (lf 114361960628286) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 139649520484396) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 1044957720237375526) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 104463537258516) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 3424599) (lf 11610988677) (lf 11610988677)) (node (lf 64325524299827) (lf 9297969753449839362088) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192721) (lf 1062977069569114216) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 6272640672762163413028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 11274838056) (lf 10671546503) (lf 10671546503)) (node (lf 106115288703145) (lf 1004380791356112904) (lf 106115288703145) (lf 106115288703145)) (node (lf 8120901717) (lf 129751499767816) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 8560172049193664806954) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8412526040113757855906) (lf 136349106503696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 14161133582) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 8560226075896518934540) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816755) (lf 8781713156148537688168) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 138551351017536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906513099) (lf 1062965522482430002) (lf 15906513099) (lf 15906513099)) (node (lf 132506789404873) (lf 828753601639153702) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927820697673220230) (lf 3309923) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 9371846803936382615596) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206673) (lf 16376291444) (lf 15101206673) (lf 15101206673)) (node (lf 8523735119) (lf 97867541135396) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (node (lf 12684976283) (lf 1044957718224109576) (lf 12684976283) (lf 12684976283)) (node (lf 761939) (lf 738678309214519308) (lf 761939) (lf 761939)) (node (lf 136905641074869) (lf 103366038880306) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7046766631) (lf 8855247882485865283600) (lf 7046766631) (lf 7046766631)) (node (lf 106115490054304) (lf 9932791828) (lf 106115490054304) (lf 106115490054304)) (node (lf 1892581) (lf 8781397854696597929998) (lf 1892581) (lf 1892581)) (lf 139105067245805)))) (node (node (node (node (lf 1138823) (lf 1148555359906676926) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 109961766567966) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302198343) (lf 134154579869812) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 828750302298963988) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294115631236) (lf 3309885) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 532497) (lf 131956428636256) (lf 532497) (lf 532497)) (node (lf 1062970472298741900) (lf 1044951124644003900) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1925227) (lf 1098976176351641650) (lf 1925227) (lf 1925227))) (node (node (lf 114908697043081) (lf 3375481) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 9150666023434607001652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 1044923083607834632) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695761) (lf 127554355527716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105563922088080) (lf 1008913530458210348) (lf 105563922088080) (lf 105563922088080)) (node (lf 1423172670715232300) (lf 950373879980359692) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1728667) (lf 91268860657676) (lf 1728667) (lf 1728667)) (node (lf 1144050661371822310) (lf 104466221613116) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 136350717116456) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1062972118612672548) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 6936777493816350752788) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 3424585) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 7379508364282998194206) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 1044951125180874820) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930605) (lf 1044949473497514064) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5704425477) (lf 3441023) (lf 5704425477) (lf 5704425477)) (node (lf 532537) (lf 9150666030031676768320) (lf 532537) (lf 532537)) (node (lf 1777815) (lf 8560054936911655288840) (lf 1777815) (lf 1777815)) (node (lf 7986896947) (lf 130853024677926) (lf 7986896947) (lf 7986896947))) (node (node (lf 88255274414894044227608610) (lf 1135043458626453624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 950357387439915022) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 7231970430594467725324) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 134153170223166) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 116560312827956) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 1098994318696153126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3359067) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538930286629) (lf 9298023796645367906344) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948559) (lf 1099005866588143720) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 91270471270436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 153937533632520) (lf 11543273516) (lf 153937533632520) (lf 153937533632520)) (node (lf 105565532881064) (lf 950349690455752712) (lf 105565532881064) (lf 105565532881064)) (node (lf 794713) (lf 6124958620587021942796) (lf 794713) (lf 794713)) (node (lf 112434676543674628493180980) (lf 114360618450986) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1368103) (lf 6641539514444890226704) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 950349691261059092) (lf 4362592313) (lf 4362592313)) (node (lf 8302034753247350751392) (lf 129751768203276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056427) (lf 130857722298476) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2751602697) (lf 3211569) (lf 2751602697) (lf 2751602697)) (node (lf 516139) (lf 123158724870216) (lf 516139) (lf 516139)) (node (lf 15906463885) (lf 14966734898) (lf 15906463885) (lf 15906463885)) (node (lf 128108608430249) (lf 1044926383753330726) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 8855392013067104190508) (lf 134702859460787) (lf 134702859460787)) (node (lf 132505178546321) (lf 7674476113383164837896) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058063) (lf 9002839860469435924516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16845889715) (lf 1071979315988381704) (lf 16845889715) (lf 16845889715)) (node (lf 680011) (lf 936836692819181580) (lf 680011) (lf 680011)) (node (lf 9298276040563618513108) (lf 9003074055346641010738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7046766629) (lf 8855301925681393827856) (lf 7046766629) (lf 7046766629)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 101164599672846) (lf 1876131) (lf 1876131)) (lf 139104127525053)))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 131951999451166) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512007) (lf 1004393987374891044) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1098966279941685268) (lf 7852564549) (lf 7852564549))) (node (node (lf 1812062219) (lf 3440961) (lf 1812062219) (lf 1812062219)) (node (lf 3020234769) (lf 136355548954736) (lf 3020234769) (lf 3020234769)) (node (lf 100948774286038799349235726) (lf 1098994320172548156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1044936279357980728) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228325415) (lf 7822320312737077985344) (lf 4228325415) (lf 4228325415)) (node (lf 9003002018649834406036) (lf 6125057697579801018376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 130852890460196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1008911880453079184) (lf 1135014320561684532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953559213) (lf 1071972719187050508) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 7010528436916257636364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 114361826410556) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 14161313828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 6936804515414115024916) (lf 7047274567) (lf 7047274567))) (node (node (lf 1206988890263601156) (lf 3457359) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1089970077883973778) (lf 7600923336363444011038) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62127843434569) (lf 14161576004) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429788191944845590572) (lf 1062977066146562152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283269) (lf 13087408144) (lf 117110136283269) (lf 117110136283269)) (node (lf 991289) (lf 9372062987713613070400) (lf 991289) (lf 991289)) (node (lf 2023647) (lf 101164197019656) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 101166478721066) (lf 16846348531) (lf 16846348531))) (node (node (lf 99517413531813) (lf 94567664025616) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823350956063) (lf 950362884998135822) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 9002857861673805905932) (lf 1827023) (lf 1827023)) (node (lf 1121531562716496056) (lf 130855037943876) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1062972119015325738) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 801730904363253796) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87420906365067) (lf 3440993) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 9150539916047970631720) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858284177) (lf 1071986468652433516) (lf 114912858284177) (lf 114912858284177)) (node (lf 15906676909) (lf 7010528450110397169700) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 12885426211) (lf 1269787) (lf 1269787)) (node (lf 1116998273120764072) (lf 1004396184519131144) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101272277) (lf 720657313635139596) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 129753781469226) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 126455112851618) (lf 7084306408210998558736) (lf 126455112851618) (lf 126455112851618)) (node (lf 106115691421857) (lf 950362885400789012) (lf 106115691421857) (lf 106115691421857)) (node (lf 843877) (lf 747685508603494414) (lf 843877) (lf 843877)) (lf 68727732019261))) (node (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 319503) (lf 139651399532616) (lf 319503) (lf 319503)) (node (lf 15906611409) (lf 950373882933149752) (lf 15906611409) (lf 15906611409)) (node (lf 136904835899561) (lf 11141382182) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957263) (lf 3260781) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 9372062976718496792620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745107) (lf 6936615357632695353352) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 7674692301558441803812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014166282391) (lf 16644595832) (lf 105014166282391) (lf 105014166282391)) (node (lf 16845791403) (lf 1004380791624548364) (lf 16845791403) (lf 16845791403)) (node (lf 614427) (lf 6272631652368769122316) (lf 614427) (lf 614427)) (node (lf 9298262528114529304756) (lf 9002857885863061717048) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7046897705) (lf 9150485859658302554128) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 116010423418930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 103363622961166) (lf 1892515) (lf 1892515)) (lf 1139548160517701820)))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 94569274638376) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 950362886474530852) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 6789140490831622602772) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3178821) (lf 11476770955) (lf 11476770955)) (node (lf 7583670289) (lf 139654620758136) (lf 7583670289) (lf 7583670289)) (node (lf 131405666967755) (lf 14966816828) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 936852087324147772) (lf 16846282987) (lf 16846282987))) (node (node (lf 936836693155217544) (lf 3375485) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1396180759429398566) (lf 7822347334334842257472) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 729159) (lf 90169080578056) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 8560118003799113007142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352291) (lf 1144021520621748288) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 14966423564) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 6789203536828359393292) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 9003074060844199149628) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 123156845821996) (lf 4094009357) (lf 4094009357)) (node (lf 128106595147913) (lf 950360687585460262) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 7010609506107596963860) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988683) (lf 3391829) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579221) (lf 9298086841542593069086) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434513) (lf 1071972723750453328) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873069) (lf 1071986464424575084) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087049461892) (lf 1135014318145765392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 9298276037806919712880) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 104462731952136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 103365502009386) (lf 2007157) (lf 2007157))) (node (node (lf 125906229469349) (lf 113259361976336) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 1062972117136277518) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 7674728317161321299980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 8781713142954398154832) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 116561118134336) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663115) (lf 950360688390766642) (lf 1663115) (lf 1663115)) (node (lf 108807751456828358694338600) (lf 1098968479770247204) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955787) (lf 3539297) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299797) (lf 9150395803058917769260) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101206729) (lf 15839518828) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574799) (lf 6789203550022498926628) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579275) (lf 13423370312) (lf 10671579275) (lf 10671579275)) (node (lf 16845889725) (lf 950363984107126792) (lf 16845889725) (lf 16845889725)) (node (lf 16711950553) (lf 6936642381429482881036) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 8707691962986127622194) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1384489) (lf 8855211853688846254096) (lf 1384489) (lf 1384489)) (node (lf 106115624304824) (lf 1062965520469164052) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 1071944681774759950) (lf 942187) (lf 942187)) (lf 14020088513050675347516))) (node (node (node (lf 92918464454789) (lf 3326259) (lf 92918464454789) (lf 92918464454789)) (node (lf 909327) (lf 136353267253326) (lf 909327) (lf 909327)) (node (lf 14832672909) (lf 1071972722139840568) (lf 14832672909) (lf 14832672909)) (node (lf 132506789159081) (lf 882798996190953514) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435957257) (lf 3375473) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025317) (lf 9150449850652492824628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341966) (lf 9002857874867945439268) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 8191210140627843104918) (lf 17046986878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004373065121946) (lf 1004392886252634124) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810635) (lf 7010501415318493364236) (lf 1810635) (lf 1810635)) (node (lf 991351) (lf 9002947957855609290808) (lf 991351) (lf 991351))) (node (node (lf 128104447402149) (lf 9298239956233342550032) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495621) (lf 122608164274236) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 114358739402766) (lf 1990851) (lf 1990851)) (lf 14093884496544902529118))))))
set_option maxRecDepth 524288 in
private def p36998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f6163892b11020c72870c3b121c243b289dc279064144e62dc83c502fe1654406510ba216214289bc4a50df544d63e487c70c0944ce27d87c70e7944c62dc87cb078e204a897c0dd095544b627b85a70a2d44ae27b8516a2530fec289512789a2116c24345c58b3a16b4469891f0b8a1c4c3f151258c3a1b6a891c4f70a25448646e88daa23f103c2a584b50b5e16742e18f2911a609dc49588b309353fc67f88150a23b0d3c74d511b865e0f4a047c147082e14fa046c08d000a023a88cc5a50fe942e633890b88f7318f430e87b8a22f16cc066816ca22b13942e651138eaa1d9430251118f0e16e43a8875d0f7e202c887c6e90dda1812886c5ad220e3f82868c38921a1442e49588d2a2131dec3db510791a64416495885102d522fe19c88bea18f152427a90c6910f227444351039fc244061e990ff91b6237444c48bf89ea15240988151108a211c495892310a222fc0b5856d0a0943f62b0867b0f6d43ee2da855f21a543e646990f7925624a287ac7bd1fc2234c495892921d143ce3e290f18b561b343fb50ef8f7a43b62d8878307622002875c8d31fc143a62d88783077a2002873c3bf02d543962a785c2a1c72004870c9291256224c1e950df8dc2200a86ec3b70b66167485390cb1242148449188d50b85436e3c183b1219542fe2da90bea1b33ffc3f050d79246248286ac8c111ba249c3f050d38b461742868c7e11ffe3f82867c4f50a861414866d0031fc1432e2d887bd214e2004864c921124624b2863c50502a2431645f8923108d430e3e58787218316e41e1880ca17f157c85950bd8c7a202a85dc7e10b863ffe7ff8920a1731e1c2dc86650c0a1f24374880aa16f13dc3b190050c0942d63a8875d0c09216646e8858a16716942e850b18f3642be46d88dd122d42b61e990ab90a224ac44950a98b721e1c40650a78f7a1f82694c5b51a5142962ad87b2836300d40d850a38b4e0fec28a50a1868615540aa509f813e408284ec64d0c9614fa84dc6a30df142668408735003e18120edc1a50c9a076a84bc917109b23744265095813e0322849c62b0a221de2848c61d0d09423e30f868491f723ec42f50578c921be2430c38f20ae2182247c6490d46123c0ee508d8c561dc2845c69704d14056295852d2029223647e888ca11318f437c50878b42145a842c5610d021ed2841c0a504410fe61f483f8a10306a41748735056d229e46888a6a0ff11bc2418596a0fb1fac1d4507b824e41e601f8138a0ef11fc2cb506f8e0a41ba824c705209141d620b8020a0e70fa428083f6a0e3066c30c82dd035d41be34886b0a0db024c07980aea0d7187c3435069808e14440a047b98e321a1a0edc06503b51ec63d8852d0f7123ae48688eaa0cf1a5c36d506582ca058c0104833923a20ca831c5ab0fe94186495890ea0bf17e437c4815902a000a82ec05f044217c40ee505b82c60df282cc6290db5415e486888aa0ab1c2c32d5053921a23d2484c909123a23a2828c3e90c2e14041fc504f8346011418181cca09b11f4235859690ef246c43b484f82aa209e413884ea097164424550498d2218d435888f18bca23c448d88e08fe71fcc2c087faa08f019429f490b8c7a1a1a452c63d0d0920761f483f90e9e229447e890a8e9b1cb4452881d12160cdc3a650458346010412c81c4a087017c0ec5041906623ee48e886e9047208c47d503f812a407c10d503d8346012431781caa07718441f4802f07f21d2c35b469b8d321a6c2cb50398d2e1be281bc1a30c5a1cd40e68009056d40d639a8770a067001400381d90be20882483c8771236241a818c69d044121ee40e887a906321a4418484387da0124317840a904320844214869923621a2247c00f04411226247857f091140be22f848aa05b23e441cc8d1107140ae41a9029921a228a813c1a3009218bc0e4502591ea408e486886091cb185401881b49033206447285e4a0431a8c110501f8d6621a448d88f09a5316842ab85ce81d724ac42840e981d2003c07549fd93d227f43a58a009a4b34947e64ad993d201c45814ac19582195c5724ad595b62b643a18ad49a4b3f443828fd29a43349469082751a513496136826f1a49407610a820f0c461a0a80dc7350c3e1dba80cc6490d2e1c0280bc913122a225a80ac5b50b96202c2c884a8904b245c412884d02a522c648188b08d1b16d42ae84ed0b9d1a2e34685e70d15404e2da84f70aae14fa68dc1e703c2346a808c5b50abe17427fdc5b5099a116c25544478b6e3fea21dc447087614fa807c6a30df540363528220a0170e04804c7cf0f9a1812803cfeb030a115e0af802088a3115c2958450a00b1a8434f8596a0072354331c923117d198633185d70cc140060af80aa9fff248c46a4ff98aba16d42698ff90afe17327fec5b70826116c26584aa9ff7104c2574ff9882616d426984aa9fef1f2c4074ff58b6a137c2d185cc9fe71f143fc46ff88b6121237ec6ff0be21bf27f8c851125621127f7c8011fdb216446e893286f71a9c2cb437986f616541bc4feb828a05740c24fe98c3e1a0a7f3c6c10dab1b4c30246c38d861b543024fe582c205fa7f1c555066e1e6a2b2c3af02d5147627a851d0aca14127f0c5ad0a86166c2e14fdf865e0ca457f4fdd8a9e16fa7edc09d0142165a7ecc5fd0bd201140e64fd7824e0ada7eac19b0361) (ReplayFast.packedGroup 6 0x16c43ff48078b62201a24ec5af0939126e2d7849a892b16bc24a44998b5e12620d9c19b036506b60cd81ac9037237440d4817921a205a415c90d1055232648e88c891432474450485f923a217a467c91d11e522ae48a88aa919b2454489457b925615ea448c89111dd22a644888a88823234420848bb91a222ea416c8d11059210647e88408bcb246c2f248159236205241ec91b1079179647085e49197239c2f248c991c617922bdc8cf0af514964648524918f233429248ab918e149240dc8cb0a49104645584108007206c0014817902e000a2dfc5ad0b7d48b62a785c18b5a1702094c2e90e6a04a415b50a38ab2169c85148058b6220127f1c77f1fc515962d985648a2716a428950bd8b7242f28a6c5b5229948ae0c69194a16716e4859505180664142841c1a72105410e0d29042a13f069c84f503785e640da914c649201d40360d3900c9fef16e47fb41cd834607320e5c1a30395102e1f6840a8e7b13ec39e412b89fa04aa0e3c1a3038d07260d181c8838b068c0e241dd834a07722e9c5b50ba517462da85d08b9f16d42e745cd8b6a17320ecc1a503b1075e0d281d683ab06940ea451b89ee146a28ac4f70a29146627b8518895716dc25545d58b6a175220ec3ef083908860d38220895b16dc25644a98b6e12a2257c5b7095d12c62db84b0902716e4409480b8b72202a407c5b9101d0ade0d482b69faf06a47eb41838b76060a0bec5bb02f93f962dd8fe482ff16ec0bf41818b760602406c5b9101920462dc8810a417157490552278f7e42a2899c78b22653fd62ae8ff49fd716ec7f552258ac219ec3da41858b760612911c4150a7d48860b48577092d487e20984d708a93f762a785ad02aa45247ee484f8a9e213c7f0521d88b6122a427c84f11bd486e33d87aea433463c3cd4d2383a2348a90bc11301194856271844ea42717cc342451389ee1da428950bd8f1a42f2908c7690eae443a35dc6bb23151fee363876b0ff5483e16c82e11dd148361f9844ea41716d42d184df0b9d414e35988a3a0a6228a903c8c1124d43963118686a1731ecc3db8755217121262d690e511ae24544249206a3a319548e8520981ae036401052078aaa0d14902c07502a92146428890ea22b168c88a45c38b5a170a46dc5ad0b86236c46e8917240524862a68920a4071dfc3cd520188b6168c2668484924324843f051ff91b6237448b91d0a3fb0eec87c416b8b6605aa8edc4b523b5455e0d19156a3f704b489551f98f861f0430251f789a21212457c915115d47be36391eea3eb212448a889707a547ce1c287f4a3e316948b951ef8d7618128f6c5a5113947ae3cf890f125324ac2d88929100147a62da90b290f3243443c51e7a15e1e7a86fc5b121bd45ce2da818922e544be2dd841309ae44ba8f2c77f0f3d478e0618020a3c316d42e885cd23bf13c40c751158b6a44528eec69723152b8e32a865915c5476e20784368a2f156c28b51b7a36e1eba8ecc7870f6546de38c83590fe546761db877d068216cc2aa91b72339207e00188d1103d441e2d99106a043069c81051d78c3a18128eac16508be165a873c5b321cd474e27a812d0a0947463bf83350f3d2146495885122ef16cc8bb484b9162212a460c8dd118122ce49588b2a39f1f141ce87610fe9473601b80c8a063069c81851cb877646d28e4c7af226642e28e3c151228e225a28bc4f70a2d44a62908320a14713dc894490389ee428a480c903120147162d586cd0fe1470e3c486650f5d47062d587f08a271004289404b880e012a8dfc5ab0b2d46f675483cd1d49145e3af8516a377220446951b98b561fda8dbc92b121e21143cf81f902a946d60e88320888f135422351b3863e07a40aa50ad8b6642b2491c77d0f7a0ed487149218f36248c49051b1a1ae22527f7c5b11fdd466e2aa919aa35f464c3cd50e38b62438a8d6c73f0fe946ae09b8135004146a63298436a34f16a43fc51a588b6165a8d1c593091946863ab8604a33f1e6c16f8150a16315347f08747216143e62d6859d0f7a43e28cec851125205ac2bc8800a337054484b879a9247248c488515fa2be1e5a7f7cfef02d546062dc9180a33316042c1837ca32f129407451958b6a45ca8c9c663122146463a3879aa1971df486550bb8b5a15342ce90baa0c3418418e488192562202830d0611101463e87b890ea31b103c462c92b118a14928c5c78b0f1a18128c4c8890725461e2bc90e8913b16d4275855d0b99226e44e889aa30b24c445bc903116d460e39f9140a3031efc406517f80e205528bec76d0b521fd28bdc3ad07a545e62d29140a2ef0ee40b551758e8a1e6a869c5b521a543e640090f90b8545ce27885d2a2e30d5474d516f8b760f1c7f2516d8aa245ae329879ea2d316c41df90dea2cf0b640a745bf8a9613042df516581ba3ff28b1c4fb0b2d458626e84aea2bf148c21b515d8ce245643025141873245028a5c5b10f06452a8adc52f22a1456635d87c30fe1455e31181c6a2a316ec8a851558a96130c2e051538a6e14f48a8c3c11fc9145e2d48516a29f24ac49490eca20b4414449508789ee421a883d10721c9216e44e885aa29b168c27385cea2970eec4004883922a220a8a4c8d7228f245442451458f121e1430250ada15a05aa8a1c5a522831f143fa513f9126226449588dd10a2236c0b5856d0b85)) (q (ReplayFast.packedGroup 6 0x33c0b4523391ae451c469888102a205540968069061a085415581cf063d43d651b8aed265628fc7f088d50cc643d497a8a34a1eb28fc7f088d7119a48cc9b290f5146d1ab63de90d70cc6167c28185050fc21f74019838f0d5a222c81483f4a1eb4d9c19990f5143e1a049948a46a46728fc7f088d7119a48cc9b2d245148548ce7f088d7228e055403488d50cc6167c919850307e64d94918c68124614d9650f8fe111ae451c0aa8f8b0eca4d929b4c3b91ef54d960f681e503f23bc47908f830392190c00281d8a4671cfc9199364a6cf26dc0c38a08a6cb287c0a881550a023df481381ed1de12bb62a4854f15d94cae51e9363147e3f8446b88cd26ca4cac3a1874715c14d961a391d1143d4d8e51e8a45147e290c7f0834926c3235451a866325e93f760378fdca6bf22a4433535d946a1d2c522535b8dea1bcc3025359883a14fa9abc81b122d4d562d291cea6a7187c7f493518be61dc29a7c67f09d611529a6c85b12314d2e48b9349a242170a9a3c7330ee14d16609853ea687026c0645341919a1e6a99fc4130951480e19592028d771b1c35d533d8f0a1cf299dc6cd09d21caa99cc59309154cde315840aa66b102c313848aa667017c0ee5331a5e61fe2997c6cd0b564cb63e2839d0ff11bfe26786fea6570c8c90153298f0e1eda85cc78721714c9e215842f1a854c963df93238f0e202a990c5bb0a7214c440981730b2d4c7e3c1926aa63b19dc3025289915e23349444779881e1de298dc77f2161406e184901b06254c6645b88d8a62f06f401053158aee05a2989c681054a287a988d0f711661ef436f87ff0a46126a987c4e50ba544162ab9104a61b0164108530b8aba13ac2ea530980e24a32983c67d0f614c1619e879aa60718f437d51afa35e1412980d2070fb94b862d8878325c14bfe24a91850ffd4bf68a392a0a5f714f40bf52f98cfa0d2c3d84437881e033c95088af086d4936098924d25e94bde21c8501029d4bd62cf81310e96141294cc5530e7e146c1f9929908714bce2c8848ca5e300f404352ef80d2114a976c055010d4bae3299096a5d31ef4967c77d259d4b9e1e392dca5cb021c971c01102714b863ff92df915624ba96ec7cb10194b6e45b8856a5b304c486352d7a3f2165a96ac7c50b2d474e39f91d2a5a71ef43ff52d1867a0542918d23108a54b3e36f87fea59b00f401b8488a597164424592c9890a010c20552c78b4a1732862c03f01910536862814ca58b117430252c1916643dc96052c39fce117424252c1892a4afe2ba87fea57b15e440052bb81d643dc8c3d18721cd149629288b1086d4ae6302846188c21bac25452b78d22182432e92838d66233e46788e8924b1df43de88ab103624bc492891725054ad63de92b38efa1ffa958c0cd077e05b47f68800a31f43a48c78fe2a12f4a3484b91e4a55f00e404352ad87762002955c01702714aa601b8486a54f187c7f492a58be61dba951c0a520414a8642a88b520654a7e946929da12e3f8a906c54909ea16cc3bf8fe3121e24444628663081a4834281529b877a4a0487452998f2a055294bc12d029d4a563be8800a5271b9c40251fb8e7e47ea8f2c33723c94a468e191f90fe94a3e1948154a51b0cdc0aa528b8efa43e2464c65b119223a2944c74322bf194c8af52878c4a1b6a942c45d0b2d4a0e3ff87970fba1b7432886ab0e494a06499927f90b205b293ec55f0b9949ee1d5927982c20612801c59b0e863f848018502a4ef1b34395527581061584340921ea4e7126c8c28802a4e30cdc0a851a9881e46a2937c145004149b63be926b8f7a2002934c16102f9499e8c98502a4cb116c25452638dba032c207849aa4c316942e947798dc6126a3b9c7790bd61dca92fc59f218d49762af85d4a4b71dfc2a484f50e86167c7f1890f1222231433184230a0523ee7ea88fb055149662cd87430b82400c282412b828a04aa92bc64903b9495680286faa4a71efc4075251903e232a927c55d0b994936862814ea497041c03f891aa49316842ab85cca48f15644814433919a10cc91f83f30e7e146a41fc815107d49163a18fe2a47b48f40aa5243809218bc0e6523da28e48f2920d0af0b8d48fe32987a0a47b235c2e3523b81d648e646985c6886722bc46686530866148c3cf52378aaa171a91ac7bf10154846908880aa4671a043d852318a721eda917c45b0955488637083bb1009483e2338596a397168c2e651698f7a45a28d9c81710694586432915d907202e28aac40f01a640ca89fc413089944162d085d0a1a3015402d84aa9fbb0ccc7ee50cf807200f428a50b780b614fa84cc403224541be19991b2a0bb19948ae503f8ea642da819c5af2441401e309903e924316744904d1b8b3a4342495c5ad227d24762d69104903b185c40e474d85821d32412c5531049246e2dd9006922b1e0c8e549138b36433a45fc5b3117d24360d4909891fb0b7c90748f38b6e4582477c5ad22a906c630d81b0811f16ec04748e7834e4172472c60920dd238e30983f8891f069c24748e183ca346a46ec1a7206523460cd88e48b8f16b42e342ad83420ab210dc19f04350fd61f483f487ef0fa41fb450789ea141a0d7c19b035d06d60cd81b4892f16bc24b450589ea1412281c4f50a0520062d8880082df16cc0b741698b6605a20b6c5b302d9200e2d888028fff) (q (ReplayFast.packedGroup 6 0x9d46f353eba7d6089411d82391b294fae9f58d77047e3b529f6c225047a08e479e53eb8452089c6be4d9b844a08ec6cd53e9824605229f3caed0d0617cc3ba53b1808a4c4e31681cc91874ec40a8442389ea108c45e88c30cc62314413891102a610a43ce4ff189c2021a48ccff102d5108e27a851d0a0e108c0a98845104e231448c93128847108c21788c5121e1e729f2c56b0b851906320863f0a7d4f8e2cd85049673153c59c4aed8c3e2bb29f0c783125324a42e053df8c5209740e653dd82a245242e15207a40e429a9edc74713d54f663de8745231d4f5e3a293d58f7a486440053d38f364f4685785c0a79f15548a38150a79b15549dc53cb86fa40341bc53c9800e088285cc59f21714f1e26c85d2a78b095c81853c38ada15ac7f753c1843e1812443c88712694efe2ae85d0a77b10bc7564cf59a9a03e467a53bb875e24ac1e953b98b3a1d149b5d36b0b854b2e8f685a509ca1b3496590f0a76f1b3437f53b5877203346fd49299252234a9d9c7bf21e1050e2d586cd090904f60a1800902794ec68a388d71fc14ebe98c849aa75b1d0c3cd53ab8ac219ec22650b98e9642e29d4c64303b94e9e2748118a3bb1efc1cc83c323ba45029d2c007010d4e8e86b87e0a74301040645361814a0082473c0a511cd416619b89e095db18743f948078d3a41620a7ca37029e2bb40c6818b136e28245208a3d0a92201c6f68a4323da28e4038928d26bb211407593749bdb157c88a4807941226dc522880714861d0c2cf854914120cdc8638131146a37b452387bd231d37b650489b70f960f0c40786f101d20ee406693751bda21548a39360900f29142cf854909ea201c9ae8a35026242e619490c6900f157c4a8894d069242e452387bd077a1e0c2d9937510aa21644558933081a201c36e86e714761364254857f0b992bb60a78a3715da4e74520539f867a42c29cec7c5073243c29cdc131065205429b0c323068e4d840aa53998e7e23347f15397813e08829cad2bb11a54e4e18e9391910221129c6c4cf09594a261f8859695db28dc5228a3f147a2bb49c18a4321864a22982c74526094d9e316876ea62710843ce520da15e3f8288bc3bf222d460e2cd85c091df1bc4254475d81d6234c477414f946e053c0c689b7147a152490685a50eba290c7fa8a3900e2194c19b877f251a213448b91830f394bde7f688048ebb16940c58a0912a225342af875d148e16942a491cf228228d439f93808ebb1efc3c3922710160f641eb91d90f6e1fdc3ae87510c7a4bba906ca37029e28f40c5818d24194ac63de877d25614836522859f0a9228244db8a3725ee290c3a1925900d201c451c855d09be483297bca45141226dc8618a47247f1ef4356c7832561053e51f8a37247e1ab4576814f147a28e4521859b0ca6170c85791e4829f28f451c859b1fc2130446988d726ce22bc8a380711fba4c4c0a7928f143e04b451a83a30ec21ec4189865104164bdc6a553638cee1ec291fd23f147d49663a1929ea47f1ab491f85630f2214b45768a37147a291451c93631fc2235c8a388af11aa435c46984c10b364d9c077819124b24a2652391fd8f0647f292cc071078a20343dd83df070a1f843f1871125ed48fe3568aed147a291451c8fe10982235c466938d0e864964944814b247d4e365228a3d15da1ab451c8a3726c64e34521538f8c7a44d29c6cfe111aa198c97a8a3511a643dc260859b12a2253451b936701de3f740c88a1f271a291c8a5c7bd22954e363c391d9078a1edc40687650cda44d29b3d0c326cd4bae03892eaa717203440891d90f6e1f243e393858c7a187c30253758772445a9b7d13510154c4e1a68fdd143d1ab65768a370d5a14b49c28a3f26de4e2c5238a3d0b36170c46990f701d64dd48c3931314114e2e1e19180a7131a9c110536f87b246049b753878d4e02a41105385947e1ab42b08a3d148a290c9c1cfe111ae233492246ad8d5a28fa9bbcfe3231e243c2bc9376a70304c41948151218e21142b6937781d6439a9b9c88511062164427c92f230d1ab651b86ad26e6213c5768a3d1fc2234c9b380ef03224c4e7f088d7119a2354331859b148e0f043e2816107320df415593810a0a4ddc09893130ec228d29c0c8d30f06220439f931314860cdc9bfc3bb06394df6314937b808207329bcc77d0f3519e633786790c094dde7f18a42a6eb28f49b390eaa6e7213c5768a3f26e628f42cd8fe111aa235c33188cd0a0a3f8c0988a43146a1d848ec51dd8fee18948c091dd101d4dce3df873f23b228f45218747146a0e8c831484f95da213c9b78a3ea6e318943ba536f947a3f84469859b06464d9c2638fdd143e0d1c51a8fe111ae451c0988150a6cf43dc0759367230e291a427caed109e28fa9b6c62525df1a5c302484f87b246043c5878d0ef614e43df880f244e0f6c191884f0e7e4bbc51e536ba15e3f8a977c3231fc2235c466879b1485213e3f98697129a28f44a886050c3a189c977884e8d5b1ab451e536180de287a356ca4515da1ab451f93611fc14cae3e5837ca62b40ac1fa5231819e4c5424c46ad8d5a28fa87ac6810f6d1ab615c90f50b3e28dc576932b083e3f8426388d511ae198c4669147248a290c9b585030d5a0fcc52392310f0e0ccc3db8681143d48c60aa8fdd00d248c450f536b8e7e4c4e98987b0a6cb) (ReplayFast.packedGroup 6 0x1cfc4288fe29097215c45b88550b66329a21cc5550ca601c40aa884b0871103628e943b031a062c1ec83470646510c206543f8b4250faa21c18d28830a4c4dc543fa3ba1f2ca15837c994f033c20788ab0ade125a206c557194e50fc2aa8151108a03ac8bb857314a629644dc840d1fed329ea2083bd194e294c4dc913b881a44eaa20c557287f4454558543d8aaa0542a1dd1050a3950e62aa92eaa3f715548fd8fe2a86f15d424a51fba3f60542a15c5570b4250a439a8fd7285550d639a94338c4a1dc2a18c5570b42509e8919427225550be1ed85d0a85b05840c8542b8ee218ac28a5429a256448c0939427808e04e2a12c5810b060dfaa11c4ef0cfe1152a10c12d248d507e84e81dc92373faca0f81851236164c20d84aaa83f14ec0a384ab283b118c010541b8b260612a0cc0eb1102505e0b68277064150561a38a50a8270884351869d0e4d39ce13b8e72a7bf00fc0218514a413504490452118f7e1aec9085209a412115a3e3d2fb280e460428a912b0f8e10243b84457a822060c0c0814708ad209e03f807900411b5602093de8a3b209c28e83470daa29429fcc09b01cd1b5641383470daa4dbe1a68a54a1cf1bc422d8729095219a433a853926dd1b5636a9383068e439a9f7c59d2773153c2e146d58daa209c1a38a56a1831f2c860537f830e461a36ac8270a3a0d1c36a8a50a6e316442425341878205841be531b82c2060236ac827069a0d1c52a83470daa439e4138a4e8dab231c39f8827068e1b54873520d8836036c25551ad8732461e1e083e2a1cf2964191877f1fc2234c075888121ee461c50587c5073205841e0837d0556439c18e46d5878625544a987bf2302203c3c6878b07321b543f9519f847a3b5a873c3bb14b1231e9068fe2904f4dc4463882706464c6a3bac5f90ee9236e04193ee918f209c2aa937127f20c8c46383d507b21dfc1d593b915161f148cf8ea51c320b1418e48c7904e236c3bf855526e20c8c87388c7151a1f141cc816106fa0aac9bf919f910a2204890890f0b861e6c2cc91ac918f231c46d50e7a6e2209c46d896512d21dfc2aa832314261f141cc90e7151a47742cc919f07723e3a873c3bd26e60c74155837d02ae439c48c8855059a4d0246dc8270aaa4dc41918a8b0e8a167446d519f8b86235c4669147233d209e1a688271511503e3c190f8904f4dc41a68827281d50460ae814502fd503e2cd854306464f72a06c74b12254dc628e834d26e22a42a00d35f07e904ae0ae812aa7ff0f040c053e7828a45429b8c51d150a0c8c0988747253b155494e8150918f0f0c1cc88c68dab1a5c36a50b98b5642e297bc65d00ee49be41688eca2f305742cb48c7869a0d1c2d588c697cf0adc1be48478d9e1fda28ed26f06460d1c1a693f90a3a0f6c1ec8847031645e497b8be70fa21d143b9937124be2a329b8c3bd1f5d4bde5098a1d0aaa1d1c098877f0b62108c7fa8a0e97cf4bdc39f874717cd4bde2aa877f0b664bdc2d2914126e204c49c084231fea29da9b8c5a50aaa1dfc54687c50fee18943ba873506fa055c873934110a94bde5509381151545e69378323068e0d349fc851d07b60f64423818b22f21dcc97b8a1b151616cc2aa874702621dfc211934f9fea29d297bc74525ee284c92fc13124bd4bde3a283b91f5d49be1918347069a4fe428e83db07b2211c0c6818b141626e452784f524de10341498a52881b1b742aa877f081a29641de92f726e910362d986f1149a4dd442a914711560554206840f00d2292c2ae934ea4df44ec7fb8a58a2770ef43bf937322763eb28bcc5a5118d38fe0b182b6908f29540c58827108e16944638a89153e28642a48783077a05449c08e3f227b44f442250c78f8a42e636c87f6918f46043df878b0fea4dc43fb4847904e2a2485c8a9c904f04c45444525828e49ba28ec347069a14941918a8914aa147439f874b22f22a7228ec51d21a6271a28eca8914aa04c42a484f5218e29cc0388153108a211c41388b30cc6147428285990ad2174c25984cd14fe103c46384970f06033c9f350c79512295409890c6a7cf2a7ca058a18a1a7168c9ff479da2a214bc86945258a4a503c3ce873f0e8a2f9e8bc8a8a904b1efca00479da81e1dfc9878a87068e0d342928555064620945f385d1277e14bc53686530f3a243c44093f722a2284ca068a8d27ce3b12a06c96512d247729f3ca8714da194c3bf83bd063a0e6416293e71f352f9e2d293f6904b0d1c1a693f9261e503c5f3877f150e0c8ca0685a510492f9e2d885b3151a502c50948258aaa174c9df8a6d0ca61e74487882500e2270426d8a79081e2f9c462540fa7f214940988e18a18f4efc2cc90c6a81b1dcc729540ba5f6174489cc52d0a5e44e29abd3570f3d4bee2c18581078a4beca03c3c5101927ee2d885af13f514969878524a31b16bc8c6530f8b464c3a292d407069a0d1c292877314ae1d0c7624525a80e151c27a83470b4a174c9df84b314a6292c3bf865309ce26e40388525099a2932292c5af081e1492a04c6531d79501e1a38a4ea80b0f0c3e5880d0a5a434aa01c6cf0fe550063fa83d523014ffe27385d2a613155498453fd826242e29fdc85911094fe61a3813ca7ef1dcc76250d5a1aa14129facdd304763c629f9cfc51ed20b2c78553f1a04620d29f7c67f09de11426f3c27b04fa)))) (q (q (ReplayFast.packedGroup 6 0x66c0d881ad035e41c4018860f0c2a2daa438c257057221c411185b70b7609e413f827d29722f2407480ef020a32f415454b98b7216ec1e594b907922eeaa5cc5b70b7603a4081949d17e532f63868709197930ee61d94b699931c2c62ac6350cb930ee2db85bb04e609e413f8c3b175a017c04d80ec90e3066c1118871204606c40d681af004e00c430786190c2a2dac12b8273090231525b5cb6b199152de5d2826104f209fc5c1949d16ed336e08080e8996701640104b6b96d62f8466d8cb30a2251eaa5ac0e9179152ce2db85b90e321bf2a58cba5187152be3628604a95b026c07254ab8b6e16e4a52c6a3294952a62db85b90d4618f43804ba5973e2e942da85bb018a0642a53c7b70f66199488951838a86460a885d10b02d952963248700a94709dc61d4c0d8fb228c25d2c1b716f6093c5fa8273181a09c41368ba517e652863249042a93f00b40d6549d8b6e16eca4dc0a500be03b2a4cc2d105aa3bfaa4bc5610115525601783f5205602c2a49c0271fa90196032805f0955524630a948f204b409435951378d2e192438d9136a91f00b47ea40a98c920fb40d3902123f2029c05491be8baf175c2ee86b29c5b523c71682db1dbd523e16282c31c3d52363738802a917103c25a8496a91312ec24c54878e6a0adaa42ce191cc20b5474d548380ae518aa40c55b0b521d7c891547f8dde1064254547d8b4e116c26786c90806121206fc0df20014b5e2d592d6a8f71124310803d081551e630e86250f5d51de2a584b50b8121462a58850a8eb152c2e350498c124122960c54b081e12d437385c72582234aa39c05f1049440698c84949d7f44042e14eb99d7e1c4475c547192e6194c4af546f821a044c243546984a250ea486c399121a1efc8dc490d8b562432571c51d07bd2436a348ae30bf6006c36c82210f7e0e64a348ae323021fd42fd85ed0f1a0f7c4868378a8db133437d546b883e1a0aa34c1a7073206a41bc54678c4e18ac3f9546594e219545124f39945a194c5124d1783de079c0fc8d1695c71efc1cc8ae31e7136ce6d98f01047636e26d9c239047e362a6c2cd851df208ec6d94d85847e08e46c24ae38b561b4c3fb4ac1943e2b8c5608af2a8c700e40454f39873246043df880f1e72462a76ad4631daa36541188d7c9dab08dc76a54639b6a3bec1178f3c9f1b3e3411982451db13e366cc822d1b0d3ce634b86a3284a1fda6ddc007002e04ea0b8c005002204ea051c1710146038a6d6cdad1e723d041198dba9e7308d41258d969b5b3e3479c82371b593bcea318f0304823bcaa31c239047a3e32a30c03b28bf18a40e4545d868e0f7a8f3c33523cd516e26685cca8b318b40e34db19dee08ec6d84ed584923b52a2bc0410389515628e8352a8a70c7c1a94edb9db608ac7894d899b12090c78954518596394aa27cd8b04863c52a26c2bd1cc1512e7a18225045608a47828fab0daa36f29e8d3d10f3d51260e88f20a3cf153432a91e70b853b46768822b044a3b8aa1fc01702813b46798823d1da138cea1f8e331dca0b6470e4e3385ae0b54719543f9ec238b41708edea87718a40e353338c924ccaa0ad3f11fa94f0e226820d089d4e562a685c28d8f16a436387690fe14dbe24c92118ad21702206c80f10221e3489a431f881a505428e834d068e0c8c18f89b9242229529aec3c524114ab62b788aaa4ef038406f8020a4234844420c54f098601c42e3914925191026476865c863f0c7c1a38409030e282a2d6c0450a35102618f8347141616b428e834d068e0f14a0891510a5e14f40a39181081249dc920884100fe4a7410981dd104a179c9a3912b008e448a94ec0450092145293bd2fb0b591f1e2fa85fb0df510262d692fb0b5a0f148c094110a3a0d341a3924110821f1c30f840922451f1e28e83c523020d341a387c7008e448c9a394068f8f0f143e352418bde002c30081390ee244aa8d6c63d0d0625562f486fa90832554904482583ba1e3432488128b5b0d341a38a55081a50542a7831f0a3a0d1c41285ad251a451c8d68a0a8b5b1dfc2a78323141646b4466879f0efe153c19185ad0ace170c46990f7108146b60c388d70b8616748d68a568b5b1dfc2a785ad115610a4908c903149521062b892ac904b0d1c52c431f8a3a13fc20694150b5a21042a6877f064620942ce831f0b85439e26790e6904b0d1c52b8825068e1034a0a884114b247ee3bf854d077a45ae9e1913ba72a170a18fc8d311ae03ac4409147063e50f40aa8b03877220fe012816b02da15cc0ad8159009e22ac09983eb107d2096420840d282a153428e882510aa235c2e1856d22ed20962d48323119a2abc7f1852d0e7e2092559c7f724221fd2558c4e124ed2abe466914723f527a62a684c1248245aa481c5592146240c39f812d25390c7e0ce81a1063d273e2b7849490a316742e04841868e4dba21cc841026510361a68347064650ec0c5818d081a3fd44f48ab316062b642a9935d02a9103628e943b249212cc0c6818b0b42155c1a38323081a04b428a83f310a2273c88a8ab108723fd455748518a3a16842ab840d025a14541f6943b031a0f64a17834d068e0c8c42881570ae651144dc943f14b20a4c89d8a5290a314742d08557081a04b44285447a69a3f8a428c851225551160d481a706f1510e2d085570a2a329e23a924890a3) (q (ReplayFast.packedGroup 6 0x15e40b554eb8aaa0d0c3cf4b018cd219d489a4af996021d143a18af896032c043a38b2aa9d3331c3858cd4a8cb0fbc27c853e9e73519432c8f38a9cf02ec0608020a4cf151c9334edb9db608f41128f54a9cb50ec0e3862d0fe1538e7c58e3d0a023df28c8c547232153864b2896900411e663cc85210f41499e93387a0a9bf1e2c15b54dd8a56173aa63c4db0b9e14ac29784ab0b2605f20a9c77f0aaa1e444669147110647940a983210ca201a40e78213042a06dc1a85491849252428f3c77f23cd497e3a5925ea49b1524926529f8aaa4a7a84bc555212d346e3a58d1aa9470d34a635499868e528aa2dc3a128b948863c19220a51b0b64a4c4b398aaa2ce2801c543200547962aa91e48823155494643eb87d610424cbc3a3132d4e2e315938a88c7168ca2d40df88c6037a8ecc55f23b14bd62a492f48363066c0d848e3805e238a9f8c55727e1502e0c5940aa7630c1c9d854db8b4a49f2289c5590a2553663e2917d873a45f2a0ec2b1226512be25784ad08365072a6bc78d0f1644d4887880ea9ab12d42078494a9a70c4c18487350edd46fe0b085bb0f8a46fa4cbc7610fe5264ea6989930e86265aa69c7470e8a269aa68c4e9090d43563a590d4925b24b486b87dca99f155c2d09122a9970fc42fd83ef0bea136ca6554cd87da0fbc2fa85ed0aba13b4226844f01061a127ddc3a107cd3ee67dc87091f75532e37c84a8a99338cc71d82bd1c49349e37c84b09a2f16543fb49ad8dc61b9c4d648e19a2e238476581ed1a4d531e33e8214a98b003400d80c9298713a40a154c183563b541238f8ca97f0dc42cb54bd857a52ee112823d1e6952e63e287f6a96f133c0a1c3ed07e2050aa58c4dd296152d61f683f10b561b3424654b39b4e08ac6c954b187e20fbc47753ab87da0fbc9d554a98ab61452a51c1b7042d527670682cb1c0d517e1a1943ca603167c9808504a27f135489f53f18b4214529c5c51108154c76336931ca47718f434f86048fcb157c3c3938a8fbf1f7c2b587e49843034c06689dc9813153c06784bd247605b249ac85b126a4a4a5ffc56b0af2441a5facc21047209046174b51977e2d425c1c4b514b52dbe5b78257170628dc5ff93f1044e09045fa8cdb18114fc65ff93c5847e2dea960cc5d044e327a838c005000e03b255fc0cd01a22afa672c1a9034e0e0266dc09f2789335e39e860499271aa43024b8387962e0a610cc93047a3082669c04128bd33362f481c89983150c89d4cbd8c4632ae02081c898af30e41128c5c972b2fbc11e8c08970b315c5c282311729315e117824918ad30665bf8c19046e30ba652c24318f92f2617b8bc898b31cb41564c53820e065a626c1ef0476287a5b3cb670369311e5cf822918b930ce311820b185700ec0e44c17840a2b4a5d2c619036a04843968b6790ba21dc1564b5196a22d9c0f68c2a96a307bc5a84b99805641b25bac44b01112a8e5a381b484af0e6c12b8b7505ca16e42dd8aa30b12161c1be4b7785e20e02551cb990791095e12b8aa3174a305c0f08b76982f095c6298ba583be075c0ea864300b22e946158b5183f22d425d2c1df03de07b45d24bf38c92075a5e4c2e506f92f0e158873c977f190c0eb4bbd80be07525ddc6910d652ed602c81d8975701640ea4b7584ae077c64381f503ee078c5ba8cd315a6314a5d2cb7500b207643218cd295a7016432181d895472b4c13194a929562a8a569c5b70b7252cc80c8aa39546305c0f78c469547079c0f08c2a84af2e0c12b8aa30796088c2db85b9174a2eac446887315a52eae5c183cb04460ae41c74aa38b6e16ec0778aa329692b4e15487030dfa33942db85b915a52dde60b827918652b4e3718ad284af2e0c1cd8257015a06dc135834704c22ddc5d58bc904fe33925d8c0f101652eb60898728975752740529071041d2a9e1dd83b9154d2a8e2db85bb01a203345514ba58736327a5ccc3d918252e36811949e97072dbc6094b77a96652ac1084b6f8b6a16ec0c94b6ba452084a5a6c54b162d2b4e3708ad2968f4fc40574b4387920df2438c0590c92076212bc39b04ad21be5c182751719095e12b85b70b7621bc07780f5296921be111887104ae0ae4a588027035a217c4378ba5168601a42db85b90b762d1ca5586fd29521c0c10982a907962d341e48caa96af10c432e4b558efa4b025a6c5b90b760ed41d98aa6968f21c46724b4384c609842db85bb168e026c07680e900be040c5f9826d17e9095e4388ba50b6e16ec12b826304c22d1c04d8b4301da2d5c02f826d16a92d1e2db85b9168e40645a68bad04da2eaa5a6c27129452d1e62c827117852d0e2db85bb19b52af607780e884af21c455e825717322d0c2db85b90b7640645c1827716ee029465e4abd90e252c45d28223057216dc2da826b013e2dac433885f112221bc5a38b6f19ae41c45e1827b194a2d3455e87030e221c4c6668cc10896043c2794abd84ee31342db85bb055203340688aa3040a1c8c55e4b4d8b7216ec1e583c8968f027c2db85bb29562ec45aa8277168e03a40818b4c97631a8c2db85b90e0218cc37e8703295652a48388c5304ee09d45df8bbb177a18541b5865d1762107c2dc85bb062a0f245da83cb068e0aa4077808ca0e316dc2dd8cbd80aa03b25b5c1af16d618546494c3b8b6e16e437e4871a96252dc4388c3a96d7) (ReplayFast.packedGroup 6 0x4cd699a8486a82f0a3c14889fe82a70cc40a949e79cee09dc6f047a189ce34a20a9d41707661e843bf9575214201a414789c913ce0f2c1448283052228c45228a990736054c27888552b5d505ea0b87a115253336020809f049e333411049098e9e242432e54178f420cc44f383cb07665604a0b885501d6224c1e98283070a054c52255818f4255f61448a30a82f1534add941711a55376274848892d7074473b47a1a9ba1e844f38b0905720f2c3c883430aaa25ac3bf83af2aea0a3c0a890a1138601a4abe8385071628fcad6958102d956b606580d3023a137453d557d868642b42b6957c8807100c28d559d88b25352ac9c45b09a2122aa6ec7a113ce0f2c3c883431d360d54148855506860f2c54783af2b3a56d41c2838b29ba235aaadc60f03694f3e09693cea9eb556c46a54dd82a62902975c3b70ffa0f2c0b3926787923aa22e7c5a309ca173a2edc2ad0bb606d284bc5470e8656223d0d30f0f413ace0748de08f43482c88285552b5a1e8475987430b6653d4ac989bc9d6729b497589c08f4356b41a1920b09ce425c2cf87430f424964adf80690716572c51c47a186861e4432992670f42245c42690a1085a3aca84bc34314da194c1d794dd212e243c03480eb2b5f05b4065811cab5b16cc9058a712b262a1a759ceb3254e3abaa6ec77f2b1245b43a18a6ca0eb034c53e5015851228b226cd0150de213642bf8581095214e44054b118a9a0edc3be94f117fe2c3646995b91fdd2c2e2a695b495c31d0c9e34ac78a62165a4f4c3fb0ab241d403d844e93cf56bc4f3877f06620ebc5708b0d13d22c2c7f0941911a527a6ad789e706622b84586854d2b7a1cfc3bf81670b4e428c58289e916220a3c56389ea95c356bc4f3920b0b462c142e984b309ce13344f595ad160d2b1e274828905062b1ca6e8ae0ab97031408f54dd8da20314245811f0236117c22d807901d94fde2d184cd29ba49924f3d5af13ce2944584c54d2b4256d24f3d5af27ee4c3c4f382911611279e69484e705220a3c4f353f78f2244149fb55c9899a173aae3c207208957168328596ab870b1cae0c77f063a221489088592b7556fe1d79589202e0f4aaded589121e245c07591212b771594adcc56d0b8556de3b985910b024d1c2018625090956d62ce85c2ab6715d4880c40f096a4402ad8c59d27a715349e955af86764182ad6c0cf0aa21dfc1d7884b02d956ae1d994fd87120ceca7e856d215956a6250853ea11b1454846912aab4f13bc39555a59a2a568e0f68e60ab43234cacfc0eb282f2204198877f075e505aacec54d06624eea3b5c76b0eb218127f6cfed2529566e8048596ab330edc93655978e8624b2acac65323c9564e92d9258a10f155c8435591992e090466c4b3d967a2c24588507587de41d2aadd0d70fbd53ee21488aa906720cc41453c7868615543be83b72ab52446a7d8910a02b1bc426c93c7202a1732ac7d10f1015563633f8724a1ab04c486a558b844a3c02ac4c77f2b0f0cc43cd55858c3a1a0aac0c855025a054cac05583825a517aac0c3552a4955fe189862529a555f61a185550b660f4c8568893112a225c2bc80eb21ae20fc3f0c7430fc155ee1e4837eaaf31e344095577877e49b2abac3af28322112830c3af2aea0f4c3bf906105be0b1c9c9943ca0c31dfc7f19061233553be07590f729dd55d63bf85551126225c44088cd228e0c747f182cd02a155ce0418454a6a3179c9a855719eee0b6c7774e2d9c5a3ba47ae82c91c6d55be2f685ff0ee12cf65848747167955b60ee84190c9212c2ab5c649042955a62f685f50d091e3e2fa85ff0f1e5192ab3c5ed0bea1a0aab2c6410d05349e2fa83ef0bf60fc469351af8a8e46ba830c2c520c1558e02a80e2aac31c6c405555f85fa557602281caaab71e6c48780eb21ee4af40b5555981060852aabc0452a5d55562949122aaa710e403e8216aaa31cc43b885e70f1d553e0ea81d700c64272aa6cf9f04723c4aaa5d141290e0df2aa4c90f2a8f43dc910554584723c52aa1c1a3034e0982a86c3c32a1a1742aa0c1b704d554fe31481caaa7b1f647e44417882e01f4229553b8bd217e43b8553980aa0212496c7bd125954de74c8e1502963442a84c2112a12085a496c92d24d954d62948596aa671cd4a855531882e1152a97c629039954b619b919aaa5708741bf55298c5a072a9ebc77d27ad549e26e84ac909f21544275525866e1dfc46688831fc60c7439f82ab0619548e79f82391db9548620d84b0aa3f0f64752551d8f7e1fda204cf8b07b63b121f5c3eb0811546e1e18ff6887310e410b52198e7e4862a8cc3f311b51afe35f8604a61b52640db8439a61a021a001c4390005545e7cb8f4f046a3f02a8ac2271d11544e1a383dcaa230f0c1ef52d18a9a170c46b914725a1543e3de8928aa1b14b496e550b8c5a1dc2584c7430e8a2c22a84c05903b91dd62f48774aa0f068c1845505863e0852a81c55502aa1e7c03486510429540631687f8a9ff45249dc54fd87120f4c85688950af253ee86b83890e8a1f82a7cc005000e038aa79c77d076e53cca78c0eb21ee53c2a7ac3af253e3f8c48780eb29e953de1db90ad0af2438aa7ac0f502d9054e0db877f119a220c0a98fe3063a04b439f82ab062153ce1a1889307a60d0c2aa890f108a1e6c16f945ea9e30edca77d29529db))) (q (ReplayFast.packedGroup 6 0x594e20a844caa331b243955211908a4a3a281c5032a320d3a819c8d3242222cc8195651864a4eea9d1d0ad07a615e49d18894a9db03ac87b94ed1005593e316877692570edc495564d8f7a0e2419290e0ac9703ac88b4d7d848635f2b24c7890f6d591e469922cac8b01140e656438cd61edab20c6250eed100e9898403039958fe1f883ed091958e63de87e2a2cf459c0aa4d5181f23542568c3bf2c71276e4ed807115a158f627e84fb056d58ee0699600ac731ef493f5637a24256d293fd27f291958d62a7832f277549fe49980d324fd58a6422914701d6235cb145633883212aab18c3331229548622d9520ac5f4c7410b562380de588ab16c4c71fb92ffe1df86e117fe200c499962ba2422164b14d3b90ada05aa8b5c54f077a1e0c8b556278ab644b2b12c54f27b9588e1998154ac4318ac2424ac78f9e1bac563561f802a006c1f780e309554d261a483de958f16dc22d84cf158e499287fd0ff0b8d487e2a69348961b2ffc2a6877d29de2c32212d21f05221092b0ec45f01554a2627c9288ac2f1bc49c655c1ac2e24ca9b3d367061156f626385c6ab43167485355078d9a13842424b098352541a484c4d10f3f116c2564637819604622b3c6d90ff110962a695bd06620ebcae0872d16121dfc2d995a10b863f842e3856d0ace159442a88cd110622ac3cf8321084a182c31b81e712113ffe7ff87e2ac37166c28156198d5e3e828bac33b22e9585e89085c6a71b116c9c6559b89ee16dc22d84cf28fe566a8d2c5b7234958562028514ac2716dc22d84cf28fe1bfc36486bd22c54f3e18f83de93f3034c4fc523d898601c491e44338a9a560426088d7279e10cab08cf970fb23f02b07c47b08de12a2b06c8a111d1457e038915eac17116c265933eac13116c37a9162a423215c07588b711a6484424b55e38b6e51fc8b153199016203436e83ab26de05bc2b685770b824c6424c559ba8fa566a8b1c6052012458a9b7c85701d622dc469936e91df116c26788eea5871374477519582221caa479c41911e5439e3bf83352369255e36f8a5c874f1b6406283a72a81222e005801d02710e4619b8aaf109d04be8698ab114c2222c53195e312ae439c52f92d11fc2234c46b88cd228e56540758a4909ea15543e880ef0b66296c2718083073a465452e84bb1a1a0cdc0a8812f072146567fe80cb077205b2873c9571562298c2aa895b12b22e0c52d86532b02576c46b4b838b56138c04190a307f61d5c228866f258619e2445c9571562578c8ca8a61111647ec534488ba32a2984274895b12b2439c99d8eb514ba19fc5c1439183be3a7c1c8888b0efe20ac462805300ed535ea6b880cac0f101428d52d18b3604c49685603867a0d1456155e395621e441aa95e31d3557ee73081e11ced57ce0938045028153c6a788e9a835f18540d7538ba17a45c6ac28fe90fe12c46023938a95631e4455883432bf522fe3a388be9563255c588917115620d0caf9829121a62a3aaf9c39d0aa20ecc1488919025a56f4ae0873f05560c440db82831481560626085c696230cc458854f187a23a929a4c90f2b02245a7f7c62f08152c464ab9195156215442d9934916222a541d7877f29e23fbc48788450ae615e4a7590a1252a10a496f4b11a69245c455889572be62c44b0155f3a3f60e742a883af123256f4ae0812d0e7e0aac18881b729ff0a0c5234919923205442b694fea31321dc8c448f7911a23da9a4c9570f221efc74d95f306a122669a48898a6971df48f5879f0ad64d2a8f5c77d23d553ee02281c49fdf0d0c2a885b30efa53c41db8fef121e21140b585710f3e4284a7d8854a2e30cc43c89170ac0b3f9c3fc5603a43e2962affc54d2bfd58061d7816cabff224c44c9581a1ee4484ac055fd8d9a13a439351958b4a4652558d0d3156157ee1a88e9aabf31db48435181a16614b48c050618e7e421a558cab12bf20d0c8308a50abf3255c55895f705222a3aafaca51070e28faaf7c1c104c1570e13b8e76a43f0cec2a683af2776570cade4ab1abde57d4558507594b204c45464ab192ae0d0c3c88ab120ea4ee47f0856d243e50861488a86a43f0d0c2a683b32842246283ac3430a9a235c8a3815120ea0a445298131150d41d62a6834311ae451c0aa806902a204b446685a90ab244ac39f87990ca2487c46980eb07660a4483a816cabeb57bc4ab95f72b423f8414895f5150d57de1ce90f295633a6c1ab867f156157d63b690a2ab97138cae551a78eda469aaf9d1c505f643c2af7d5ef14de56847f055efabde0d0c8308a4aabdf57bc53655f18f7e4712af7d4d912ad22c645888d8abdb1bf476155eb8da209aaaf4c5b708b651f4a3f90090b2e579e9069064abcb0efc0b755e3866a288a8dac3b92369578631386252245577e3a29202abbb00fc09d41699172216c0b44957a1a6255aaedc8cd23c9576631386daa45f155419b877f26ad255e4ab922ea48b22f4281522f82a62982581c4d1245d255e0a98a67066e1554ada88d7228e233446980eb02a6255c2d9815102aa4f34922877f1605575e2f886daaba3574448b55d5925e574e4668796aba3448458555cf8bfa1b6aae6c6ab048652caadfc405090d43562cf90d4ab77138c1fd8486a20f167488353dd8b3a4f72ad7c05500414eb62a393acab5b13a408f5581a7ca4a52abac39b143d) (q (ReplayFast.packedGroup 6 0x49ce3739272a57b4af48c151c98f0e4722a45c54d096a5c3ca4588b3116e234c49885c10ad64a52b87c54d0efa15d42b48928ae1b151c9eac7430efa4f52b85d4e92e131c243888ccaae0f16a427b875f290241343f85705832604bab81c3c723015c063c392dcadff063480856fd831a4412b7dc18707cd5be60b08596adef1d9cb1352998b4613342435297a52e4a62b7ac5a90b2d5bce2d586d92d995bc606695e493d35bbc2c9858309c6491cadd81252cf602f44f491aaaddf164c2c184e307fe030c24353318b561b6499856ed88b63ff420984870202113a7bbc62d1eed59d63069674add705843e583c706fd5ba66a48fcb085e3eda7a2c77d100934b67a2842f1a59575e25a8fc2aaf3075c5f99578a7b7169c1fd8484a197167c3a190caa35f215c45b88550b66103c06992ad0939450e9f58261146d2cf639f8b3ca1c31d1c19e91ae87470e8c3b69249299e2cfe23987f2967b0e748a14b3b8662438259ac2bd1edd2ca60d481a7070526564c9899495ff40ac05b4af98492185455149fd8bce575a4d7c9fd27b627024d2caf9166a2ca43a58afe932b26944ca874b135d2c3e59e8b3f161e1d2c59d53db8e864f6aac7c6e10dce2ba2884c6510646442235dc39d0d7510ee31f86410876102c2ad868aaae316ac7ed553daa7a3f3271bcfa50f2a3e6a47ece3711fa55c216ec2dd1dbd3d761638ee49dd33ba416082d71dc13ba677482cb1eb954ae1e1890ca7ff0084832952aa46312fc918533d8c0a1a14804875505624cf23fdc18b27fd1aee3df85a522321fdc3fd87590d76563ab73c77d0f2d5b962a790f8ab93168cae456e3843a0082b70c5ab239d5b463bb87b4ad93157c1a485a50746265c3b096c92da1437e3de90deaa8f551c46956df878e489a945c3852dbd22e62a6928a90b7034c0ca8de082df16cc45a88b91156216c0b756df866245eab6ec52d25cd5b6e9428604adb31ef4b6756d78f0e4b9ab6ac7872ced4af624c88d29257224c495891d21ee148495e56d38dc253b2b68c7f50f621ecc31f91f8ad9f0cbc87056219f423c041188f3ea1ff0ce42a790ff07a54b2e27286cd0b4a1fdc3f992cb0b225882b66c7c5073e1fdab65c6c90c095b263b296c78c3a1ec205fc0bf018e0082b62c78710212d9e2ec85df16cd5b0e240851aad83190c8214c9389f213ec2c5858d19255afe310840a9cbf10b41fa44c98e0e124c264487985920b3472f45db90d6408c43c85daad7b0254b5dc69504355ae63688488ad6f1124b564f8da4d20f22739c7091d85375e6eb8e731bbd375e13f82791bad234611888d09dab0944619424b9bc203cc6b942359daa3e3412582351aed5ad63848bbaad671c1c5dd41b38c1e06cab58c32f02a15abe069816cad5b188434444ed89da493a8bfc55322fd5aae1e2890ca7f301549fc54c782ba05f20a6c131029a4bd226dc4db298d2076280872d10395aa6b5482d505923d8ab54ce3d057a38d2b53ce1905923a4216dd6a705b6389c1628ee685b70b6c1618e34ad4f3c0472282c91ecd5a9669e842f1f255a8e17a8fd68f47187c3d18770ad43004400b80e69f9f1c2c3888fcea7a315349e8569f8e8a1dfcad84b5196a2553ab4ec7452b615a6e1cb83e6ad3306243465697878e058496e8ff70a7a4a8c0c247978a9a194c2df90af0f2d34fe79381e703ca07847d48d3f1e0a5a5601d96938c46072a0a0c4fd09ee0502aaec79519cd4686386870b1f791b1e2d486c723421fc27bbc3072ab93d96027802301e201da77dc055010e001c0734d7d9df635f27b0c1610f9644c4951837e904b2094a39814703093b967bb8ee51eca0b3c7b04f77ad263bfc15e8f76ad270aec1618eeead2358f46364499916643dc24c525f8672497aac3c5552b0d41860969060ad1f1bc4992441b895212b420d80e2ad1b4084b45c00f03b15a263bb94a90ee15a1e01580aead0b0bfca94548f83de523ab41c05903fa022a775ceeb03ce3b2270fce1f059a3bba77dc23d047208ec6da4d7d9df609046be4efb9b0e08fc77d5359a13a4d6288cc7bf22315a063c183208a3f23fc48288b3224248b42e385690a3e1252b3fc5a90f7e1fc2b3ece531f160b5478c567b824a04e2a29c4f709f61dda95fd45306a1126624d84990a464afaa63c0dd298e06242bf8583095614ec0be416f8ae605bab3cc805230a1272b2dc8d321ee22041a1877d07620c8413c880482d312f491888d32cb605a29b7d36f02d959de3e5880aaceb10bc1fa567384a254bab38c1fb03a938de71b8e3b05ba387ab37c5a90ebe4502b36c389076e0ce41e9566b8d3a420a9b3d367061942ee3a190baaba716742a6877d24da24a4496892f0e1e574ab33c3b72ccd59a688895f0accf03ac0b65231916603ac918536f90ae4dbc45b851f093505a6916856902d1586e2ce922ca1331d8c2ad9098a8ab51541a854c78312531a9f1c54327c552ae2a1961a924b16c44924aaf866e2aba211c5530845490600e9240815352ac0544903866e240a425c4b9109549662a39258a70315249c05007833e401a81fd03f21455766aec8486accb1ca42398722acc7117435456618ebe428ab2fc2f32cbb1cd43bb56098b725822563c45b0f8a339436684cf158e584c3fc862b2bc5596e2b6922c82d3033c0b48498acb3130ca3a56578da2138424556558cd6) (ReplayFast.packedGroup 6 0x13a4366894d12a216ac0b091bf2a96117c1a883bb0a4a3a5406192cd02f6045a45fd5f71469011e52280471316062485f9703117e4d9451b83ad229a06249b28a372e0605843e2974909b647c42d285b50a4e14bc2cb926908b2032cbaf958f05222ba420796789317291402381672e8228dcb939364917f1e0c3bf8af68d771f14b834047948a2aa450486bb0796053c2ab818d0b4a011c45f898b13c122fe1c8952b13c5011e1e5814f0aae169445f898d008e2bcc1c8952b15e926361e59715029d262e1e5966f029d22fe1e5814f031a5d1445f8047831a5d142d28b3d0796053ca40875f008e0f6c59f48bf8aae22fc231898b15d60ca497e8ae49317155c2d28ff528720e444c6898b23ba2b9a45fcadf28723fd456e46bbaeb2290451b832f148a16948f091df0abe290c56086bb117e291a560c3512b352aa68698aa8955b147450f4aa9948a2ab48f4852d0b4a174c8829749083e42fc9878aa92166282452290bf2e924aec4228a43261226da554d38b246a3af48cb8aa91582378428e80cd20b23a6a556d749217e28dc556930f141242cc4db92bb065e5d42859caf713c650e457a4aadae92107c85f85a52166174c2968aad246a3af48c08aa9146e465c6f080cd0522277a8c0d0b30a5a48d42d285d323021efcab091970fee0d6cbad538b8f7e4e2abafc29115e9566eacd813d1c7950de20784b70dbe50dc959575da2da245c426917eae8b063c1d19744967b174c9249744917f0a441da83cb1482477c51e8a09117e4f1c59e8a34a0c315540a890610f352b967fa8ae4aeb73a241388de08943128437e5759852228dababc59309095d560c59104aea71dfc18e50eba9da43aaba8c84522fd4dce9b99680a1ff153c2e390ff11a6235c4409147063a0b14b58574f8abe118aba6c5a3099a174aba5c78310095d269058a38ae8f1b8495a5365a2b647a2425c55f229915ce42588ab0ae64d92ba2c18f2e870f2c0a752fd819e12e420792fd22fd45c694e9312955b1efc85e85a523d24efc29692350e3a45c221bc55300e210da554caab155a194c5545741851e26dab9fc1a5034608429acc17901d14ae629c87852571411e8239358a2f313f48bc437b86f60e0a9dbc5ab276d5a8e39a96a2ae7b1e2433287b6ae770c14a2c4e878f121e14395936d0e51011e2d484f729021d7c28b87b1214a0fb43108047111614dc3c487852cf618148fc8e86a0c71f048314e679756399ab9cc18707c94b9601c92e4aa3319cca8c5465802a007c0a49464ae6f156c3db4f1f83de3c7ab9ac3b92d5d5b16271848aa71f1e1cb62938f10195cce01c813eab3749bc51a54678a9e588a9fdc5a72b354a46a40875f0b52519c9485117ac624fec88b57318306060429e8595280d115e0eb8bbd03aa17d40028456ae5717cc344572987b22432b93c18b14115c562729248a3bf44148ef92488d7729145208951129a1aea559c5a90f7e2aca275c4eb24915c4e3a9910ea4df04c451e4fefa2925ac2743c69b0fe139ee28e83d9220939e630e87190db53766027842f00ee49bc3304ac586ba0d7c83f441b883603a23a6c5a70a3508c611597290e9a39ec73c8e7f0c2637641188e550d56088c17b972b158a081c1048d051d065c84b994ac59d0e0bdc0e281c7000a0024022803b0bce17ac3118e0b1a0a3a0c2808fef158a07a40ec8e62958b428c562474d9cf239fc3098dd9083e08c472a82232e265ca43a681c5008a00ec705814b1a095c4eb9482311caa39e473f86131bb2107c3a681df0d56088cb8a971300825c5c743937b0c463a0c38887950cc223a445080331c1641ce851813c806700cc839474d8e9a0c0c0198e0a9cf308c472a82230c5e012481381cd2e6239ecb938d0503fa398c1208e791cf95c9eb9897271cf55cc61188e550092088c31781cd05ee5ca61208e7cae4f08c472a82230c5e090473e904f0296382a73cc2eb062a39e2b90c8e9114259d23a6c303060a382c743874d20e53fbe16682b71cf116b62d385ac8e9b0c14743850105d60bdc73c874d1cf537666ec8d050462395435582232e2a5c4c12080411cfa3fbc0e2830305ee5ca27f7c2230462395435597152e2601041208e7d2e2e3a1c3088dd91a0a077c7f7904f0c4618bc7418e7f085e1c44b3a88a711da5cccb908660aceb00a4b3a4fef844608c472a86ab2e2a5c4c02082411cfa37646828e0b2e6239fc7f7847f08060bdcb935731844608c472a86ab2e2a5c4c02082411cfa5c5c74386112e62229c47697272e67077c0fd82091cc63a0c31c842f0e221972b98c2230462395435597152e2601041208e7d2e2e41447434dd9846239543558223007630cc74186092e2a5c4c1208e7d2e6207f473182771bb204049a15731844600ecb8b8e87204e071473f82eb06060bdc73c8e0b1cf614043a69050ae5f021cb96c00f019131660908c58846308c4744572b844618b49bd97152e255ca67059727829639eab92c5011d595c8e2fc8776ae431e5473d571f9d8a3af43ca8e9aae3b26e43a289c8ae3735cc1148e888a13413c18297170eee5a24284929cae33107c0435717860a4c4ab8ac24304523a12b89cd71045635aaa76c3b729d95c4630d83f726bf4d7c0d8484780be039a2d6c0490b590e961d28846ae1f149429f554b8f8a0f041cc93e72a95126e20784b90935))))) (q (q (q (ReplayFast.packedGroup 6 0xf040b0899317cf0e549bf49938bfe007c4c987c507322f9a49fd2d90ab24af20a1caeb0e7e428c575884b12c23f7425984bd2a9627040a18743127d3f76575800d003e006c00a94e11096153449b85c711ae451c1f6859b066e3f7493889490a0214747be536b8a023592575c84b0f22231c96c855915d64af29a4d2d5269214548cc908107b94d261ca830107b94b561ca83ed0a32448c8cc82e707b92bae4258559078205842a683ed26920bd496a851485eb0e5409682f506fa1f2c5758980a69315642a683ed22464b562cc936aa57b0fb4006801f027255bc28c48c792d2231c42550979286256c84b8981257a4b5496cc5a925114b564be884b25a30ed445c52bda12e212c3c88961001a17ec2ff801f003617d42f6801519f21dbc4c0897d29c21d0c38086e71fa5477e2808e509343566c4d050cb83324c6a84bd0cb0f96477c2cc884b0a9a170c46b88cd19f2003400f801b002a256c4be909729c1432e3e585a723bd33e61f884f9237d263e1da90ca9313168c91590f49097212c4a1897725a2157c2da898f131233e495e899e99f325dc861898113134b442d18cf89273262449c4ddf81a6377a67cc97725a2157c2e684e719f225844c7893b019e0054425801b01ca4b444bb8ded0ffa25842fd85f513361bdc36f8e0499f325dc96896ff12c224dc0678937002a212c00d80e50ffa4b444bb8961001a17ec2fa8ded1fea1bdc4b9895f010e1b7c0388cf8a5a716d41f884f90b4a4b526fcc6fb2ced263e4b080d3079625dc96885fb0bea263c3c396771bda1bea4c7c0150bea006c42580ed12c217ec38083c91bf226024c1d6f3131d212e4c1896f12ee212c6f6897290974b4c42582a7126d4b4e42592d112b6006c00a80e72d294b464c1896e9097260c4bb884b031225ba425c84b12dd4a4e24c964698130ecc604511f872a4d22660c0d30dce0efc9b7498392ee33044c18936a20f0ec49494cc192ee33044b09107223e153c25e85bd27a2170446985af001a007c00d801529c2257c27a840f2dae23143c18980998325dc88f856119820fc427c91bf0a9e258425e85bd07da0fbc9e885c111a6235c87b914712e625f4a3389490d02114c0348155065e256c86189810dbe1e0c969511f930616f44b0801b002a03940c889431c3f033c6f04cc189c24eaa4c5c0d32bc9260e4c185bd12c24f4488f8e1f13020ef43c18cc10f7a262a660c5bd27a2330496c511fad72250a883c3ed001a007c2ad85a722464b444c2c5a72951260e2fa85fb0f964c8c37d801b2d720054076896109d2530c9c587cb26461b74b8083ab002a17d43c381dd218616e42de800d09f2064c935811b023a525c0bd907f02ae441c4c2911f1305441e883897cad732584b6b83f109f246fcb5c5703872a544ab5cc5bd27a225f470f89810f061ef41dd898aaac71becab1569582c21fea6fcc6e7077637e2ab3c18d21a547a600680151fea559c4af9471096e3ef427391e9126d59e60698e04acbf0fb41f885a729a126a64d487431361566e3a189a2ab1f0824aaf55638dc6377aaa5c4bd097624f2a96c3ed001a007c9f894cf0eda04e28f4c08700e235123e3c7c723d153260c490d2a98b3cfc1158fa0a46b13a406296b88f8f14b43e39234a98306243d04d2989e2062469454b5a7e24ec4a6754658b7a064a87ac3ed001a0fc400d85a3222a3fd42728557266a121436880c8931301c403789889ddf22cc24d4ed78ac20d3487a4e33878a5ce270fc4b50976257c9c589729b2f3bbc71982c10596387a11ad4c1046935fe6cb8ed7045235fa16ecee528ca0b7477454659dca0b4c7744e8b85aa3a2a9e8c96f275316749d453bd864a42b29d7d4c529694ea62cd92d8a71713bc9d55389a77a3af2984c32f02a94b661f6800d003e006c00a94e1290225f2968c76702714af63c3926aa5231694944c7c523bd49ae9739464a3e313940a151e18762503a8efc5bb02c24a228eec77f2759476e1d095409ddf38cca6482bf05923bba8e2c20b2d29230e2a181310652230a8c0c54f23f9454e2c685870a7d44762a591daa1ff030c040c081023d365e11d82251b2d345e2c18d16a1670cf496c46bf8d961afa82ec04506060712019c60b085e00ca82cc55f0f5d4076316965e9d2b05e4ab14d938e2603f41544d3f840e5a1259fc0f319d92cf6b4287ae95ef35ec1128d9295eb0cdc9ea4aeb8f0654b2573cae707da5202574d5b50a4249aa573c55b25212b961d5940e95bf153ca0749918da21c9a4b5c65515bd115e50f83c11322061c22b896a9323061c8a981a5143e4b9c1e0937f13220e541dd8d3e95bf12ec9e84addaa924742560c20f2752085a554c1dd2039278e2d591a493c30e649bf498da8ee103c9d74117948a045c51b87c502c245441e08399263614d41bf80d7271246fa4c5c54f1251045e1488116917f12ec36f92bc822f011c5228a3f1482291c08b88bf1486262c51a9151146e26349688a3c931b13dc19e877d0b561f140b08fe5234a0eac87f8903147612d451c498b8d9a25344a885ab13160e743fb498b89d21b342d585910f82121439587270c4248ea45fca47022e13a4366894d12a216ac45f8761238a1f0482e933a917f05ec51a8a1f064e454488e411789d21b3445f82b90652045c0bd939d223905ee33e872a822f22fc19482b90a6a) (ReplayFast.packedGroup 6 0x3ba296cc58b09ee15f499a409b806e13e427e809b2b5d4b5627b84fd2bb92d7e5ec814b16bd4b4e5eb814b16b94af629395349b6b089c6da4d59844609041158d95209e3562946d5cd296608a479a4d879b0e08ec12182291db1361e6bb8d87044a36626bbc22b047a35da93fc23b048630b259ac2d716693d762a493009dd31894a294ee58bce17a437c40e3802a006c0714e438e863f1247ec8fd1c4a4a3471082d71c850b7616e8ee91dc9216e42d819485bb3d7416e508b8df2426c8454e2591fa4a3416782d31c4949c68cb85cca4d70dcca5f523d804603ec03b521387ce53c48a14fff88562d5257bc5c70b3a3ffa4fccaf7047608a476949df82c24caa4cdc0cd13f124f6b1b8932927724f44cd8293127524f6148828f12790fde21783f691cb138427189de908f026c08284a5108d233e304863511ca233c32e492b876e24aa57cc02d15f13d861e38f60a3e3061c9ae4133805604ca40ec2cd103947a63de95d2958f16ac56351df8a9a4d2a8c2c55324792d5601a8b54a2bf15549384e95814a3a528aac16728c943fe27190fea29b0f14b9850df806a5c42863cf2b2cd1397e3098e5ea13308eca474e8b8b563a2a702c2371c090fe630d83f8900f0944403509783164d9282cc78720b131661668c589cf31a5c73c506180765a0a3d1c7310f4537961f88de482a71f440a94d279a4e039280dd4cb01c934fe01d8d3e99a7097466950078b4e42627a2d4b101c93caea5b80e49e3f0a3c1428a369dd7410c2f89082907f16cc41f4ecb8de65822764c55122bd2b1ea5b8ac69d730014aa944038b4e100a745c399218d387e2aa93049233153c48c4e058d2a401a701c0c52bd537fe2d595069bcb587c0724ddf8a9656026c6c0832845358e1a196029abb169cadd43038606011409c43f9806a0fe23ffc7ff230a126a6adc2051769354e2f385f30f1219b4b9b87769a9f00dc9a14cc1806e027c08780c898130824b4248a38c1a238c38888a30d712d5630d940103612bd630a8fd4956308f41218d6693630b241668f18935b169cb0a49ab9dda090c6bd49a9935207840f18eea935326a40f58f1e93533b240fb8eca934f16ec2cb853502fd268e2f4972293435144713499f9aba358c1608d5a93131854a4949838a6a165a4b4ceb90e121c2c75b496192c23cac13f8de492c309e413b8e029293090c4a4827904ee354a4a4cd8d04fe353a49fc2c91d151c1e7618eb50e0e3b0245ac5eb2425212e8b7853d22611e661e0878f81ba4c6a2e5c3b521bd13c61df927e828706dc80d40e58286059c4b0801b002a172c27880e5126e064470f44f189e225f42e5896f10962c2c46b9147119a15344b083ed001a007c00d80150f1e12cc25d84b512e6257c46d8949068a4f740aa812d00d2491c22894e10ca21d0c3cc478f89e2172c4b7884b0286059c4b0801b002a1e3c4af84e301da034c6ff478f92fa2c2c46988b301d645522e5c5cb109626244b9879123d225822e5c95b1096050c27885cb12de25843bf83af06621e3c42a96ae8f1f25f44669147275a41844b444f1916a1e3c27896f3146d13c69ce84f0916b13c411193ae8f1f13c48f8878e90b716943e3c18f0ba51e3e00d814302ce005427880ed12c2530c1e5816710b513c60a1884b12c213c43c787c72a5622d44d5899b1562302449e48b58f8e54ac0a1816709e2212c2fd812f002a006c07289610bea24dc06795628f8f13c42fd85f50dee050c0b389610036005407689ad1bbd1e3e27889610bf617d44cf87c709e3212c0a1878f09e225bc96981570f221dfc2b2833110aa23344b982a722da24dca66895e89e313c44ad478f89e2172e0a1884b084a256a278c14312c2172c3c784f112e51e3ea9589808b9717ec2fa952b0dee25cc4c0814302ce258400d80150dbe172c0c680e51c0a033c49b45cb92c21b7c1cc8fa30286059c00d80152cf203940818dd1047e260a278c4bb1981050e278814312dd13c64a18161003600542e5878f09e2256a2e5c9430b9622d43fdc52f22991e3e07387fa89e3250c2e5852f116a24fc2ea84f10f1d24fe4a1893f12c222d42fd85f5133f1bdc4d68ec2933b3f4c8ef8fb693334fc418094ce927f250c2e588c78a7a4b9a45ac189116a1e3e14789368b97250c00d80150b960f1c8b792790312039a2e5c94302c24b4c2dd884b0f221e3c2a085570b9622d48a88fe5133a26644cf83ab15e922d60c5895a8b97212c3c889430b761e3c2ab855d116a06242e5800d002a021c4a1816125a6212c4c085ff0f2217b43b7896107da17ec2fa87010dce35247e98fc31f6e10b44d048b590961e444a185bb0f1e155c2ae854102c24b4c4b08fe5075622d41d589810662003400f801b002a4f54a7048b58b5e269c3bf89a3136213d4373840f115624bc7a242f5916a24bca1b41439286425c0a1884b0b7a16ec3c88961003600541e0893f030e0bd42b180e724f2231c4af853d16aa33e4425926b1351231e46382f5a5b224fc0c383c102c2212c3c883ed0036005407392790a5e4af42d391230a2a1cfc17a4fdda2460c1c28a499385e20bcc28d493f8782006c00a931b01ce212c3c8893f13265154575c3c12e71264e1e0839507c524fe8a8852f07820fb400f92d9257a0e549a4414390961e441e08aeb0e7e050c0c391510a5e264c96a893e9327)) (q (ReplayFast.packedGroup 6 0x1a8c0d384fb09f206d43248605037e2fca0dac0b3015e316c35181a709f613e40da8605037e070c3118317143d06d605980af18b6069c15c84f909fa18f418b81b518822f4462285e307a200ac447888d107221cc8368ba9014a4a8c12881c1189200843888055055203e45a941b5816602bc62d81b5254609d413b831517720dac5d741b5815e316c0d382b909f213f40e0821d004206d402a827516be0dac18a8bd302962d620dac87b061e223c41c8275036a0dac40b487b84ee2eda435c2771741205e18a8277175d197e13a827717710c5e0f181f7188906d65ec8b99177102ce19180af18b6069c05680b3044606d4189826b0d1e19241918309015e316c15c836b0cbe530c60a83171845197e431888d0bc609d41878c888bc73104187c3d1071d06d61cd80b3864602bc62d86a3034e4a8c0da8361061e123c05983230bc608ec5d38277182906d60578c5b0d46069c189848f0166178c0cfc23b047e307a059c4fb09f24e12057c0ad09ee086411480b3064602bc0cf82611936484c1e8814e833f21ac43d8649015e02cc0cf81a9043202b427d84f905e6205c0da45e3842226a450f42eb873628da057c19f05d6197c05980af10d609c413785e306b223446118ca103d61a54a4845e384de09c4136886b18862ea42f18bf091a344dc1ac8bb88cbf067c32f826f06b232a232fcbe9016608a415c865f186e530c43288390452025414996868cbf02b405980af033e06a4435821909f613e427b82f30cbe06dc0e182670d2e4d24302864910d2333c62281e3145214042398cae90d3149c19185330f6a07dcaae8a2e8cbf067c17980b3036b08a42be83230b1a13dc2998527147a1fd467387b3148a1d0c52140b3833e02cc64282e5186d02ce0cf886b0452025410c80ad057213dc0d5802d0cbe309c43480b317aa0ba45568be50c322a8a059c02d035606a41148095043202b415c84f7190a0ba46269349155a02cc41a902311a206d430c8cd8955b0a9c1528aad228531360d58219015a13dc6688c4d0a3a0a448a14cadaab606d430c8cce90d321a40cf4c278356067c10c80ad04c221a61718c848cbf067c434826f0cbd21a643481ab015e21ac10c80ad04c2309c1148a40984f1c6c66e4869805a08a404a82b90c2a06d4a47885c8cbf0b8c98b40af833e0ae405782eb05c6197c61b8c850452530c42e886919ba08a4b5e4b63805a00ac5e7465f833e02bc17182ef05d606a44358229012a02b415c858b09f613e427b857d0d2e4d245f4802b25de32e46138c77198649c40f7955b0f2a21944338839114e2244b4380f916c641446568627007a181499a8633083e197a977c1a9269208a404a80fd25de30a463c8b4729854c5e1ac8c72a5df49c413792ef21320d6461152ef81fa08a404a8b46a4e3183c3058c34815f02bc5f44cc58c121aca057c57d015a162c057848a96cf084443fc21700b2495a057ccc5033e21ac04a802b01fa08a40578835204606a49a480ad057214cc293887f16ce556c61b82e505e632143db943719cd2d9e0d4934919a121fe0d48697043213ec27c826103861814324887b84da31420cfc19f18d921b6640850118e921ae1398ce2833f08642c7858d0556067c1c28380902f070c97782668d1f13ec27c936c8bc705e41eb857d0a4e178c08585cd0325178e0bc857d0a4e49c40ca45e18d561a5ca6545df83fa2ed22eec1790325176e0f38c28833f17740cf85db0bbe52cc17b826d1881177e1368c148bb717741148095057206ac01685db0242177c5ea419f8bba08a404a82b9033e17845ea8c1d005604842ed45e1833e08a404a82b90bbe00ac09085db04e22e9c99982731861176e5b385db0435177e114809505722f5c5e782fb005a2f9430c81b510ba21fca58419f8bba067c5ea82f717ad067e2ee8229012a08640cf80ad005604842ef887d10f621b4139821b0bc2207c026868f03aa07ec63f45df824200ac1148095033e0ae462c82ad0bc6177c10d886b102e4c5c0fd81b7037a31c4b8b8c80a62f01340ea4c0b96b60bdc5ae468f834a163c2c584f909fa192499981d901564c5a2eec2ab045202540cf82b90646177443f885d2986302c01581210d1e316415685e30bbe0c5410d886b102e013492b94be8d1f067c43e887b10da5aec10d868f0bc209b440f804d18a2532e27d84f9034a19240ec8605037e0c3c3128c2c9817302c2ee4ca38c921812605c31517a24ccc1388ba090ff21a443b821b04e2177c13682ad02422e849998bd08bbb09cc114809505722f8c64a81210bba30c4a61885d10d221dc10d85df05591776114809509f613e40d1830519c2316443f887b112221b4b5d821b1816335434785d90bba09b4137862904b618146258ca30c860f5c6658a3703ee1e54148865aa98700b40f581aca97f31046278305182952de056857d07e6162c24654b384da30fa418c831016552c61398be2a953053c5a552d3a5a631c2a4bc0f31745523e43496baa8cb0c546245451914e23e447685d70cb950de3ca8a42a847041ca9c53f184125a4a9eec5310a4e114c23a8454a7ab107c42153d180764ebe27b84fd05fa04fa9b2c10f04c94d7620f808ca697187438f8686a69318f49a442f989ee13f417c9732a69313ec27c861d25dd4cae34b86faa60b013c07a8076a60300fc0a04ee98fd6) (q (ReplayFast.packedGroup 6 0x14cc0da85db03ca02cc0ce848f04a2193c6198b72833b176c0f08c368167176c0f281e1015a162c27b857d033a02cc0e08b4e833b176c0f18033033a09e463f419d85c60e140cf85db03ce067401982e505fe20546658c65199e18ec3968316902b02b42be858b0bc50b8e2ed81e703ca078c0ce8033015e316c0568c0b05c62f5c6388c91192a323c17282ff0d2218ec2f08c61192e322c39686110a020fa446588a711c50b8e12682f7186631e20cfc5db03c608fc121819f24fe324417b8c7a833f0a5c11f82230bb607940f081e303be02bc62d84f7102a2d8c5e780b3183a2d3c0cf82e305f6306c61a947b0c3a1a74056858b09ee15f4612881d0a021f444e094d10db52056a308c0a8bb706d4628430f84fe2e9a026c1a709f613e402641b5836a0c3c32185db0bbf077c5d545db8bb607bc0f68b648bb72d3c0fc8c28861f077c0eb41b5861e177c2ed80af18b60c3c24781df036a2d741269027296e2d820dac5db102e02bc62d830f091e06d40ef81f503f2205412682f7204e52dc63a4815805602b46488c9718e2323c17296c10bc231845db8c8b03420484049804f07d2140440a889f11c5205e18282ff16ba07d463845db815e316c18781b503be00cc2ed81a72d16205c5b6904304fe2d1240bc4f909fa00ec6594633998e1f6466745db891e077c0fa81f90bb608fc01580ad05e60bfc62f8c7903420484b6085e1176618cc63a45db847e00ac05685db1902333c17296c10bc231ac5e28cb503420484319c093009e41b41f491b28bb715f42c683850ff203e4056858b0bb6178e24685e18b1613dc2be88430886122a2edcccb198e1c243ec8a99139213a4392448f834e13ec27c869d0c521812187c1b503be00cc0578c5b09ee18cc321830f03ea07e463c8ccb05ca0bfc17b8c65199e323c0d0872d047e0c5c1289027147a14046574317991e333c2c6857d0ff2331c38486910fb21844358897b11e10c3e32181b503be00cc0578c5b0b1a15f41878b6d16ca07dc6058b5b070a08fc17282ff16b22dc40d0872d062e09445b487f90fb225ec824431789ee409c51e850116c10c3e0ef80af18b6179c01d81c909f213f40d380592dc506d601980af18b6069c15c84f909fa2f8c0da83170c862f740fc8b490076016401080a5061d0c5e15c81b500662f8c0ef85df169207e45ee96c1061f09fc5d041b583be13dc5b18bcf047607bc0f68bdd16925b04a3d8ba117b6024c079861b1545013634e91d680672fa40578c5b00660134951839b193501360268032816707842ed404d809a2d8c0578c5b2546088c9998c51057230dc0f081ad10c206b44328839051e02e2019c04d00660e1411f88210166077c0da8ba7175207b43248bb5168906d60268b63015e316c05682b9012603cc8368835204606d4135848f182a2be462441b583be069c9a481b50d1e192460a81ef188906d615c8cad17e63052059c821047e0e140268b63015e316c35181a7015a0ae427d84f9016641b441a883720462234a4f8c150c92123c302826b0c4a0e3c18883cd06d6308a059c3850d46069c15c84fb09f22e9c5d481ad0c92123c431860504d62234312838f06220f341b58bb8806720840da804d16c602cc0578c5b015a0e6c11186a3034e0ae427d84f918e2307c620826b0c924d24302868f191e32b43138c9710ca322c453803303ae08045ae41b5809a2d8c05980af18b606d418b82b9061e0b8c17d848f189e30f460a823b17490c3e2478c3e836b01345b180b3015e316c64281a7015a162c27b857d036a07840f281e718522d3c9a481c1a8f612320dac2b910f60b8c17d8277174e2ebc5e2823b035a217443b8c58809b02cc0578c5b0d46069c2f181b505ca0bfc17b865f061e318464b8bd7191e31040f3887b0056069c35185e3191e13e427b84fd014a4a8c0e0802118b2013402a887d1816229c41680f9006601dc9ea8c8a861f0c3c2c7857d036a0bdc17f82e5015e316c0d386a30bc6163427d84f90bc2205c5ee8be503ce21ac9518251036e070c5ef87f90e221f6456d910f17960f640bc8b42902f0bdc17f82e5102e208613b8bc6902f069c35185e3057216342be92a304a206dc3fc8ce70266319463381e7181904ce11f80ad0b1613dc2be812118b221f443b8821111204cc1c783930a020f2c3ec8c07196205e442196c5031d178611f81b50cbe02bc62d82ff05ca0ae46278bd1187a17849518251189231643ec91888bc308fc2f0465f83f62fca2f0c02b189e30f45d48c5920da20e443e430f836a0bdc172858f0b1a0df20dac0af18b602cc0da8c71049a4a8c2478bb304ee30fa0dac0b3036a31cc0578c5b09ee0e1411f83cd061e28dc0a783dc861f069c35184fb09f2070c302864904ea30fa0dac0af18b6069c35185e3016631e427d84f909fa06d412881b70386070463d86050e22192461f81e7145a09dc5d980a5004201545ad80f9136a2fec085872a836b0d6c35181a709f613e49518bb306d609dc1868c3f0c5a328a059c0af18b61a8c19180b3035606d4111823f04864a8c187822106b60dac0078c91176e178413b8c40861f02bc62d81b504464a8c32f830e8bc713ec27c863d0c46181218bc48f18810c3e2478c50836b02cc0578c5b036a09341b0848f015e316c1ad8395146e0f3c621831518c506d605980af18b6) (ReplayFast.packedGroup 6 0x10ac7584bb78bce4a925d9d2490b42155c86784df010d2ebe1e183e28d0b430c1e18685114a1e344084ba987863aa25d3c5a30ba52e960b0837e974348fc5184b998be6417a5b6c7c50acf16ac2b34b6985720c7c0464b658f9642f25b1c5a70ab6448a5b0c2df24052d7e1dd88b896bb1f2ca6b4b5b88b647da28fc51f0e2d2d668888b4296a70ec49f04b4fa1ee44845744b49a28e5494096915e845f3694773822f1e652d1615e82c11e310596110938702ca165a283c7472322464c283432d865a2a8a5a1c5610f0e486a59cc533200a451257cd3071d0e1eda579c34d263a1ec24efc3c713bd2bc602a84a502122ab2577c2f32a512b6e3828bba95af184c01783f495ab1c1495b4aad814a039a551c32f066e2b320f9c60f03e63f524e6c7510e7925ee2d5848a928f1ebc3db834b28a523c60d3836b19ad23962d391a491a3156c29f48cf83fe5282465c62904b6413a448c5491671223ea13813c911b09cc744487b902a3aa2439cdf710db09dc792486b800a4b8a434c6d110c7031424548379de20afc773419d9eee0672410c007255520662ad8818903b0fbc0728f4501c61bc425848198c661d8c3d7440988123e9240bc54921a920567bd83db1f1d1cbe0988a5e8c770cf409887471c7518ce310861f224513e66ae93db2146031494343cd83263a92187c7870abe476430f87b6860b0afc72242e38c8e10720e0c1c1002207720e0c139000a07720d6c05f283d067e9998f24833b40f431696888267133422d92c9243902ce1c48a34815f02bc3848713197d02be66a870d197500ce07c80b8805702bc01982b9016600ac5b18133033a1634299880b035a219441c8863111a326c8368bc7071e0f2c1e68c11195205e41e440af816600ac5b18133033a00cc0578c5b0382067c5f482e304aa1a7415c81ad10ca229c17b8ce7073a1b6c3139051196d0bde3f5928685c7338c5f482b9035a219c4488865114e0b8c66887290c6a183c82a879109f613dc36484730d9a1dbc65b905119cd0b8e334804c833f00cc15c80b300562d8c099819d035a219c411819e838302cc0999574833f338c66e86152d6906760158c36826708ec01580af18b649fc1118033186259ac187402b806602bc62d81c1005606dc099823f062e0bdc64a4133805606dc09981c1033a02cc01980af18b60b8c64a819f05ef59ac13f8bb685c700ac0db858f015a067401980af18b6162c27b85310a6614d4171848f0c9e074cb3581fd03f655b418283d1029e05f4a4b8115102a2732171c19d00665c2c01581b7033a00cc3918a40805704cc0e0819d016600cc0578c5b0056287c12882f7198e5c2417142f7806602cc0ce81c1026602bc62d802b143e0944171871129d1067e6488c95191e5c2434886350c124a0c32d402b8a6214cc111823f062e409c5eb8c95191e18a42478c8b00561c2c0e4864f00763bac5ae8bb701f23762099c1c1033a00cc0578c5b0a6214cc099819f044618ec18b419f826606740598033015e316c50f8251033e53a4171c7231459067e0578c5b016604cc50f82510afa07040ce80330b1a5c240cf832305ca0bfc3fc82e319c2333c63586350c1228b44a38a310e4a12cc17b872f2b62139451542f783421a4440c88f52d690b8e3c884f70e462b520cfc0b30266287c0e180af18b609440e0819d033e1e4427b84fb0ede0b8c5148a310e8618cc4348c80833f15f42c681c1015e316c0598133143e09443fb413383820bdc18b81b7037a15f40ce8033015e316c0d382b90b1a13e427b84fd102e0294473802100aa085417282ff0a3a1fe451b8a452e1620740cf83cd104232845ef8c67026633620cfc317015a162c27b857d033e2d7442180f911ca122a410c7d904f2313a40ecc9519aa1f64670481780660cdc18281fb102e312c13b8bc0902f09e413f8ba8902b04546108ba2862f08fc1218c90860b31fc13f8bb285ef06dc0e0819d006602bc62d85310a66123c32781fb190a13dc17b823f19350bde1978a37029e0f9a171cc8f18e21e5464b41c1833a00cc0578c5b015a163c29885330a6a093418282f703820c5c171848f102a193cb3581fd073a0e541ad8807030a4e9c0c78c1085c70b8c6634815849a14c4299863a862f0704293819d060a14cc17b87b5015e316c12680b3006613dc2988317204e2b5c2f1863b8c52123c0e488dd0c9d178e5ef8cd90a0232c218bc1c105ee02bc62d8361062e2f7c6338c7b062a31240fe85db82962da218bc527033a0c1429982f70f6a02bc62d824d006602b42c785310a6a123c327966b03fa0e741ca835b100e06149d3818f292e271a171ccd90f2a31ea0e0c527033a0c1429982f70f6a02bc62d824d016600cc056858b09ee15f4355824303820fcc421848b083e138426f84452e1223945778af315e203e45b68b652006233a0e0c6ab015a162c2be848c833b02b42c5857d033a178a0dac1ff28c9067e6488b5d192a322c12180f90046184cb5a915d11f106760578c5b015a162c2be848f04a20674334871f204e121a0cec0af18b6123c321819f033a0bcc17f8c51190a0c54636419f815e316c403839d193506760578c5b091e190c76a82510d3a02cc0d384fb09f213dc11f8a1f04124c7433c8843033a2f44841886a833b13dc51e8a4310da052c1a194a8816700cc0578c5b0a62)))) (q (q (ReplayFast.packedGroup 6 0x45b6918890e8ff706243fd916e874f0e9c59349cf8b5e1dfc19b8653096e45b4207890f245e22cc4e7515da1ee172a17ac4c505ea22bc8ae518982ce063c0a95167adde41928aec55500e246a28a1c3ab22230e5c1ef51098cfa06dca8450d58d9619cc39545d585ca098a269c4d30ba942260c68fbaa0df234c87b914aa0ab0e5c9bf4a798b22164c1be47e5ac464e44b18430f861e1f9453c909714250c3e3f29055261e482c87d816714f2434c93089c109661334543830f151129e63f29055261e482c87d85a32a1a2a1c5458a89151a29b43298a79256a576c4974a798dba1b7c9fb8a78a0ab0e9c82a87e520de37b454487e520de13948e5852d21824e740c689c115164ac4546504998fe1c9c2fb845b209141be1d3905520de1f948448ff52a5606344e085a315122a3453691cf0aa601c495d9211149d42be038929ea1131f940c689c10b460e9c8379055150e2a2c54490c30abe3fd4ba7927d151a29b453c84b30f7a1b7c067843725fa44243ff456f8aa6103c36f87830add41be3f2818d13822a1ca1c8ff514d9417e87b9576978b18f43db47e5874e2a122fbc72b090a2f14245430f94da194c82f40138abe1f943c3830f002617dc0d2800b03461edc3438087041d417e5098a6d086e29e282aca850316284a828c5810b22121a827c72718fe412622e8700a00713a4368923528f61caa3bcc0d30ef11d763ae96f09fab1af4b654f77a15e56225b6c39f16d93db66d98f6399b632ba7a1c4e12b193d064218e029da7031caf74e879d0e1ec2448c4e12a3120fe274817a874f0e9c448883f1da5204e3c388129da72a2c52f854f2b6a237c44d832f075a0a441e98a87070a0e2c144828f147a3b4c5144f3d817a478a5e4c2151792084a769ced3138120fe545854f2b6a20fc50983c111ae451c46688d311020e5415c91fd151a430c4ef8a8905561dfc8f2906f279e28a241fc8d7228e234c07589630a9e0ae48b58a8d21862a243bf8337287a10441dc883e9e2b1dfc19b95029e0711d41354eed87363b4e0db8e02934f061ca894891874e153c5278a8b0652224452f964d07124eec9e68a8d14265b5c54448918a9e4f3454490c323fa2a321d3c891134e297c1ce83a7151a4ecca1043a7865e3b4c54382a3053a0a9c5148a3d074e2702771c2ab1dbf1dfc57cc3ad0639269e4488a5f2842293c1948af914263b4c4d38a8c9da722541c290f2912b0ec42a783d3112a5b3a57cd63522d60e149d98a8c934f5b7c1e39455075a3dea448caf92a563b4c54687c50b5616f48e78891273a269c0c389c1150e3b66aa395bc934f0f040b08181134e032c22c845b150e2a2453c86df09763b6424c88b711a624c42e0856b259d3b6636f94889da72be4a958a8d0b56473c7694af9aa562a3457c839907821f140b0837d2c7a46fc22e837f0b563a2c8a0948721063faa769ca8923f6284a57cd16b1425231e1cb969691332f3cad64897877e5b4a44ac56b11311e06463916e8e9319f457c4741876e1ef4b3687410e920ce44498895112e438c85680eb29da435c8a385210f0205640ad816d2c72459c0a88691009e00949284ecf8dfa375a742c40f0f7a0efc06992728adf4bfc2b792e085873c447ce82c31ed938ee2d191a49c474d7c1fc473b8b760adcb1e873b2df123ce37788f29c370104b494dd998be209c08e4db583d626a23ccc1870f31358e6b18fde9b131f1465f9140966b36246bc823d1669362615e82c11b112d165a28f631dce0b5c7ba4d799af2090c7714d998bd65caa182cd9905760c126cccf6705a238d26cacec505c238625a2cb451de20b2c7c54d71aa5e4c4c3f94d5d99a60d1c36a4d5180a218e497b4d1fa4ae1ca2670c8270425335e108821700b2495c5d64cd59cc207bc75e4ccb8f8a0e0262fc3f118bd32fe2c1838098eb31d479f823f1b3932d65df8cb199623c9c1378f1c996309b413a8f4283d732d46588c1703d607847904cb59de207d40f18d1f182e3b3a659ccb11de207d468f4cb183da07ac69b4cafaa46089cac54cad87de0fc425480e4995358849f6822704823b62652c2091979328e157905a99431a8c3804c95869a1ec2647d3c903913226334860498ff1c9c31e872a8f8316a43e087570fe9317e1f78c5f01c931f61cc94b898f3487c9bc4c758452089c6dc4c7398e631d41148db498eb31cc79e823f1b3131ce120824304563652636c4f72de931ae82281c500760452632c23d1ead318e6178edc98bf13742554c519dbe08f47af4c4d84623a12558cab11cba08ec6b84c4b81ba549a622c45b28fd310e01d8c3326261ec261fc5a90a3530f6114822b1ac130d6a97928c986345c48914c2f844a08ac78a4c29844a08ec6ce4c278d2e1c648444c23a976308a612c26f1e09308e769822b1dd92dfe5e3822b1c4509261248c2316fd20deb5488371c4d308e11e8c69057a31f2124cca50492090c6174249857a09246344c21802e00240644c1d800e50fa60dcd8b04523b7260ac0390271303608680c89817090c7764be3acfa2f8c16b82d91c4d2f8e71e82e11de12f76311904e97b72f6c78182251e812f6e115919e97b318b49bd4bd39e6e089411582291de23e1c36a8daa97a307fc8ab4bcf807607125e3ce29047a386a5e2c0432d7d2f0607f80f51aa12eeea27823d0476373a5dcceb71d56) (q (ReplayFast.packedGroup 6 0x25ca3689c2812f24dc43388232d6a3e8c31e958b09fe12cc64c8c9d0b7a166c8c184f311a6235424880eb0cc6035404c80970af61eec34990b90d6e4bd43e989b91f4a444c95340d590ba20f4432881f01aa09ec0ac816aab171c0c38e86b30d223e8aac0c1c903fa5472abac8352046332274acf3f1d2a3a920f9c027168e07ca101c2031e4955be13b8df691d31c74474405f80be2ab2ab6c8cf2ac709b4792555da13e3e8aaadd66b1bed2dd601b810f16e931563828c54aaa709c41368df71e4a07f4a504bb180462ec44199304a62b3b54815d54b1e7d2b5e20f861315ae090c81588a7262a2bfc07988f91f2e02546fb95531e7d4c5601780fd262a02e257fc02f15fe0fd2aa9c44b15e23e6c56d8fa2aa9709b479282710c8607fca0ad0431bed40ae017824315ae40ac05c50e582120222664cf010362183c0f08f9b182e3c92438c1fd10e123a631e820b21c9217e6dc802301f23c046d981ed0c36505405c482d83f209cc79f869d085e183466488e911da217c416860f1eca3c046fb8251210552562159494aa8f02e481696b2a92b1834a4a5535892629f274ace9504fa3e3a0cfc19f1e7d54ce2228f92a36326d40388a24a14f3e8c5788df69763024c5d847418e82429c8d8966ca9ef1e0ca7b5527894a403aa92c561011d547613c8f2492af255c53455198b4a5472a89c293052226ea269c55d09a51b863709518956f09cc79f49d1aa2627440688ab6aa4728bcb868a30aa3f033406989beaa332a6c3718a82833f09b41388273033d544e4dd80cf14b95436532874314bd2f1e2f585f90db52dfe5bf8225178d541e1188ea2a9d308ec72d54e7806e5cba21cc0370871535e2d39426a9a3143c34d54cfabc24e12a66c7bd102d302e11d8c0aa99704e441b54c389a2116caf391a4926b0efc49a898aa97f3de4a5dd51f1f1d52e616682d906392b261388df693db45449f3852f0252509a4ebcac913ae01d44f64ac980e201bc56454b78dc21b9c59153db88b64f6aa27d009289d3f7e19b8fdea9672abc49754b180861212a57c1b7042552a63858f16a57706ec95d419f9f46067c6fb5497a86a20da8d7c551235d3fce1cf86cf1fe5317e07280dd18be349a9bec223044a08a472d937d1ad951860039460a91f13a43668724a9130314ad65465826e169cb0346c3873e5b34a2286c2a8c3117c99a544fa7820dfa80bc3d3202e561a6c9c2431b254dce1de9372895f32b4257502f817a40ba56dc60915b50cb61e5832c9aef090c6bb530d82064d0a712c3851c490fde30683f6a4ff1f2c93f41f3804e07ca5e1c7cd1785353e0808d4ea5730bcca994e95820e3a5272fc0291cbd426602f96708c1f183c84c4a5f861e297a94bc6ed0dd21bc40728604a1c34c9437486ed2d1e039485a4ec98aa24a5a21dc5e7087533d62628ec8967f0d1c9864ad58f124ae2451c24311451426316850889af135cb7646e5826243822b8c63515a910de25c843687d733d407a8b3e80a743b42b8877d076220141a185b10aaa0a2488386e504f25a044428881109a206c487841100a653acac384290c160faaa1fc0f319f537e63c58df8a7870fec9e149238686248a177d24329690bb617682ef210d50f6157812aa52718cc34149ad826e26b28c8c55723c545663739190a05f13a48174c89897a1b9c9494bc9a7be4a741324b29878e1f2c0b08b291e8a0e6c95289df043a087c15782b1104e2ca45e486751911443e3af91588ce31e1c3388753221e5b528e1d00906f618128acc55b238616a48ac86cd0f8a1b1a4e6c2bf1d212066a4083ed0a2e1d7c2d4855b0f0e489c99287bf2cfe20643d787f50d2e42f41ac89cd11161812871c56b21c550de3c396d516865c4c338c55b0ec619c43d75421a53a072a434c4e910d14c6698c9666a8071bc4b6a4e3f86f238fc1bf51718b4e598c9649170a7ef444c97c4febad423faa9f6c4191ff54f863789322a7ab13dc80385a7279f4024b6d52858f1245148049284a07f169c81f51c7873a471a9ddd12d05fa380a8e3c76702c213dc2dd87c50b5252048268ff2a1c7438c1e98521238d146625580e48803100428c46bb8b76058435d53a789c659529c2c69b0db53d0691a920b1e81474e8e9830aa6db1b442748e03246a1c9433d8842a6bf1e0c883513f8cf644fa999c21f04cd4c6613f94eca24f16ac8934895865e225298bd2c9258b122424583fd258904ce2d18132a3a7474c1845265899a4992835c7b320d61eda903c1a50346083a282d2070a094bde724870d1ca14bbe1cd8a44a5c70e7ca0152e18b563f9c2038484a59f19fcad344478de2111a964c6d7295d494e088826aa46348c492952bb8bce19d4a8443cf9f1e0f3c7bc52b780e212e46a14779896e1de2956c0cb0dba44c2941d2e7253e1e348075131a50644c2955c06729cd4a961cd96eaa53f0f1c7fb5287a5ce4a0e1e3853d24f149fe1e3816107052fc65f88277174549ce23484790b2d49c61318e1b04cd498684f8d7ca4a3034c25a9318903b0fc440e52318de2039286cd0d92b6948762f4921aa40717cc901521b88c61bea909d135264548462c1817ca40717e437d51f781ba2422581c0dd160547d62af91e389ce472a8ebc6e329a946ce19791f52d6146a636586750e55467e14789c0a3274ab4497519181a2126a8b7c3c72195) (ReplayFast.packedGroup 6 0x1c9c244947b08921a1c345843b29065bda0f6c0270066082c311803b089607b4792956f0407015487241ed88960164321808909d21a1a06ac44b11d1025e01980271866093c79f820b15a6558a019cfa11e0208f40198f97012e3e6c06a8db9033f03f401691610c1d035678080971f3607bc019872b1f423e5c389802701aa3c9413b8df702022714516828f04ea0844a5d8a6281ab3c0404b80330e563e8401392cd00b2495c01380591f3607bc7cb8713047a18547d180912d6615c431a810111ea107c2158089204623ac7c9820115ea196c7bc80311c6e2c4472240979f4200cc7cb87131e0208f430a8027012e36e4135848901fa00b4a3d80b92a8e169c41d8fa30916208c22f86b30d2a408479f40978066009c96680a91e4a09e47d182771bee026495180c5004e025c7bc820d2a71025e13a8f8f06d60c547b340919f463e5c6fb879f2a6900ce7d08f01047a00cc6dc826b005a025c79280a91f361c440f7860f29222194348869510723e8c79f80b70122408204bc02d047a185401381e115ea21944338839104609b404b40a9982e009a04bd06d2d6a429c79f40339f423c0411e8615004e00dc23a810f1f2600d40198f9b0e2207bc57a8b5510ce107c4118adb0d663e8c34a8f3f15e237dc13b8f2500b2021a019cf01006a3e8411e861500663c940f08af510ce208cb5a8fa3009f0264578956e806701641028b74804f34f40138033009e088c04b8f9701fe02a46dc8c750d3a03547cd81f9086202c48418df68163008c0498f65106602c206acd3d004e00cc0278223012e3e5c0548c7501aa3c9413c819b9f464a8cab740d58d3a18a40ff8c8e815303fc2408cd31f26077c014842d01523e6c38a96750c1a35444538f2511da07ec3308f791c6e052c9d88e44815300a40ef8ca503fe3de4792805100ee20a445083f50c2e3e9418a90371ecd025e111847308f63e4c6dc8c75005203e404b8fa3254637dc04980b1106a40a4b3a8f9b033621b204bc47b1b7211cc7c98477105a3e6c38f951d0d3a449432181ff17a2473c848404f8066009c69e804f1f2e03fc04b8db9004602e441a883911d620ac43a80a901aa3e6c0fc84310e2a1984154923d17620d0c0288df71ef23c940fd94a081ab009c06a902a83371c6431e8697119e07fc3dc8ffd0df5035601980271a7a013c04b80a90e32094495180d481533e8c55b8fa31a7a3e5c07f82512cd637dc08c879f0926277204bcd3d009e3e5c240825d19a63e4c216809708a228e204bc1ff1e4a09e40548fa2809f11cc23d8f931b7200a407c80b9106a40a4b3a8f9b009e3c9413c8fa3033640aa027c71f08e63e4c0d1864303fe4d2c848841f09960fd407286172a963e9479f869d222651a2019c0271a7a3e840198db90046090c07c80b9106a20ec41c88eb2052208c43a80971e7e013c7cb84890e26175c0cf8f9b0c1207e45ab419f9b72090c01180f9017220ec411883511d640a4415883910ea025c79f804f1f2e01243178c99193a19440cf8f2500a207946c98077065e107c2138f79108648bc10493f12abe5bdc517419f83fe2efa04bc2430d2a552c7cd87111989013e121804f1f4603e464d8c9f03363e6c388860903f259d42eb82a91f26196c2328471033e3c9413a8096833f0d0c32f8f7883371c7431e952701ab37dc436863d0c4648a40ff8ffd0d0d013eb5a827915b6184c3088f251f363e4c7d2864303fe012422196ad2a521d9c99b40339f42009c0198223298a427c69e819b1f2e03fc7d180d5204e077c0278f9b0c1210c462a88ed117609e42648f2511ce37da0cdc4752aba03567c986131a7a03547cd81f92d4a59d4b068c5481ab32f4027c1ff2a3900ce7d080331f2e1c4c0278a410e4e1cac06a8026809f34f40198f9701fe3e843898027018a093c4e28f3f0e4e1cac564956d004d00ce7d080271a7a11d47c98613009e00cc7cd871103f25a94a28967480673e840198fa301ab32f40ff8f250153427c04cc26d1e7d013e23a8f930c26009c69e824f1e7e1a540278f9b0e22414cb3a404f804e093c79f80c51a7a00cc7d186230e3a013c4e2809903be07d41518e1b114a3de41a489ba8133009c4da81ff2ac5013e0138d3d01ea55b46fb403388ea3e4c30996b511ea40a413c96751e4a3e6c32181ff197a093c79f82712829009e69e8f01004e07b4019804f1b7236cc42f80f91f2602e423e846b0c4e20d4811860f2926527c7cd86191f4a035404c8fa31cf2067c64d92a3015221ca04cc27301323cfa06ac2b908d611f41f6804f1e02550c13086d901323e8c31e92c90e6a3d9c16d82bd21261ea47bc40999936327c13e8097a4d63e3a027cf0103da009c23d84811f2e3e4c30d842d16aa0fd41118caf115220bc982955a806734f478081ed004e3e8411e8af510ca20e402780331b71013e7d08f010c2a08f469e802703da2bd443388232d6a3e8c43288a71936327c0278f970e2603fc72f86b311f63e4c34a847f08da3cfc84f926b018a3e3c1e789c5136a09d4101872a809f3e847808615047a34f401381ed15ea219c41196b51f46013c04b8df704e2427c79f4097a546211cab18f3e809f3e847808615047a009c0f68af510ce208cb5a8fa310ca229c23a8f932cea3e6c31e958b07ea107c1fc83e90336098c06281a70d46549c6fb80f5009e))) (q (ReplayFast.packedGroup 6 0x27d459b943916392cee45d846114ca3fd452d89bb14ba0bd4531495792ae298a45dc46109ca49247fa8a5b14ce26ec532950d215d1186230804e8c572a1cbae8a6c8c332a6454e8aa114ea272417a8a8088c30e1498791150a563184293818f1ff603840518e3b0f762cec272846108b622ec92490f50b463fd4645897f153e272c54696132bc61d0c30c862b1a95322e1c2930f222a14ac6308527031e3fec07080a31c761eec6458b3b953a2cec5504c61917613947fa8c6114ee272c95b8a8298c33fd427288bb18c2322e3de83852d9d318653a89c9256e2a0245dd1150a56139492485a31fea22ec22d8ffb00aa4bb462ad2f1255122ee45d83a90da2413c2fb48bb917601a41c2839b239a30d40f786ab18aa2a7c92c8a8c98ab31548cf41ef89164b34244845d28f6102c0f7872098ab1ef42cf9639229e247a61ac28f1391305e02d8ffa97af021c5e8c05700b6404a4fccc3513f12ec652794fd14252dd653895c922b229f25abc48504be121a59eca59027a18ea597c29f138d2c9e2788a5c95ff3cf4244404b818e012a57ecb2f067a2bf257dc33d149921e643c8e8f05c2395a57ac4f7299d03ee4d287731a6a3dfc07d8da895b718ec52b4ad7a5464c6a569d0ab02d92b2e1e59189054e26ca564c77f06412ade39f8743210e2a1a4fbc29d054e26da3a0c3b70e8215b49de49ef85222a5a4f2ce3b01d9277615a83828fc3299c3de87e1123e417c50649118f7a1df448891748a0b167c28249d9ab5629624c4c0f701fa33aa49bd0c90fc3167c3f048fb953e1b9c53f48f980de01d44fb41f3812a07ca032c06503b923d6128902691e31a5c82b48ed90ea451487e48eb8d3a09443148c8e87ef00a41fb48e982024fe2473c5b924d5234601d81ca919f156c3a987ae828b0514a63451987de0fc428c48a78d3a229a45dc00f27491a1e224803d0d0e4b64a41843a9153307c11d8b88914f1f140b248a59abe36bc2808db691431d4483148758c4a5b1a438c11102f921b6324968c90cf0014b9646b98446088235ac5ab18f913ce38e84f28bb31ad42ec86b890cb010461081390805217e04f824f274121763df90b889e718f4a93420380ae42da06ac223019101de2c1975680a3014403b40898076035422584f30112080ca90483d905a1fda3dcd3870dfa426c95187b89067071c0e285e9279120be2c0904a905b160497948298b064ce20c0c1990301207e23690768fa70c5463047b98c8e12aa032c45b00c91cde3aa92968d6f025457f46938d123b8415f8e208d130af416a8e2e8cc313dc468465f8d464c0a32dc1d1146118660388a768c27405453145d78c7a426a027d513009d15ee3a990a48ae332f40e281c906921d943d844c989920a2414589ee899327641478aca89272cf43db44399aa61ec2213cb2d15f64ff459343f993e64ff44f243f58b765c3a11bc5250309081637880e50dda1ba48c588f116b907be2f3870083db18f4311868883631cdc8a94093812634e407b8cf6833f10e410b40b9a4ca14ac23140b5808201242464001816a000405c419b8a6616344054077804601da05bc02b171102a664b8c8b0a022f5a04cc23d1f31025e30a90251311024e07f80f51be102460d39008809f2714019c28f14c500b6359902d012a08dc05b4027805a024c0198027009e18a401d82512546025a027d5531e7d00b60198f6d1e0200b47cd81ef01223e5c0548032805b3c0401980930d2e024431e8719005a088c6d98caf1cf24a8c2378483034e1f1437d87f51ffa12ac7f483ef216900b6013809303363c9404c809301223e5c019802719b636e401680fd017220d4811804f1bee21b40cdc63d1ab5013e0d38c9b193e01540278c271e4a1f2c0f081b11f260fb401e90652099024e01980271f46024c1118f6d007618a4ac040939f462adc0488fa30126066c39480331f2e1c341288a40833700cc98a8026812702447cb80331e02024c7cd81ef0153067c6dc84811ffe3e4a049c0931bee02a443640939f4654740278026812300cc013847b012200ec31481ed044631d40e481fd1e4a024c0cd41ed80660244013803b08f636e42398f9301263e8c06a8f9b0c1a07b479f809515fe107c4388f2504ee37dc08492ec83db009c04880931f4600cc314803b04a22bc404bc1c91bee07f44364093806602443148027007609cc79f82512b010246019847b1b7211cc7c980271b6655d40488fa3006611ec6d98db908e63e4c017802720da02dc6fb809515e23cfa048c03308f636cc6dc84731f2600bc0138cc910ca20e483680b71bee025474a404f840a5b02019c0271f4200cc04b8f9b0e22013c7cb872b012236e412180fd01263e8c4388f2504ee37dc4e281071d49024e3048adb2a8e23e4000883901690246019802707ea3e847d1804f012e1cac7cd8711004e00cc04881012a3a00ec0fe9538809f00cc01380931f4621c40278f2481273e840138033012e07b46dc83f904863e6c56d88f91072547401d805903fa080c0448df701de024c05a43f9804e2b5ca9941ed83da0fd64388f2504da3cfc1e7c24f213d07b67d1951d021e00ec02c81fd0109025e01981a3004e188c619820b238a025c13381ed0c7a0354351848907da51ecb5b86050ea65bdc2ad91452abe1eca0f6c0970066009c8e2820b0c4600ec64d8c9f03da) (q (ReplayFast.packedGroup 6 0x1d04009862b143522be45787e1186922be3f088ad872a299a3f0c7410fc20e5443dc013070a299454896351431216e00981928e8305843e583c70e811f8614187e1072a004c31587cb141a0f1c0b08741904a1d023f0c7e1072a004c0cc89bb1616234c07593750f0228323f0c3950f27004c5304741878e088c36fd697196118ae0b397048c331cfc3a19465061d17de1188ec08b6708a47ab44018ab210022d7c4c500e2233445791471d9233d22b9cdab04863e1a2b7ca1b27fa284a283d0c31485126e3a193f4886f4924187443595324ff45294423866648121fcc02b16810e8619980752c624e440aa41ef825a145c397416fa87e33ca07dce192e4a3b12009c01301f605bc3e891e30abe434c0c68a652de60a0c023416f8026139c924816f01f61f448698189031a3fd4b7980470506297c5248a0d14b604c43a3833d0b661dfc211416f873a03ee00991e30abe434c0c684e7249203ec0b78a89153a295492f8a6482df004c869818d01f6478c2af852d0a4e062427392490b463fd41c2816f03de1f2c96e83ab06ba46941d08bb114bd07be0f78a5f1426293c546896312ce1d020f7c59f0e8642cc52c898f149105be3b9813d15160d4456d40fb802603ec1cd91e30abe434c0c68a6523c6157c1418a4281f7004c8f1852b21a6139c2d181ef02de07bc07d801323c614b4869818d09ce49247fa838507364b741d583a114be0a0c51e43a18e860e8452e8a5b0b5e496c92c43a186861dfc80b41ef81f6004c8698189031a139c9248385073607bc52f8923151907be0f787e114d107be49194fe82df02e422d84d90de63fec08195930736576207dc01321a606341cd8047019f0a0c5334033960a10d458340138b4603ec2af85d100660f5ca178ded1fea118c0728013019e168c2af85d10732062c23185cd09663fd44d989cb137a26fc74289c8819f168c07d855f0ba200cc1eb942f1bda3fd423180e500260e640c5838503de0e5428380cf149a2a0c5088329077a21ea067c39707f219443db877b019e287421b8a58819f103c2a986df0742033c1de816f0935141e53e8a1714a610de19492fc87f310dc1d0c29f141107be53a8a6b14ee283c3de80cf253500ce2d180fb0abe17440c796d700660e842d180fb0abe17440c784631fea07bc5348a5d14b626ec52485b1081e154c03886bb0f064a3c52f884509ea23120f7c03301f607bcb7989f683df37b40f796f314810e8607d9355006507be4e2829b14c500ce07d8ded006626ec14889c480673fd407d855f08c6168c0f785cd096600cc1d082a714d10e861c287bd07425b3c2b78a5c806703ec6f6803287430a9c52d41ef986a299a07dc5a31fea03ec0f784cd08c6174c924852d0732141c1d083f9061e2a7452a8a73138e01c4926450787ae4b721fcc1ef01f6168c26685d3249202e436e83a107321dcc09e830f07b60e1431d8a5714b21ef449b92b48743118c2958ffb0b4613342e9818b2492116c7fa83a129f24c3499a42f5a22a0bb629690c083df07bc4e380fb05da2a5c597839714850bb67fa8a7300e244541cc8557153a0c3c926839514a907be07d839907f2155407d82ed05ea141c4e289bf0ca616bc20781ef061e44141ed83d7072a1f2c4dc880d067a1dec641935683df16bc0f745078a0e50e453e4507a81610d41498a16886b103c25c85af0aaa033c97e843725421e4c2b942f581f60fe417685550b463fd430c82f5138a26fc4fd89cb081e12dc3be86df0f7a4ba48c992fe85eb10d417a8a7d15061df4bae839515f50bd617a8a17072a4bf419e8a5285eb194c17a8437143910d60c5915b0ba10bb62aa8ff514e229d44de8a6b086a29dca058a0f05da0c3c88283d7072a1f2c525880d101e0cf43a2877b0dba45b43cd44358efa4ba449788cd1c3e0a7c52583a114710fe607d8ff5261e445427283d70a5a155c1fc92dd061e13d41cc8555086a27244df89cb0b3e1d0c2078924886b0c3c1cc8385086a2a0454194cd072a293221ac30f07320f6c25c83950ee604f47218ada87f30c3c1cc8a7505db167c3a190b3072a292a07dc0fb009d07be27a922e81f703ec2d18ff5222a1b34272855703de116c2fb41efa61e03ec272885b222a155c2d18ff505da14b429389bb14b6297425c80710d9a5b34afb91bf25ce04f4524845f0e5e07ba176d30f01f6139442d91150aae14b429385a31fea0bb44e38a7314fe12e40388a890d9a5b34afb91bf25ce04f452a845f026207be0f78cfc85db03ec98784e510b644542ab85410a5a149c36687d10b463fd4b6695f7237e4b9c023845f03de04f41a1829b139626f44e089b90efa04c47248507085a33fa0f7d1cd03dd04ce21a88ad01a21b8c77740fb87f203ec7fa8a5b13762994a1c8a6281f703ec2d182ed099a118c09985d288c301c42628d4285db0fe41768a97054e271a176c0fb07f23fd4a0b918905da27144d989bd137e4a7c36e89ce85db505c1768acb142d0bb61a185a31fea4a1c94f92e701961b74296877b0f1a1734a93927f08c218ac176942a88c30d0c9d6890f054e22cc53e849b14e10fe607d930f222a04ceb6e818e81f7168c7fa85b508c227d405c84cd08b6118c2e992490a4e14ac0c78a5f1ff6038405188bb1dca04cc9c2825f07362d5c1a883f91fbe4bc407d49f5917611847fa8b3b1666) (ReplayFast.packedGroup 6 0x5bcc1d2834d0866129c54f8a9d23022a42253c3a508660c7c19184a7152a2a4c2aa8e8e8d87574470f44a786460c7c1d284330efe15341e084a7279a2a841dd921f102a2d8436144a7872e461a219c51d072e277c2d387cb078205842dd851d09ee0d1c1a6859713da061ca03880f250e129c6af43a5869a1e5ca958e3f0f2e14742d487c5074a54ac191877f08662a545478555228248649104433aa5610cc50e851d0b521f141d28a170a9a0c8c5b6873f2a924de2219c51d0b521f141d2952b064645ac54d8433120629da3cbc31f069a1e5c71f83231766285450d8a1d0a9e3a3e1dd93d69c7f2a7c50c916b15212ece5d9916b279a2a825d9ca9527b22a4a3cbc3c31d2a0d345d98a191766285428e831f0646285c50d877f0e8a1674b4e8797096612ec5078a110ab2104c9e14bb3869a2ecc548834d063e0e5c2a78323153a5894ada83b911a652fc0758881058a05b413b831a97671f2c1e1831f072e0c8c5d9855515261dfc1dc95df121e03ac440831d05560df40ab917697670e5c2a683b92c5652fc48c891716c127b61a389ed0a391f062ab85a1072e502c3e58e951d1e203c9a8921a8d87457c89e919a8c833a3c3e096cd0d8638fc1288bb306fa0b6c0b1886b182a4fa4a0f864104252ece2ab85b509ee42040948011213a19045d982129d2b0e5ca22881d16ba3a5427291a89d2b20745ae83e323521b2c0dd925303213a3ea14905b284d349e0718d2683870e541e187cb103a55e496e951b288a328c1f1853d0a721e343c5929703221afc0e1826b020604349554e879a16344c3ec8d109d0b3abc0f38e6c9cbf51149ff44018ab20d241a383950d0a179c319840105ce4662200c685211e100272cc2f1225937de693810b1bed395e3ad941c9c8b121466d848695b7395c15f8e5884af13a41ca80c504ae550c70186d1246a597c56d81b70e5631fc1fd96ac9c870fec8518cc509c61d4c98b4e378a9e0bea719c5ab2c09328e1ca8ca29c5f43f433d8e869c431f2c472404b8dae4b340254df78bea17ec37c8cac9913034464446cf8d9e46e26f8c1a903460c2a6dbd44d1d21364e74d8e91062a39da6c4c789244535de68a80f91ae5231e1e29407101e1bc47f594df118d357e7f5878b0a7a14b42d38d5f284e21ac4108139212650cc07393df283612326afc52d0f1642326adcf15039e2b220eed3070cfa542431681cd188600140ee94a284371a5480f821a918f49fc46389de91cb13dc4724cf58ab633d2670c3c52e02061ca0896ab0f963d1471992fb280e453489c835328aa1e2c06b9473284e4904a8587a319c135662d58b030a6246925a6c73f0b5247ca597cf45072a1b44062923509d21cac63f95431aa65ab41fe83c716b92b6e2ad876709ee2b6c45d90070b4e2d345979005294d354e1ca95409aa347f454e4d398f7e45f269acbf3177e1c8a3cacdcb1b561e546e94cfd9c6e3de267bc39513be544486082e905ce14b48964cf5ae7a15ec9ea4c1ba55e2b0256bc84b15ae5baa078c8d7119a0cdc8f28651183502c607880b08ae301042b844398cda10e24a3c533128d2c761218b1c99d70e5483e491b8a32246a564c33715911a2616786889993088c78f4cc58ac24e9a3d0c0130f4132961ca8ed2934f0e544d34c9d80260f9a64cc39528b9233e3c288ce8af71e142bd4c97872a469a645c01325950c461ca8310861b0e541864313872a0c4a185c39506150c261ca830887530e541d44c83872a3ba2635c39526013186009911896130e545844c35872a41125b7c39516dd30a62f8917098370e549194bc38a664a12029c29100a52d5e2f392e0969f58fc9624b4d872a4eea5a4c07924952d061ca8b4882870e540a14b3b872a55ea59cc39523a51d261a6874883d307a46a84b37872a31aa1bdc7cf06f5251e2938946965f14dc59c4b1d9ab235da27cc4e309f10bae1759366960f0e54abf4b0585d6534a3d0c7a11e812bee1e59188918b0e646c448ad9aa64d421cecbc3263a1ed21cdc767061d0e561ce82eb80260bac1ca8a9285d70e6c1ca82eb15410e6e4df88ad072b004c1cd8395118a298256dc6d1018a13a4414439ba3020bac56d839b29fd2b6e1ca918105d629a2565cc29183527ee32487288ccb13a439387290cca3f52458c4b5223a22c491649f7a8ee43fc53b49f5923e2d3c493408189de02024e7c583234526fe1c2889493234604534498f8a8647f23f0c1931d510bae3f082eb118b0a0c462476586961d949b147e18fc20bac1cd97010756263c1418a44931f0e142a795b511be226c88d48af865e45ea3f0c7e1115e0e6c52149378a862d32175c39505d51e4e51889c92c5a2a6217dc59d21b10bae3c98a670a9e004c4c7819305d624dcada88d7228e2644511833302aa3a6c03a82fb1686296a4c8c98f0a9e56d446a90d711a603ac2ce8385141a298c1cd8a370d5e1f8c2bc9176931f5b5c1754967866651224b1c07514b50bae3f082ea926f0e543c9839514ce153c1cd8a370fc20e1449b873f0eaa1d944ac95b511aa435c3ef86af14c64a5cb6a4937873628dc3f092f9050e298a462c013126d22be00988c50f2222bc49bc39b147d23163c888af118a4bba491cb0b11be226c94548c59616237c44d928b0f220e5445782ea82a745540a948bb89d226423f0c7e1153a22be1ca87e1115e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d4319864b037218ec27b855717424d44aa88aa917a208542318063208d192e5b486330cb6062c02580130692544410895090c9619344568b6d0c7518ce5d793530cb62da40c5804b002654442d1863b0aae18ca31dc63b061d2cf653c8e4506f118ce2da84f72862421c319956500224fa23cbc07d2a610df6804906506fa008231dc13d0ee61e5c31d8b3c975f3fd432d437d86fa0ad4a274b3d8ee61e5c59e89b92562282a554c08715512e862ab84f70b6a50c4843801102464b94a0f821496db50c4843812320252cf659e8a9e96d3012c64e865a93ab0ee44ea4b61a63e24bc46691471106356a078ca9f0a9a03c2269c3bb09a6503a4ccc313024e0c2a078cb0b0efe235c9cc80f08cb72b740c8865a86930d244cc8a3095bb012c1e0911093330d2432d8add031626d450387c113312d4694a8b41125d2b761a4804b14561f04519878322865b924d6c33726d1266691f8a328f830e5c4cc4349872e0d222a3c5611b110d4e3c485612c850d264cc83530cb6062c1a485470f82445c50d4547943a074419983b926ea21548a388832252588a1a9c9990d86151c3e083528a8f153c2a3435393960d4c550499980965442407c3331d351f9602583e68f3b285c56e8a1c8f271f2c832837e8cb7012cb4d46418efa1d0caea926c8bab16348fc864707e917464438a9289a7153c2aa8a90874b155c4d643538a9e519c8a495b4869327243e089ca8623164c2c1848704ba1212173c4ab095a106484d414d8c6228aa07dcbab2b4901be70481e71c25012e745806f0096062c3ce406f80960e941cb806f031a2ebc07d90fb2dfa0c3c191831081f7012c037818d21f6012c0378397031a2ebc1d283232dfa03ec50d865b15422a741de8ac9110624bc9108205153103eeb7e830f01f619043c98a1881f72a7c50e90e71102243c8ee406f874a03ec861806f146626d45d08a0680df012c07d8ded074a012c2da80fb0692157c17390c3072e0c8c7fa85a3239602341a9830f00de05321a9d0072842238425387a922450b9e0eb8bbf2a9e179c3c494530f5d0a2e6a58d410a0233fa102cff509ca1b442d1904881f70b9c07d83a506a60c8c102830f05160c4655389ec85170b9c1458310840b0f6402583970aae49244cc8205094f11cc78142e7809603ec1ec92dd0a5a445407d83d925ba1e3429683970f96203c02583a506a6118c80786fb06f21a5c2ea414d936a0a344e240fb809643ec07d406f8a92151c0378549029a1f9452c41d5877e282a07dc04b074a129c882830f05ce075417e82ff09a64c2c07d44d3a20a0c3c26980fb908603ea269c3c30b6a134c9df855d01d21bf42be954f1bad0c464e489c70f26272a0eac2e70096129c1e183a50622075498785a30ba613340748ece86234c3c88283c30b6a0e5c2d185d10ba6149c26680e90dfa2d441888bb703ae375a5a8c36f06da0dac2cb846904c12a9652b8a552e1a29624f6d5231465076e8c592dc83ab075c0ea81db0c9605c40319012922b17ac15b48b183ae07542f983e380220ada025c3e300960e94361ca9515261f0451543e38d860e9419183e3230228c448a8885109a519c82a89c887c71b0c0258aa1074a28cc1cb854f078256d446b914728ce272c0c383e291231df470f4887954245ac50d481594b24f3454f46c38d86012c1d2832314562854549864115291b0e02583a5072e0c8c3618349063718c418d8a1d0f82286a18dc31b22d62a8218dc64114b207441dc9625297e58ac162888506351b0e02583a50d8628cc51791fb140d1b0e02586c30d091f06b1883bb110e4c7a0e1c1c314551b0e3618a19143a1e4eb1883bb110624bc93646c38b3a45ac54f93b92376439a342ca9d154247ec50d46418f7a43a43c1892f110646d2318ca3322d6281a0e1c1c31521151e4e487e5154110063be86c285d32eac5a841c3942a2a4c3e08a95110624bcabb404b8386430c1d29055009628bc14589c6840b0bf417f82e5233244aa0e1c3a50096430c17481c3040a28ba174d0c305cf0e941a94205851a2a5a070c1e71a05012e1cb83c3288a430c3e583a5080219044ef96eb06a60ba4172880f20aa012c10286f10da2224413582e70ca20384515828b13850b9e39584750c610386187859b0a8e289451391b11161012e320816107864b7429987cb101e100494387810f1a1dec29c852d20aa0e5c4ef90c3074a0d4c17282e719462094b75830f06464a0ca9380e1234a16643c9804b0d0a2384515468596d22054a11404ba1861f2c1e183972ad21a140258e5e8f273f8446b88cd275a1e4a40ac3ff0899151e187854723fe3f823e0d0e71429190620083a50c82070c3e0828d151e0c3c9c18a988f830c3c51593831461190620090c328a9100686183a5080233dc1a94401a1860e941a981c30802285c320828d154910061d290c306a60f0c3e5957908020ee479381d1145910061d283c325ba1e343e5880f08020ee47938fa90e2a32c413b8fa72a4e37ea320ca07143616748f34401a1860f0c200868a894f0e5c1f143a5872e14741a3831f09ee0e942da85570b425bf473d84a70f8a54b484b8640894f0e9473d851d2dfa0d1c1a6839728560de410f87c12eaa129c3cbca9f14322a7491f89c6894f5bf42d08557222a129c4e582931535129e5578391125e10ce9108a16874b) (ReplayFast.packedGroup 6 0x46847e587151f85094e12993968fbb3ee438687131f8d1f0638587151f7d1e765c28c18877f29a41df8a0c8d7f089c62646a99cc2089474446898472090472e46859ada08e46b344d385ae3b12211c7430e962952200c1f91a110e860529387201a165a1cbd24309d25374395867526f50c6e27b85a7018657120e1cd7d212a32a20bdc2f31cb105ae8138fdc829b490c6184143a4c232a207ac7bd1c6d01362a9842280972b740bd88bd01ea25b44b7814d14de154c0258a2b07421f0454a404b809605ac0a18395009a0f9c0db867d063652620bdc143072a012c026816b2a2203d445e939d1dda070a07acadd009a05ac9ce80f502f625f44bc814d14ea050c1ca854f00960f9ca888aa1074218c40db867d19ad0c6e5b38bac829b05ac026804b09de38ba07ac143072a012ca88814d143a153c07a414d828605ac026817b223e0e5402595110b3a0eac45e916b2772234c075816d2e6a032c54188f32212075c4b3814c82f71a140a18395009654442698143009628745088a9e828705ec45e8a5102f6050c45e816b273a2a4a0a1cadd02f622f402583972a222a543de8143142905ee0bd87c114b205ec8b58add141505ee18d816b273a012c1cb95110d121004342867d260e10e40bd973f0e7e05ac9ce804b154225f450d86bf270215ec1874685872e1a24025816b2a224e743424401809605ac18d8401260e444439f83ab02f61aac35487498b3a1ef44fa87dc82f7012c0b58397009a0f9c33e951102f64654391811309ba099ca5294a28d5301340b5831b00964e7421c83970cfa5424983862d2e7e0f9ca8889810f3a0c3c2ad857b0e921afc3028111266510061cb8689009654443548a1d08022862354c6a909a722f426946a9872e012c0b59511273a22f45d98a9e86371f0418d816b117a4e74361431b95ba1f04318831b0fca0c9c354431b82d64e7402587c10c62225c18d48bd809a012c0c68c9c912f0e6c126825b1e6e34d41368f208fcb0c9c52c46a9a2d6282a0eac1d50d5105ae745816a8d134dfc0264637a3f6285a219c0c50b4e390a1cdcdb5175632ca0b5c397009a012cb7d816b009a1f940c68689073628545498a8f009a03148618a950f7a0efc8b484f1126629ec42c84d108b605b490680cb1ffa0b9c08c8261194a06dc045439b95ca2c142ce804d0fca0634572816b018a550c344804b1bee153cada88d311aa43dc3318433036e476c13086c5043a18dc1858b39073518de0db82b1055e209cb174433829a27548b5843282d72b9402680c52a861f940c686890c6e25bc5288a95151e2a4c50a87bd112e0c3c2d3900722d20efc278893314f621642db84d108b6564c0b6816b0d8a032c0ab963322c5225e97a8897117918de5728637160b286c5508bff153118de02680c50a9e56d446990f70c6e285c9108a1c8c6f153cada88d7228e234c075916b14b25cd41dc928f150605b403484d10c6d2b96861868885d30ba44d44aa987f633124eac28d15351e769fe8a588947045408f84a301d91a263e086890f3a2aa471f479d809a012c3ce818d1f761a223cec79d0f821a240258a9515260f7c3de83ab16a11e763e08689009616f41ef83ab0f3a1a140a688b901e11e761d5854d009627543ce4aa9809a012c8444a11877227562a68b4110aa235cadc816a8d13013402583df07560f9c0c686890f822954354ca0b14a22c3452c4689809a012c1f3818d0d121f0471f46898f82013402583df07560f9c0c686891542286c5868a928d13013402583df07560f9c0c687451766285c50e91e91429196e716868905a20aec70e464d8f122f12325c0cd01a2284221ad71519150f761dd89d4874b132c9ed404dade601321a4c555067a4f5a0b7c74b02623d720a1c329253609dc9b940f580962b941ef406382de03d407c8d54809b050c1a48063036e012c861804d0cb5050e32d834900c606dc0258142809b0e942af804d28b5018e025865b074a018c4e48a5714360ca49ba8855228e45fc9a743a58026062c1e083dc833f17cc33687892da1018e32d80130692012ca888063193a157c0c583df033e06dc026c3a52212349c2af83a5009a472a1d2c66d2c91067e32d80631bda196c0318349009610e464e818b00265444693819f009615ec924801307be54442da974f200e013437e81a327aa4b2480486050b260dc4354419f886a012c1a4865b00c6004c1ef84392a2232740c58d270abe472c02681bb03465d3c9ac85a3027a0c3c2da83a504ce119c362916306da067a1d2c04b00c6196c00983df2a223274ba793590dfa04f4187836b074a0c146f7827f1f1110d61a4865b0026012c03183df0872544464e818b1a4e157c8e5804d0376068c80485a30b6a0974ba786fd049e324c234859706da4d6409e830f033f067c1d2d441086901362d180130b6a542433b83a504d60984026846724d50e962d180130b6a11ec2348263034e087c1b89162833f0c146f782711e6d018e025865b0692018c0db814382864aec7fa97150c962c120a1c349036e012c7fa81430aae16841d28b3f252618fc3218bd7041d050e1a481b70096050ca4c8eb9033e4abc58391da828706dc0a1864b82e2306a31dcce7196e14045f4463385a2394a031c65b00c65c54031865b0026012ca88820480c72ebc32d8b690316012c00983492a22)) (q (ReplayFast.packedGroup 6 0x115e470893887fb1c6c1e2c04b000600342f682671b0e0e540e643b98d7e541a1ced13b12850e46b1f8487099e1b6a133cc7304ce000a19ec0e507da0fc494c42a388f6472a134c2311d464df473e42358766282a0c6c269046a000a0adc45d0d3612120acc3af2745053e2a68f771615045e49583b707a50346b538e6081670cf43a2892080d7150c2cd85c311a643dc44083b101a1011e97c96d50eca1cda001c047146e0eb40014047808e291c1dd8002808f01ac0238a09030e000c1d5890d2816291451f84572e0628d4670970106522904521815b2d3d011e1dc80038006011c861814f147e02cc0358a47031a045c0ac418d829e28fc56f8a46829f011c05990fa808f02cc035804721a628fa023ca4300061dfc2a68047148201ac19b814f1412056c22b818d2d560f1452289a72d3a28d20c6c0471482056c059806b148e01b408b414f866e1dfc2a6962b2c5224642088917110a053a059c0471482000c035818d030e28fc504854f2c5658a448b88850166290c3bf915f0822053e8e891e51fc62b240348a1f0ca252e40e79504816701ac001818d054628fa023c00300d6011c51f814f148602cc151c187141245ac8618a468167053c521800305460d3405942a3808e28fc1f290c30782291c0acd16b1411053e0018047147e4e74522814f1172291a0a7c14f000605641e183e482b3000c0a78047147e4e7452293cd00060c7c059414f8006011c51f877f00d64e745228187161628244698337283102ce001806b008e28fc22b8a0922d62ea4523404780d60634987400380d602cc51f814f008e290c51b930f0312000c50440478166011c51f414faeb22902023c55f23c601aa001c04700062b84523874309b228eca23963a816702cc5238a37029e0564521839115be2912059ca37029e0564521806b0f9602cc51d93e11482130451c92750546287a059c7cb072229144a8894d096a12ec51c8a410ac219ec9918b4326521bb437486710646444c51e80b322050e464a683911482431c4a8894d072229048878a3d1fc2234c87b888101a2291a1c8c4b300d625444a684bb0982056c51d8a39141216ac22d8561267e598490684d70dba28f48b383fd21d63b2c5234159829e28dc1c8839d02b229140ad8a41148e1df490f95870e7e57fc1a183d30b7a4cbc45e439d872229143e2839d14120f1c0b088250dbd0e762128a36872328dc3e883a91172291c0ac832f072246ec585415b80d612ec2608a3b22ca28e20a7c5bd146e01ac0a78a470a9e171c46988df1102226c0ad8a430c560d0c50483d3070a0e464ef82ab2ea5056e2a785c711be226c46b9147029e291c2de8a37065e5ac41e9815b146a28dc1c88289143d0e461a596d704f3064c74d416986960e720adc2b924de0e2440c8a4482b31094504414f946e153c2e388d3110243dc068d74b065e09e4b40406d8b3a543a035c9b71e3e034452389b702b628fc0368a3909861e0c2a583bb00d628f42cd89290af21d7450483cb029e05a2035c1591482034452383bb0f0626dc0ad8a3f00da28e4261854b00d6290c4a8894d093224a43de839089330564520815b147e01ac5218951129a16741c8d10f148905660688a47136e056c51f806d1472152c76c40d1936e03441498a4081a301ac521940301a101b6036806b148615841c8815b147e26dc0ac88d7228e519c76b8a1e872301ac5218787148e0eec3bd853302b628fc06889b70722282424c8a390a96596487c88d3148a43dc40087bb02c2278a24cc06b14861e1c52383bb0f121e143bd852d01a225444a6815911a643dc98f88052442291436e8a4123de19ec26a872082b301ac521815b147e03444db8fe102b228f426383fb227e29021c8c06b14861e1c523815b147e26dcb2580cd11a64a6c7f096590f7a28f451c9661148901ae1c8815b00d65d0c03643918722291c24c8781141112661c88a47136e0ee41478ba9146d0e460ad8a3f072247ec5044391936e0eec1478a3702d30f04754415bae8226dc0ad8a430722053cba680d082b75d3c0684159a306586cb2c9237147a291451c96611485034651d8159148e0344ba089b7147e12f42a785c711a603ac9ba8a090f0228dc1e2814f00d65c0452140d182b2291c51d89b701a2056c0748169146e37840a783910a0d05a61e5818f1bc1056e4db940b1e3d056651d89b701a21b9c0b48a3f02b228240ad87830ffe5d240c58f1e82d312f42a784992471056e2b587bd008e322451f41598dce05a451f84f10f7a011a036cf1f136d01ae4db8a3f108216ba001ca3d0722000c8828189136d000e5048a3d000628dc1c896fd136d000e02389d5147a253c4a585570b420ae456e8a391556517c850806d00d62abc42a856502b605640014add8b4222741488a409557567c4224903ab324f1c497873f228e560c8434391872216be4818a3887230e442d78aab28162822555ca37054e5c5452045af872216bc56e971515552b76baa828f146d2846a5990ee8b5f011c2d085af125e5d1c52343919422155c2d08391148d28461478a370786546c2ab80ef0b4217340b3919727692756ad58a3492cf103c25a854b206651d23e0c7c10fb923cea62822704823d5a45ed5f5146a291c2a782df058e0ec43c193932d6112fe25f84b91631225e0d393c088bf02f422f897a8fcb) (q (ReplayFast.packedGroup 6 0xd624d848108f6086430d804b13fa0e5452991a1006a1a7431d86da806b3cdc76e8f4b1e9e00d47a9463b890211bc241836706d24af4af0830f0c8a18ec4ce8597234a16e437b449b8c36012c001839515961a741b3836906c244945a287b114a619ec2d3830f14ae126c52a467b844a196c11d8b9d1b96165c38a84671b91196e61b8f0f0b2e1c542338f0a844b30e411d8b9e8433186c025800304322b2c240848313fa0e54112803f18d61914851912316c604e4294852d2b0a308456290c107ca512c0c3810d042e32cc5534645872a04f2112c04b0006086456596c3061e089478c8f070a02389a30dc04b178e000c1ca9243100e1b544658601061e07c411486039ba64dac6e241f19eb638ac2808f4a8367316c1148b9c806b186c01a81f1085650040d946018b4e2614a19851a8bff429409e45fd8a5214dc3d945fb801a27f436d85fd0d2e484a2fac22b0bea0afc58e45f5848636422d7d28d0bea0afc2d745198a3217ec7af82cd1f0917ee28c82d9057e3dba2facda104523cc22f6c04b0486000a2d7cc3d1c5114667268e31058238e2283cd790476368226bcc6305aa2dfa258c04b1b0e000a1f7ced1297a318a1f6cd791c4e0afc4d543c587b62ac200ecb3518a2302c6d482cb1af5006600c8959003a254c1f683c507de56ac4a043ef898e059c25843c589ae00741f6859d078a0e144a983ef064a25044ba96512c9a05642a5897f0e7e2d0c4ae44d78352069c93f83ed12a659344bf44b1834e06a4258897e898f16742a68910897b153c19c8ebe896349fc4a043fd8e7e38da1f6c3ed12f10f161f68953003a51141d581a7035225e41c483fd12fe49fc3e58941078a4ef21fec389288a0eac0d381a307f90fb61f68941034e06a40b08ccb08c70e7c141800287db00741f68463084a25d21f6c01d12a60fbc3e2896507da150cb2844639116145a1fec9f50b3a58e435581a487e3398474882cb1d890fbe148897087db0e141c386cf000500764b68953034606a4005801d0272004c16d43c5834e06a40ab8380874b05846654391ade6000a18cc9b113410c5632d869284c7069c0d1954327d6000a0d2c2631952000a00cc39107320e4418a81a3034a00644c3831907b657ea18cc3150032261c0d181a51b69006618a831f0096481c18c80190346000c0d386a88033002c00c8c0c8633068c0258003034e2b2a18ac04b000618040d381a30bde06a41e283ed074a08bc18c831505960d343b88d9a874b0f1430085ef07de0d3428e8771074a120c44596c287df0fb41e2804b001600641f28c0d240d0fb61c881a3003a002c0d483d529950c560d181a50422012c00186010bfa069c00585ef0352361c11789f90db60af418a82c10cfa1dc47664319834e068c0d281a91afe08bc18c8ec7045235d21e2c04b00060a044a243a58096000c0d381a3003a002c0d48ed11db60b3409c8b7e8723012c00181a7034632ba19ec00d0d2e19148fc86050e621fd2110c5e712a903962c0937081c700340d3936081933cdc1158f86803f50ec0e2804104cd006e50b8015a2d62a6a006c015001a16a4064801b001a08844b7952b130247ec00f40c9a512250a00dc4bd1e56003600a80e5001a155c231400d81c6005400685a7003e03941f683f10bea03241c8833d090e1b4426884cb0332561400d4391819200344b7801f0aaa03941f7960f0dba256c4be95b511a643dc95a898111de0f12064c00d002a169c071801f01ca0fb42fa85ed0dfe0e945ad86830332006ea388ebc801b0e440258015001a006c19e80c92dfa25ba1c8c04b067a005407283ed001a0fc42fd83ef003617b406485a716062d6c4a186db22d64b0c4c0433d802a03941f683f10bf617b42d38390844354b400ac33d0bfe038c2f684b10ede17d400a897704421a0ca388fcc84433fd4110433d84420cf498783fd21e9088600f80e5098e0fbc477896f044212c44ad897d25a22602263c2210979007e0718976802b12c4071800d003e006c00a897d12ee1d0ca70422192de012c00184c709ae088435789728443012c2fd85ed0962135c36d804b000617fc07185ed09621dbc2fd801b1fa226541ca822111e5135e26385ff0bda180c26b92972a35135e187898f1301131e4be84b189ae12c426380e3130225dc4a191fb12dd135e2638f2b2036349c258c4d70096006c2fd83990f8a12c226bc4d7252225ba26bc4c7001a007c00d801513025384071897712b61356b2d8fe0898f131ca9583c7246212f2263d52b12b620741e244bd92e60a444ad44b18442115e1e08ba487fb04440818518873b012c5dd800281c70ff41ce80e301ca17ec2fa84d1195a430c37c43fd92b60e741e2c29112e50e766f680e32716257c0718f451302038c7a28c5f12de152c9d4839c81c7038c4b78ded0789038e071895b08ae0ff424cc54f23c1115e4c083c5280603921fec3c501ca0fb49db897c878b24ec071c0e30bf6012c00d82210bda0ff436d83c487fb430c0718cf91a4d0f16025800d003603241e240e38096003400d80c901ca0fc42fd83ef0442115c6f280e307fa12c222bc5fb0096006c110800d01920f041e285fb0096006c11090c3001a17d42f6911f039a115c1a681dc88af039400685f5002a02140ec8d210932135438f8456893300542fa81d9001a021465693ab184e) (ReplayFast.packedGroup 6 0x2a3c3578a950f7a05bc52883c1134e1b0a15bd567142903c6ab38a15030e13a4ab3804b00060f0498d8a95152225b488f83e50d7e035c1dd834d0186504c44c8d7e810303c448c808106361ef415b9567142a15544908a2b068a0ef48c7970d23d61cfc1878659214629ba490c347077a2d8248ccbe7056d0c6eab38a92801b003418d4897801a225a219c00d08650df6006837c8bab00342ea40bf801a02fa48bc00d1c65244e006927683b700340ed4911801a40fa0b4c00d02d124360068cf48ccb003433248ed801a23b2206c00d08190246006809091df0034a614237801a08da465c00d2425230600693f6917b00349e748b5801a470a445c00d286d19c6006867090eb00345ab4855801a4b22424c00d1785210600693d4904f003479e481d801a3f5240ac00d1691200600691448fff003457947df801a2d623d9c00d16b91e8e00688268f33003456a4793801a4e3a3c7c00d15651e2e00689e88ed700343b54525801a14923c2c00d23911dee00696c88ecb003499e475d801a47c2363c00d0d8d1cee00691628e7300349fd4737801a2e0a390c00d16011c6e006923a8dff003498e46e7801a4b5a36fc00d20c91afe00692088cf3003433c469b801a4d6a349c00d23f11a0e00691128cf700348d5465b801a462a30cc00d226918160069008880b003480543e1801a3f9a1a4c00d0c0900860068020856f0204ab38a932ace29441dd834881e303c430c83c1001a020400c81870efa1e3c90483e114ae2a049cf915126360c3c29780cb0b4e101486783bb29160adc53a43e181021ef40c394110096000c3be8791066e02cc95f83e1070a42ec4909151061e1cfc29794d68c3300340788187072a02041e083e10646269c2a6865b0cf649b449788cd26f21864a2292088cf70eec040465b8096000c1408a308c63003427485a709ee57a2078c08116be221a059c77d0f7a02ca040caa12ace2a540788631143a0cdc1e0800d030e1dfc4bf859d134e48243c78a330c32030c54193d312d612d454d808114ed18c6006859d0a9a006450e8a59030e577c1e08799122e4824541912113ed03c63c888150b3a4ee446b914702ce1e448af9383025a0c3c9238a77109218c41a380f081670e34059463b8b3e565a2f7c5ef2b9d186e66d8d2e8bff00343c94545905a539204cc54501323be22a2c23904823c32282c04b272d126e0068afe87eb3bfc1208f128737077c1cd42b78a7614bc90a4279871a0e1c533408f84f20adc04780350752096c1ca949686bb13dc826427984f213dc04780350752096c41b836306ca26148268c8718720b545f54353801a14fc1fa817520010ba6174893f15b50ba67068e0f057a381a15bc08f006a0ea412d8be284f3023c01a83a904b60e545f1883702b71894b2e408f872a023c09e413983be0ba2047c00d0272156c04780350752096c12a839500321ec446788750f6e14dc8a28fd70d2e0d7430d4139806a0ea412d8395027250cc7eb8b44827300d41d486c504b6097c2f987cd06a637e401a83a904be096c00986c50f9a0d4c2f985a7011e095435586f704f204e439f87350a22134c243859307060eac15b815b2342196c15e8f7282b72a3c54c8a970b3a0cec4968b32827309e42f9803507521b1412d86d70b4e023c111839500322d141b1812702b6126c235863b02723e0c7be869300724c9a24dc00d0f9a17cc8b1849b190d09e62f9803507521b1412f825b00261f341a986f70b4e09541ca846708e614145a2863b024e1cec13c45058f9a13dc39a84d30b2e0d761ae867a86a7169c1ca801308b623941b1816302c22d14834848709a2065435f8e9a811f0034047863d0d2e0d4c1ca80190c3a2e643024353801a023c31e83950032187434b860520121e2c1a9880d24060d741ac88e50ee644ca1a9c00d011e18f41ca80190c3a1a5c302878b0bfe0034047863d072a006430e86970c0a1d4c09e408f872a1a6c3d1967706a61a6c01a83a904b60e54282804f0dbe1e8c27d85f3116a3fa43b980830ab2023c5604505872a00d41d4825b06a61a6c00986e70e6a1cfc2f9812d04461aac34185051fd2424c20f86930d7e020c0c995ca8a0b004c1c2857b0d021bfc5498a95150a29bc2a285048dff1bfc38d891315151c6e3ef892711824f8c54690dd14251bfe52f893714d214145334683806a1a0a373c5f303be424436fc57b027919ee33d86cf9ef609bc79b467b8cf60af47b982731e651afe0ca8db68d370d4c2f980350752096c1ca8b450e7217fc83995848d273bc45aa8f7c8cf73b741398f1686a700d41d4825b072a3f5c5a2800d006a0ea41ca8019259218fc12d8255190650ccb20850f115a59dc1a981eb196a0d7c1ae88e50cf51a0e0098385140e288c5198a3121ba28aa33dca2d00260f242dd85971456289c51284670dc2575a31dd1230ab63f7a30dc39519065344b2044d3990e30e415e8c6e8937126c2cb8ce705ae30da24dcc3905ae33a215bcf3704e63e2210cce9b09a639820ebd411056e49fa0adc1df03ae26a201ac00d00962f1c0018395003200d4641862528660bdcb20855b0d2e1a6434e85a718522b2c24093df2d12315c240847b072a59ec0ad403580960e5430d8219093611ec31d8a53006a39e4892869d0c8b3d3c3868f588c772d145f1836306ca0d846358c5d20fd)))) (q (q (ReplayFast.packedGroup 6 0x68c0e6802105fa08540bd8843266a51bc4ca817c82f7068c33d817b02550bf617e82e5025506c640e841d036118c6a8a8ea489ab183421781e8898f36946b282cd1ba5115e0c9811a88534334a55433b8b4e51f426e845b241a51fc2db86050c620034adf401b9fc21d2ca7a4015871a006c09b8015061e166c54d833b14a60e64b708a97066e18dc1dd842911a64e52214c783110243dc18e929505561eec9a0433b803604dc00a830f15360ae409e81310652166c3c186e522d62a5c50b89e11c7a27141a68920802b2a6c00d813700960cec5298015142e16ec2148a9701662a641e081610f8a0e64636893f06fd10a600d966f0719005600d8015026d0cee54d801b026e0cec8b58a1686770cec1c6c01b026e2a648c08a9a8677006c3b685a90b760e5427b804b08ae229c996401b94c62a6c21483b506760e343c1801b150e5364263401b88520e3400d8a9709aa2a6a00dca9b08520ed419d838d0f36006c8e3806b150d1e6e54d878308520ed41c684c7adca2a6219dc429071a294c54d8919152e131c54c833b0a9a1df490f95ff21621e6c1e98a870f8a2d3248cca5315362464b268a9892332a6c214838d1232294c56d9103150e145c09690e309792b6e5298387072124661928a528447088c48c4899844622622a2c2230a891a26111868895af088c83345fb844617ea2f7c2230bdd007e111801e90c7088ca2b43a184460e82001c863000505ae111816a912f225c001439784460e5a219c43300050536111814c8387088c0e141438446050a56ad65700050df61be800295834aec00143118622000a05fc0bf00050816102800290d321a4001425784ae000a253c4a70005012e025800283bb088c0ee4abb9aa6000a55bc22315ad2ace59780029563088ca7348bb9176000a3dcc2230f7121b6111886c9067088c419486584462192433c22310cd229e11188a6955f088c6154aab844632aa42ec85d00052a9e1118bc69517088ca7d4a81844659122b8c2230ae1291e11190c485df088c1774a45a95e000a521d489000529067f98002947f2f240014a3d9652000a42ac855000528ee97180029473088c9c247a18f42000a51bd36d000528d61119030943f088c6474a09a4e2000a4fed0d5000527e68d4800293ef4a9400149e9a172000a4edc223179d27561118d70936f400c00149b184462cda4d5c2232969269e1118bdc9343088c5ec499d84464e820b2c22302c926561118d4e931f088c6214987844630824c0c22322490bde11182f692ff422c001497da6ca000a4bbc2231dd525ce1118cc092df088c82e496d8446455a4b5c2232cd5259691a800292bf088cb8b4509844614224adc2232e7525561118e7892a7088c67549518446490a4a7d3310005253611194589297088c9bd4945ad9a000a4a1c2231ec125061119696927f088c9c3493b9c06000a201c223080524e61119312926f088c9e5492d844654ba495c2232aad24a61118c32924f088c65e48dd84464a8a455c223204122461119342909f088ca1d48458446504a40dc2232761205e111909e8ef7088c81346db8446237236cc223206d1b5e111900c8d8b1b1400146d184463f6212dc25b0005097612e8002837306e400141cd8446073212fc25f0005096612c8002873f0e7c001424f849e000a063c0c70005095612a800284a30944001424d849a000a10fc21f000506de0db8002838f088c0e341c9844607220e2c22303891b2e368800284d709ac001426584ca000a346c6d7000506ee0dd80028b631b2c001426184c2000a2b3c2230db50ea611183a8817702ec00140c18182000a10ec21d000515462b3800289b71b64001442981de013a1c6c38d138a47d4547438d938a0e3409b8a8f09b6062454b855514c60d0c54d8a170b621df41db93c729e653bc529890f108a53aca2f90a10c1604b401295f9150e13d44279373115610a40f444db951e04dc54b812f09b6205a062c0c50005136e2d2868d1536285c26d84f50ef5136e53884db14fa103c2a8877d0b624b7c8834817952e04bc2d2868d15762ccc58c84db0b621df42a88b23081e530454384f5296e0eec40d893310091deea608a86871b04dc5478a99138a2a5c54d90d303120e34356d191150d0e365318ae1142d04de547956715361dec356818b21f6062c54c87bd138a012c0018a97026e294c1c6881711222a1c48785571166482c5ba4137953204dc497914a826f23343be818b1532012c00180130b6a0cdc7f193ad156e2a1c1e081612d2a45449f381370aae168457a9343028e038c1dd8dac8d5b2a6c3bd8a990f7a559c4e286ad142d1dee54d85a50ef6294c84b9141142e1cfc4279381119a2a1c7f1966f152d24860258003052e28b23bdc9710ef62a5c2d290972282285c39f9376923343146358c1d0b4e3f6a47cd589269a5802452c6ff10021ed244ccfdd029908ce69e8d33046633ca361c8f913b51afe35f823f0482370c6e685011ac1115e3e284568a8b409ca1d94570a891afe45282431c823e442808f9e8d1320cc00f46599f2a08f477b43bd8d123a8c11e8e5a863721aca3142b78d460d220b7d5670096000c1438a8e81e3559c07882b7152205bc18785a70ab605bc18784f72ace25b454a81870b76012c001816107824c6c57a86bf07420eec94e8bda82df559c549804b0006) (q (ReplayFast.packedGroup 6 0x2c0cac9841915ae2152058d4c90162037e0338291002902c60af8a6100ce005422f85ab02be29a406f812b0ad615d43dd8161072235644a8854514ba077c25d817b037a24ac4968009007607bc61f8a5f056622fc145841f09c602c46e441ef82c21faca438cca837b00540b08d5914ba12ec53485ab09121fc4271873f14b60accb7386bb14c905ee4d086d5238104ae06f845f0b56057c03381a3072225442a2817b017a030c4a586d50a4a179c2f4862316b61bdc095417b9492449c2ea8a65290207bc09e8d65045238aa06fc45f0b560e540bd80df09b603144f486a10fe505ee1ca87bb0fea0bcc1d240df82be08cc532845f0b56019c0d186e5037a06fc2ea84d101ba1e7c22d8b03241a14ac29c817b01be10720bdcb030a56116c89784d1241a0e540d180bd067a209c0bd88428bab1534534801512ae297495984bb126224cc45b91212306170452f85690e6e535452d433d8b56068c26880dd0f3e116c581920d16b60cf4295841d8baa1072372ca2305320052119c39508be16ac0af81a30ec222843fa87f307c21f0c31486e50ef6288c6698aaf198a258c11946e586961bfc3d846a18b2216ac3f3876d091a5b14421469f9936198611f8b9c88bf0e44033893f0f8a05848df8d590dfa00543708ce282bf057c03386fd030e00543708ec282bf061c03384d101ba116c581920d05ce05140af81b10a764842078c08101e10ace52f8a6114ba296c4ab91012305095e12b8a7b096e29ba12bc4c1097629aa095c01502c201dc08288708157149c27d88a480ef1f0438887dc80cf13a405580670d96031408c807700ce259481e812b04ae210a09ac8010cc104ae03380c512ca02ac274811907f626da03bc20b0e55019e05584e900ce1b3403b811929ba20bc4a8877b192e04d203bc0670f8a019c095895109d21b3405582b3019e11b40d1845f0a4a01dc0868c97108619fc9ee91be825713a403386cd01560acc06781a308be149403b810d0b564edc24280e508ba04ac3fc95f1072a07342f386230e02523a095c1a313420bfc3b5866910e6523a067c5ab0ef6072461a80e52a01019e05584e90346019c0c381450236047434f807789d202ac15981a3025605f43bd815d00ed019e03380ce82bf02f40af961c80cf068c27480ab00ce051408d811d24d21a7e02b882680cf019c0c482830ac72644530449b8936158c54996d91529158e2a782fd2b6a235c8a39308893729845348a6714ba296c2a787bd096a2bda095c4e9023602f409542fd912a2a82159c04100760462095c1451bb1019e05591310256019c0d180c30eba02f437486b9075223ca033c0c3017a02ac27481a30b7618a4241815d08de019c37692970f66186427d841d0b2e00440b98dd880cf068c0ae852509d20acc03387210e51019e05584e903461074008807900ce4c846ec42b389d207fc394412b928204aa09ac083108504ae27480ab0236061c1d496ea8157035c09586cb146a02ac2d58135030e0ea42418c74826b035c09586cb146a02ac241862909d21e6c08f412b8156169c09584e901b216ac09a82b302065374133877b108623747a142b389d2036405585ab025604d439388dd077104d60d18395075225440c393e7093504ae05585a712ca210c96780d701b2068c4b28049004202ac2d388430c5e03142d580dd207a0e5417e86e504ce04ac55984e9117631fc650412ba44a28dc3518800815702ac09582b310d225942c8903d194650f40bc8135060f26dc52142b3815604ac004815d09d20724311872a82bb18a40e486ca825713a405581a301b2209c06b802100922594244884f072a035c18340ab81ae036427481a3015604ac0108049093504ae0d180ab09d204ac39286690c46057433d845d0692164c2c8820b01ae036400481cd148605e4350415d81b2035c05581b7037a068c010815d0b7613f41d081b7072a099c08183b882571a7c05580dd01ae036427481a30ac620fc1ca81b7037e06f446e802104ce0bf44ca88730e020d2432d861927660acc095873c90e719a4ab5483f89d202ac63f80ab09d2158c1cb81bb01ba068c380872b0f6647140bc8a428d430df412689dc8d3f02ac41f467b89d221a431bc9510909158e06b80d90d421a7c20e40ab81ae03640d186cd0156158c2ad867d0c6e06f41a580210dca1ec231bc0d70d9628d436684e90c6d158e06b86cb146a1b3427485630c6f1b54496803b0c6d158e36680d701b2068c0de8021025602ac43984810206236c33d851b261e158a33dc1350cf521ce06b83950d960c1e51a8c7482570c1c95c812a8cf745cc2b140ab81ae1b2c51a862901b213a4055841d08de19ec3cdc03b039a0e5463a46e5860e4074095467b81b202ac06b86cb0d7a1ae427486cd0cf6107423786368cf7035c36586bd0d7213a436684830c6f047c0c383a918e910762dd91790363068c01088270c6d02ae35e862903461644055912f11b619fc6c684150c321c04b3240ab89d219ec2c886cb034602ac38c89290cd2312c0d88525017a035c08c40ab8d9618a4274867b039a0e540d180ab0a4a02f406b811920c221cc11f8d5504ee363a055c6cb0c5216542c885810d7a068c2dd873b09d219ec2ca85910b1a16042dd909d083a02f406b80ab24d6061233dc5910b02010431bc049090d10762ca85910b02) (ReplayFast.packedGroup 6 0x80e302889707050706174803106f61c8c39587a50f560b2c1ca94870406084c32481c1022e0e54a4382cb01a1080e08b8395182a08cc14e8203029214fc21e845f05c50dee1748211006221fc39142e985960ba4009804b06c20d64164435d9b6e3a6a174c35d0cfa19b43d38677059600c41ca801905d204f43a9850f0dfe181444b8a3f2cf60d7c00a8c131d824014739435f8b72401499142e98f520b2c08b82e9049a07fc1af89cd1d350d7e704826d1c150d7633b8395073e514a165c04b10b50b261af87e084bf0bf42ce83ad0979096e08b80131526593454a4255883e022a095c65b2ced04a641b8116811f29a4533918114c100c636581290a4a04ac12a825b022e012c93f8015009e00c41bd870d04be023c78b425f8d2e1be437e84191605023e97b82c91ee500c612d812b022e0c64077808f04aa097c16587a906ba0eec0188e4b0e1639421ddd4a91e1d0d762508b030df900c601882c91e6636947b58095168e183a0bfc1170fd60c62094c3590026012c0bf81990a4a16ec047839507761fac312812902b60d8c81a818506ca5b5c3d4810b020e03741ae801508a2468437e85b6877704ac12a825b022e0eec1378edd0a7238aa0bfc5250256023c12d811702fe0e9229cc2e11eb505fe094836306b205fa292c12b04b6045c1ca80130096064c60980d11c3239841708ec50fd6056c39a836306ca0d7430044f986b232c224dc879293a385a1afc26f1d110cf6503815914450b2e29d808e83e7045c1ca85472d2104ae26d8395011e04f402583510ab60b2c4358019002604ac2c181250dbe05844478039032607ca165c13d2d46169ca14412b80960e54047834f03be04f427f835104aa096c12f801900260d7c24d819303325b5c00a82cb0a22143c095852523ee388c3708f1685975b5c12a825b04be045c19e811909a2005437e82ca867b00540098179021603741c1833d0b221a6427c82568937096c08b81f307e10b2e3708f171ee60b2c7e941f380960e54047835104aa096c12f87a903e50d7e1ca813d0096023c1a8855b09ee0d3c410886b0032004c01c820d0042233c091835f03324b946098d8910a90d7e1ca882110d6006401c80210246023c025834f00d20d4409e86ab00260e14041853903262054b6b835f11ca126a29cc25b022e0fc41ca813d0a2214e22dbc2571f8514e60258395011e0d3c0ef84ff04b614e22a3cc370596339a0f9ce891a2a35cc7308ebd01f207ca047c117073e023a2a2d22d22924e6a29dc39500960d4229cce611c463ab2292cf4b04e63eda22fc5b72b5110e66378c39059633a2219c477241d107639a968887fb18141c143d3911a3b0a19ed3f3022d0c6618c8ee7067a3dd21ddcfaf1e0a0b8472343a59b2a39821bdcf0b1c920b247b4433d85c238d2173cd6f01e63772159c75321450a765f68bcb05922fda119cbef179a0b245fc41ef81a2045a0decbef04762dea0acc3852c6a056408b832500260e14a7b8a9482b306f40098117075e0c94141839f15260e14856856d02b21d2c54283d3112603ac0ab87cb11ca5cd453d41bd870a58d208bc117072a004c5284117837a0e5408b8a48837b0e540f781bd0466430c1e18a55257e26b2119c39503de06f48b58a5883df0e641ca8a570a9e0cf41ca839914ae430c3e58a55257e2c2c46b88cd1fc62bacb8e88c700960e5414f8a5283bb254424641d78032431a0bac31f0872077208bc2b3072a295408b8167053a295c2ce823303de292c0ba8a59070a428c39f90da82eb0e540f78a4b0566295408b8167053a08cc27b83cb02c20ea42dd801900260f1c3c388112a4a3884851843312221d4c8b78aad0a8e05d40eb41ef872a0b9c52982b314aa045c0b3829d14ae08cc2ce81610b7616fc46988b303de29643e583c70f0e204436e84f70b4e23942cb959d149907be1ca82e714a60a7452b859d03de16fa173c395053a295c08b82b314aa5b5c52c87bd02ce08cc0b08019070a1ce417383fd21450b9e1ca8a4d053a295c3de859d1496152c25a8b52853b045c0b382b3072a295435d8232822f0e540de82b314aa00641c282e714b2045c191829d14a60a0c98c8289073e234c48f8a2114ae56d4b0d95a10cfa2b442a084b30e7e1ed45268ac10f310a761ca82e714b20e140de83b7053a0e7c52b859d0f7a27d43f185c50e1253b2173c32f072a1f2c0de8385046a0f4c8818ad3123a293c069815711ca2932159c463072a248c52b4233837a0e5415985430466012c1cf8a4914ae5b5c8f08a5884670acc17382330a860e545248a5721860cf68fe8a5885cf0e541c283cb07525b7c44a8a5885670e545274233872a0e6452441bd872a282a0bdca5d052229f20afc32f0652292206fc37b02c901b6033801500da1b748fb86e0816318a456b406d80ce00540af806d052229a2036c17b00ce0054a64815f0162068c0de80df14c201b415986fd14ba12ec1198fc30a96138c52d42b3a992298400a84d101ba1e7c22d82e7225e3b940958a5b018a13041d48ad72a2d08ce2ce87bd0976170446990f72622200c065927a80db14ec5818a5d0a9e0eec3c184bb00d906f60de94c9002a0a4453041bd802a06f483785990afe16fcb0d8a5b097644bc52e41efa2ba234a0dec54f127a172a0bdc067002a057c058829114cd04ae37e8ee51732))) (q (ReplayFast.packedGroup 6 0x23e211ac571046a0a4452983b7141600641e594030f0e2934069856b14961f7c4458b4321fa295c527873f0b3e05b42a488530cc6140a2b5c29114a613762b88a0b12ce13721dbc3b70522294a1dbc3b709bb081452843b794b215c450583b7019a26e40698a4d09ba032c2b588d329da1b743cf456b80323f8419d8a4e876f15c450583b70032045cb3388d31fc216fc5278a5715ce29549ca856d0ad63fb4af245bfa5022ba22b8c29114a615c408b90f28ae316fc2b88a5114ae4fbc46996d721ee43bc52c45bf94ae15c45288a550b7e1cfc0a745bf94ae2954198857114a20a445298019022e4afc9f7965b1ef23e2c52c838b0fb20f1c7c385b10f6515c6148820514a515a61e3931a8a7723fc48288b32242475c2b485be8a270fec8518dff0a261d5c22e834889ab12d4ae0948c86bf1f241af40ab886e02aa1dfc53b077d00a601484d482d705ac0a6456f927e012a2a3c5710095002e2f5800a8a7310644c742b7834e0ada29bcd8704c9139635c804a886f37c400c4435961200620d4c1a90e6a0d22210c7bf215243843c293230f0e46da044c20b01110e8629b884886831b8400a400b801621d217acc7504c109ae6be826a85d32a741a08a30852b160465f4205840a37b417a89c705ea0ba414a820509ca0e843de89bb086e18043a1918f13650e8617a8205086a272217ac2950b4610d49158a670baa0ba41d085a324560a5429c8a5f05ea13942108ff514b510863a1859f09ea059c2aa83bf124a1904a778421248914e617483a10b4648ac3de829512b20cec59343a18b4648ac14a83a114be34a450643a18b4648ac14a843514ce13fc2ea85a324560ba414a80130b6a2834b4c818902c217142e785270a5e3f9493483ab074208c431d42e9840a0bd44e5829505ea168c9158a68852b0a0c17a82051bda10d414a85a3138e27244e58343076a5c344e0855714210a5636582f51bda10d43d080c503120a545508539157615ba14ac2f51bda10d43d0818905d21b2c2d180c52b260a5454e8ad114fd0a5617a8ded086a1e840c482e9076e004c49d919d0a8e06dc14a8a30840b08142e586011991183e51a93ea86670ccc551460998b6089c1158c90840b445417a8557040917c60d385f10bf21a745a7460183164c3a043c45b0b46021a2e5c0ef050a4c3c025818e85eb172c88a852d0b46139417a92e70f8d17d6178892a8b97445429685a3113a48ac8b985cb0baa296c50684d914ba59dc36e97350efe46ba2eacded0b96168c9158a648b97004c2d1889d09ca492414185c592ca210c49d4539851228ca14ac29529920a242e242959bda10d417485cb0a720a542ea4539876e28bc48185388bab1b2c06285a32b2637b421a82e90f7a46742788a7e8b970ba457d8a2f0542271a2e2c28f1369170632189fa8b6f1d0c56c45b38b6630b41208c1e8b6708e411e8c908b5f312462787d9188115ce69e8d4b0fb2351a173c2e701ee03f46a64539945e0d0c29c42e985d228722b7ca1d13b22a7a2a3c34329e6295c552890317610ba61748a188a770ecc1da8a1c8a7327b451445098a1208f41208d188a13347411c8d3a89431a1411f94e883c3340c0f08d0087bb1b7c1c042f787ba2f046a1418385ee060c19183951342045c40d87eb09421b6449f85ae89431fb43f487eb05ee060c1ca89a110361b6419181170b5e12841b3859718d20afc5f044a198ce0afc5ef443d83060ca408b42f785ee060c1ca89a1022e18b436c85f485ef0d840c183951342206c08b82431b4a0afc6b2418389420ea417b83951342256c0c1843d03f61fa43f685088a4b24fc2cb45098a120d84284835b0a4a3eac13a8f2c8a4b149406f8243170209d45c54525848621ba284c4bd048616ca25ecd9d0456373a250c43d07b60e544d082f708ef35cc1218ec0887b0e544d082f70ae50f765e0898885ef206c1ca895105ee257c01d800512b610f41ee42f78fd60e5417b8aa7130a590221ec7eb072a169c23b8773075219f468f94a287bb0e543f5818310360ea44af85090e6618b44a8841d000e28d425083828307257c01d8007000a0e544a889a112b6160c2c98595087a1fac1b385090e622a9c243956109d2133c29283a9072a254425e83e50a3a2264073852f07d6060c1ee944a8a4b004ca1644bd872a12861ea8bd2887b257c2c1859301690ade31e82b685ef0e543f5953b05ed106610389da87770f1c55b42b395520acc3c5884086f734e440c42e98ffa0ba43be834314360ed4b8696e51426441450a42e98686286c1e58a1d03260ba450985570b422842174c3b52e190b2e0098198859324fc245423386ce037a10dc6210d0d021e10d8c55010d086e02a8c168407012c08b93cd14c903b6076820302b20a4450b4203809603b453182e9059600c475e87111d8103d6009838514c229a407a8a668383004c1c28159142a287407a8a1a81db0e7c0768259049a012c38182e9059600c41ca8019022e0704338813d04361cbc1018e0a8437045c0ac856e8407384c70a8d570c12025410d41c181da0b2c126804b0792004c16440ed85d20b2c018837b0f561e9439587230382004400480ed00621c8c395811724ae084c101836101a1080e4be8ff081db13f400480170022012c1ca8019024e04f4b3d81230ea619c43b1845f01da3e3410186472689) (q (ReplayFast.packedGroup 6 0x11542398417009625441ca838d062e206c19c8b92882f14c429381ff03fa115426f84c9053b066427b8089009213f409d80af97f62d2c0a58bca80070224001839512a20e7c0448003072a254412c858b0afa00c424584450bc25b1456a8416800713dc044862f0346162c27d857d0a4e02bc229844307a2012c247876f0cd6472c42a800305390f4604484f728f60f444a8881b05d20bcc96982410369123e2c689e888a702bc04480490346163c2c6858b09fa149c24784cb08a6136c4bd824f017e1e5c577838088a714c429384550112012431781a30b1613ec27e85330afa1dec264807d03fa0cd4071885f0be23ff424583490d9a193c8e586ed08a5132e29380af07a2022427b862f09f614cc265448f815e0f4427b80890c5e13ec2998527091e132e3db876e891f0224239858d2371114e0cc823087a30224024862f0b1a14c42938d3f05fe302422a945308e646e2057c0890092163c2c680af08a64fc410482e50ef60f441c044538112012431780af0b9614c429384530ef6081c26493dd08aa1a64118445381120124057858d0aa2114c2228207091e0574395448f811202bc2c6855108a61114103903d27a22a642478cb900561c4c5c88481198d123e04482070092111431785cb1532123ca1181a30b1e13f4265848104a25874010807b0d0f3fd40cc460980561c545c744cb8e221c5465d448f98061c5460244538b1615f49ee8ad5011214c4293845509c611cc9ee841799a233745b98b9d0e2203e44ff438d862e132c05b42e981121dec19a866f091d02be20b858d2c7a0bc417480af0aa202240db804b034613ec015838d090221545c3866b06650e3604483d1036e110c2be858b0006012c299838d244a114a1c6c57d0b16000c025833318ee2fec63d8199031e1c4c10289f707190f4612782510bc102be20b963d05e2022427b82e928f6110c27d862f034616343bd867f0cde245c3728335091e0dac15b92d3015e0f7c1e88b30866b316c30484810d6d0ba620b85330a4e1ed417483350d0e3212372cc7104821b942408c7a899314c429384e32ae50cd60d18089009258f43bd853509fa13ec2c7858d0a6214cc2be85270ff20f84997848108e61adc22a879718b607f4041836b01c6193c0c287b92a56063c11842e98a66149c3da84172c7a16340258551036e2a7464282e9066a2b3a20bc58f0b1a1ba420b870a88a7505c264845313e51c2e64280890b1a1ba42a8804b0b1615f438596c5091611140138b73173a0f4407c89f28e171634374858f0d411ba60448951061a012427b84fd02751b96638823f170d06d6044877b0092068c27e852718f6319c3048317172611d404f8021036a1e5a350c24f0701178e18b8b89099709045c94453854a2b3a227c02b1735105e1288380816f0e5405b433997121f645cd4247825e0ce4638824717ca0b44640424785a60b7c5ea422d851a184a044c1a309ee13f4293824709c6137c227808908a6010436a89a110c6252c3118417004204fc04f8c5b09960c3c0cc822c899708ac2f144538112113c12384e10346162c27d85310afa149c246892d109e00ec22986790d821a82044c44f048e137c27084cb09c6107c2c585310a6615f429383950dca123431486e908a62abc35b81fd18b6123c403864f01121bb6a9586fc8dd30e5431486b718b6123c34e866f143d1b961ca844f048e138c23d885f0c111b8666e824119351b6662d86b78452089c5c446a1900e06ca34cc4df033118360158b9c889f012c12384df09c60a760cc8c108113066460081a300760224602860d053a113c42f809b18b609c45d1444f9802162c2be848d16f2094435b8c5a853b162c2be822d091a08c41ca892c848f162c298857d0a4e1214243844f089a24a412e402981f20a1c014423196f208fc5fe422d845a217c3508c5b0daa0e541138bfc845b2fb4116811718d60ea414e8bcb06c20b841188c0f0fd6301a116c2470d3208b45fe4247848e1a8642f8231180d1a6666d8c5a8c7718ec4544689909e10f49834687866e2a72342cb9d114d190661b8c390b2d18ee11c8b7c8c6f36cc318c1170c030d845a243138626266409382dd02e9175608b836107e1173e11c8d808b97012c0e68347039116fe1e183788b3f24b431b43b9810238fa189c31311fa05d2134c3b904d1091e6038bed048e2ff22b8cabf1336274a2b5c431085a37020eec93f050a0772116c22d17d9140e49f926a82d7012c2ab85a105de0d1c0b544e58d3a13921dcc3b9047e08e41138e550daa35aa275c0ef01a9071e0e281c70012245226ec503195d107636487b2850b28d4003967283ab1894240841c82eb061c025828502ea061e0978a4882eb26e426e81872ace4e74025811709d61a2418f951102ea075452a450391e61b5463a44eb8096045c7b684ea83ab075452c44eb8096045c0d2826b0222027c42244dd822e0f9c18f804b0d1212841de8cdb0c611366657894b18e9108e9f290ec876f153c7f793ee846b027c35c403393d62ad40198b12825f04bc14789b8825f0a445298423149613ac09784dd149904be2b88a0b079608d452a812f0522294c1db84d9032513ae2b88a0b046a29541488a53076e034c52684d9084a2942211c57114160f2c11a8a550522294c1db85550c56136427591ed149a293c52b80d30846) (ReplayFast.packedGroup 6 0x2d6c296811125ba1bdc03b4453822e0c3c3a58747153905362d3814c889f254400a8b0f2182169c2968898882f0e544a583a9087a188c1d38445102e105c7e84445aa36349400a4417887a08ac7ad440d874e12f41d483db087a045c1b08dd31b560b046d243f987f2368c15f8da887f30b641668d9e87a308244b641c7822e08a412181c6874f0ea41c6c3db00690e0e2cb864105c22fa20e3c2b91eaa071c7148a810bd625447a4861712de0e0c94682c11fae3cc21c1c9511e9210641c18d30838f0ae44a88f490c2e0b641668f351e62106469881c70707077c10481fb1ea23c6c21786392e420a1c32e435f8f8a47021a9c1990bed0ce603e89ca866b40a4471432999be08f461c4327aa361c1c00a43178f8a08ce1ad836104650c5683c94428617068c0d381a4860309aca5881c285f7196412082391e110bb625f8b23098a2c52175d73d06910ba67fb880d0d2e196a0f6c72b03da1c9a171c0af061205d214eca9d07162992130c9f107162802123c65b1015085634e93ea836b09145ce40cf8082033a0cfc30b02e90676192832706562b320cdd347070505de7b882cd1c9d05ce7998e2b059a3d6a059c173016505ae7fa82050096004c0618037007e1424a21851d0d161b0c79c8098826b01042e540b39fea168c09a80b3002609ac133816b108615bc246417382e604d40bb804b09ce004c42f88f282ef04d40258013034a027c455951a826b02cc0098205280a04d4314815102e70bb48e54151809611ec6d9413580965ca41ec85ef15ae1032059c0132a2102be18a8e2c8013168c004855f002617340a880af034a09ac2dc970108d249aa057d6d50abe1e1c0a885cd2022430c8fa80af02ee117a057c0b30abe1e1c0cd87b705fe18b40a890110012052486191f5015e081400985b902e6099c35192030df61ddc323813502ef5c040bb818e82e7157c2e6901123ea16e423497010f9605ca0cdc0b30c5a0544808855f0b9a002486191f5015e081400985b90f26066c33688cb0c320674133846902e705cc2cb419d8cbe127c473419b833602cc31680af0f52157c2e68009029208143c38013033a253450485f3119641ac32f84f31ff1066e05980af0c5a1d548fa90c3202205440cd8b650691066e3c9835f02e705cc0c74151a18647d42c690a9078e063c808414980265462004d74f0012157c15140098abe168c2e68149002600240a8826108ce239cb8041518f96168c0a8855f0f0e1edc1029323217a4caa0a8c0b305fe002412881490abe430c8fa90110b9a054494e8ff508e6119c4c2818f202202bc3c3855f0b720d4c3e5886b05c64c820a8c55f01660bfc004878728f202bc102801310ba590436285f30df6232a0a4c0090abe02cc057801309ee13ec0cd868f0c9a052417f885d2c9d05260cd855f016602bc347864d23ea1e1ca3c857d202219249a480090abe15f42e684db1fea514c4a38301242e0fe447091b08013157c3c39479016602bc10280130b7217ec3df85a5217e489c99294db0ec21d441f082a30c8e002445382850c7608fc454400985ea275400280090db210cc29f8173029102fe45b849c8167476482c80af002602cc104866d0cee232c05f813f8d461a5c0d240bf815e4164059866d0cee232c102855f243502ce7fa9059040a157c3e59323217a487448540af834e068c2af801304c60a8c0d240898ae20e244e8407d80fa045c1948117070a0e6401589c9299a270402580b3138e1ef42a795b505f6235c39f914702a204b4b13407d937626fc015c0131385000e044807d015e02fc1ca80030ef6081c10493dd05d20e32001c07d017e0b941ca858f0b1a162c2be80030d422b52001c07d017e0e54172858f0b1a1a8403e80bf05fe02bc2278003016e1f6404481b7034613ec0158b9308e623d442a8c5b04e62e5c31e864917222e0430481e7145902fe04480490c5e01f42e580030fa213dc2c584fb0a6215f42938951207a1ddc9f8820709924f7422a8ad508e6137c05f81870e9633645cd8b71199e03e438889c4817f270454382a7074d02be0448049275e01f6044858f0b1a01f481e8395015e23d45bb808900fa02bc240860d207902be03e80890ef6012c02484f709fa04fc06280bf28f63fd409d8199015d02fe044807d0ef604fc0d184fd017e031402593dd013601643438bf0827f02242c5857d2d8a122c22284df00fa02243bd804b053901f618b8089034604fc1ca895104b200c403e85e1042904fe0cf813f0dc1067e09f81b5062e000c3e88089009213dc31781a309f613f429981b70eee421403e8215088604ec12389a519b2320466187130cfe2bf203ec58b09fa15f4222807d017e122a09fc1b500061f44044804909ee18bc0d1858b09f613f42be8527090211cc17481b715aa1b1442a87770cf2067c09f8247134a333c6408cc30e2a2bf2174c08909021a7a0dac0030fa213dc04484fb0a66012c4a88395036a0cd4174880721fa0bac1b583de85d302240258951072a06d419a86e5000601240d184fd0a4e0e3423a809f00421e5c03e83d12b224b4c3ec85db17bd06d6025808912a20e5418b8049034613f419a81b5042a01f4010809f0d3d06d60448951072a1b9418b82f11036000c17495910b5e06d43ec87d2836b02244a8839503690c5e00180890a62149c0ff81fd27ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe541a840f58d46076a05ad701011d02ce08b8395106e59745f1408f816a026405986bb011d02d604c80b30d76299c00985628167004c1c280b501ea07040598a8c83830e14009854903822a541d891b283830e1408b940d08c60bf2098c395069d03d608b801314be230c53040b5822e1cbc1ca8385022e004c0989075016722545424099822e0e540098193013204f41848e18813302d419e80130326045c04c83a9039a39840598e1905c2070407a41cd80623b041ca903d186a09347568d731d120fbc15283f6816b004c0c98117031e02d428b8e19075203b41268ec505b20b3474d8e9103f613e20c7c0130326045c0c7851707da0e920c7c013032639840ef855b09fe045c1ca840d1d5a52041d48e22816b004c0c98395060601140938e91016a24e407640b5822e3b141608e9b03f639dc13a92668167004c08b839501665a8c1a782da8167004c0c98117072a0d3c10c40998ab6045c1ca875f0b525204a14903d07e1024e8df818e800b001487d8005220a004ca2a83e6800b00142d08557040a024c96380b508e61454410809900960bbc009860e8127012c00282ef0166004c04c8093016905ae00b893f0dae058c2cb40b5800a012c177845d01330014ab3804b130e0c52002c0b30096001404c801309b10266059804b039a001c51a86b90b4602d2049c2150acd001602580131b66001402580131ec5001600295670096004c0e181a5000e168c63e803393461ae2002c13d061e062cab3804b0026117c0e1826b03d21fcc0028037008614242d192011fea52b404c927d135e00cc0b58e2501250266025801304d608142d187f3034a16cc2da8469046a1a942cb837506e202641ef445f816608142d1804b002632bc025869d2282159a0a8c69d0acd02ce05985bd040a04dc22f801302a218b431487f30c46012c4a882ef0bd2179cab392010dee34944d7829f009500ce2db803288bf004c0a8862d0c52012c4a882ef0bd617a400c87ff0a8e0c3c54586be82a3117c31385a30096004c0a88caf127e391222fc5e9046b012c009845f046a32a222fc04b08bb004c6be444f9f160b7c71e4417872a1b5413d9194881b1444286942907e10fe67da87111f650fde017809507eb20c4b5e43ef9d5a381476040b588ba02d21f6c3a901d90fa66ae83de87b30abc01043a7840e2aba1a5c94912c10bc609e90a30635097e17895f284b71d7403640a998b6089c05441e9aa9a08f41fa407d807624b2012c02503d100ae1368e828037045c1c2802b00fa006c502408f84b60e1408b801304be023a05dc1030176030411b405f80be084a13ec27d0bb10c26184872e86571c9400a4325872a59ea18fc39520f50c260ac8131142504fe09f81b703460e543c383c702c2250c4ef96eb030a0bcc351852f02d104fe1a58395027e0c240d389df16ce0ac437f4309872a5baa180c6fd1f850bee2ac851307f6199cb294249822e09241b0879c833b012c08b819d168a0d641b082430d9d0b0e1378f7a833b0b0c1ca861f21261dcc3b8830109fe012c1ca819d1b32077c7ef81eb9de2388c7be419d8096045c20f867f033a07ac17d4301872a0b0c3b984ff26a2424c9a9908f083e077c17d839500963f7a17dcef121be3df216dc19306b90b0e08b8be30c3e00c41ca8129206a1fb44a2427da05a000213dc0410c46073213cc9b302b226ea121c325065629920a7c01302b2286450a814f1435080e0098a610406299a0e8c51904860fe44cf41c583a20cf20d0c8210d7105de1488a98828305d45294029977600a425e8dcf028209046e88db911ba0d6c6aa827b1b7900a6121823f04523e847ab8117087a3f44014804506c205da014c243047e3e841ca89511f6a10f47e8811704523d5c0e681c50c460d847e48f7105823e1c20c81fb1a8e00a47964141977612f46e787090d2209046dc8395022e10f44a88dd31b8a18441f4827903be05040e6862306c2372c6d2863503420b043968dab119217941038747113e0fdc6794141822e01140a04279822e25bc0a0c361098d02be13c818681470c240578a52813308cc04c81a504d6027c40b82c31de624dc8cc8161028204440e188670146063c18f86db1bcd050677981a5127e09ac40b830102060b6c0a0823d04fa3bf2161c23307b20b0a0a0c2db028209fc6fa42db848208e40a0827f1bc50b0e0d2826b013e0dc45fa86d70b6649cc0d28bf50a06168c0c989df05f6069413580150e261c3440b81419f3a08e4788409984660694135809f17ea0ae416d8a4702220bec0a080150e261c5438680990bae0b0a0a0c13d0b4e00fcb3d81410f96149216dc2db046708cc1d4439d882e0fb2119c40d029a0e9c08b83db02520fbc1d3814d081a0f6c1ce8369022e0e54635813d09a6169c1194417847608f46d382bd0a0d10360a683a707520f6c1b08c230a6e045c1ca907b09ad071e0a6811707520f6c30083a907b605341d381171db6308c16b8c62829b0e9c08b843d07520f6c20b840d029a071c12183610a3105361d383a9082e10340a683db087a269c3d884530bda3f420a6c417081a0e544a883a7075220b41eb843d0b4e0534246851b0a5a116c22e8a81134e20342f386f7002a17b47e78fc8882f0ea41eb839512a210f41d3801910c6252c2f385e90bd6188c3ff8417089e114c2d3814d10ca) (q (ReplayFast.packedGroup 6 0x67608b802d04b20e5436a89a101660b040458f7107520d948e04123822e00b412c83950daa268405982d90582252c2f485e70116003400c822b0e2238ac79983a906ca097cb3f86c7002900b60458039005a00341ca8d9d1b56048c01d91c504da363c0fe95290f62358a091c02d007236ac08b83951b160b5415e8d651b4a049c60a408b807200b400683950032045c025808b173e36ac0918d8b09620b5c15e8dd3045e1fac1b1943502b6243401a41238116012c01d814c8117012c1ca80370116268436a85390166048c4ce882108060e6422941238116012c1ca86d5001a04342fb40b3801a3d6c1158fd08117022c080804a811700e404580ad822e2f8c18f8b44811711ec0258039072a006408b862519061fac01a86bd015a02cc2698ac50116088c52385952b6e243460e408b821a0f9201cc08b024600e4025813987b605ca080c00d18c630bc6324039822e022c09c80390246040408680d082e70034354410186b2022c09c810d02020e5405a8de106ae0804ae14139801a0e5409c8359016a0d5c1008cb08273022c1658123007207ba091c3952b8d022e0458172805f0034017408b801a0e540258419159500e601c839501160d42079c10d0595022e1ca800d00960f6c20c86a880730e540798039069a0bc201cc0f305f200e41ca813902e641e4435813d011e048c2ad87870f5e14fc21f808a82e70e541a7800d040e00ba079cd3f01e60d340b9402f959600ba0b9c395027a023c05a83c7031d03ce69f8039001a0e5400c813100960f5456596a320f203ccb3d813d0636261c662900707f904e62dc808e81e7144409e40b3872a50d40d0965c815b045c1ca80b3106e0684a1a402d805a02b40068acb005a02b4006802f80620992016c0ad072a00ec8e2814d006204e40e59529207a181c079817301de00bc07780951f923ed4a4a8fc1022600b20b9c0ad0076053402582cb01e60e548e280ad007605340188139207a072c303802c805f1a540188001106a20ec81488230d6605cc1fc402d9d823af475686950e2200bc0164173822e1a54388903b1f9903ce01d8395027240f4a9480ad029a00c48e2800d022e3d4c7ab8f5b1e961c440b9800d007604e407780f32a7237aa0b9c00104fa20d43a58334827302b401d814d001a07f409c8f1d04ee37ac744810700960b2a0a6c395125a00a209cc26d045207f40068271196237a473b804b002605e46294129840e2342082c1730452131a06fc28b01f2180a006c00d073e0034025835b016a0e5408b824d06c2037c1a8883681bf0e54006804b06b602d41a8800d06b6012c05a824d033a0e540e087730a16144427b84ff1fbe04e40f5403f9f9e3f2c3848fc88067045c674864105c22faa00ec0070065003601f800d12a600fc21e801d177500fe00681c0803b00340e0801d001a0e541ad80b50eea094a00ec4f7007e037c3b487570fda00749ef8529062d007604f801d01a9037e00683a8807f00fc06f8361046610f40f740df89ee10f43f587ed06520c5a01fc4f7087a0da400683a906c2143c3f5835b06ce0ca406f401dabfa0adc99d400d801a336c006814d007e007408b838506c206f4094843d020a114c7298409057e3dd2094c01d007e0d8409441bd801a00d41b08395022e1a2441b41a1872a00640de403f803a003434e83950032068401a803f0d9204f40dec57b0ab60baa0d0c00d029b1fbc3f59140807f00340a683951256089401f414d801a0e54495801d0ee618da00ec395003a04f40068395003a24ac1ed81bd007f00342d384f706d21a740b2401d803a147401f8105801a0e5421e85ad2ce500761b0800d072a213c00e403f86c200761ed81ee801b003400e843d078a007421e800d007e0e5400c811707320d841ad836704920e741f2813d046613dc2bd850f0ab61d8cb9e88b4801b0d6c01f81f30732027c009800d07ca08cc08285bb032204444224105807e0e6400683e504660d9c082861f087a0e5400c890d027a02ca082c36900264654391872b0322237423484790b76260c0c2400d887a027c1b4839500320f6c0828a47027a21ac49f8b95001904161b081ee807f007421e8bbb003a0e541cc953b04a500761b08117029a00fc05288dd003a041408183db148e365a082c1a1020a1c9c19341a1822e291c24d401d803a045a01fc14d06c2045c01f801d878a007201fc14d06c2045c0d0809f03a20da41b38395007e31ac523886b027a169c851821507b6022c08e927308ea5552045c20d011508560a6863083a305341b08399022e074410a83db0466007404f9195148d08560a685d483a305341b081170343365c1ed849a829b07cc0e0804b072a05341e881a1042a23740e842158732012c1ca8723088a114c2d6840283a307040a683db009608544d881d0842b06840e0814d072a012c4a8874d0a390746025885f08ed05361ca81c100960e641b0835b022e0f940a6821503a2269c391804b104222aa10ac41710bd06861ca81c100961b440d041f3838207cc0fd804b06c2045c10a87b1134e074210ac1c103e60e54025834d106507ee0258395186a09ec64a41f383820d84025836906ce045c1ca8319087207cc5dd813d103e2d8a0e0c35b016a070412683a9072a07041268369050a47020f4c5ab03b907360c9806d033107061b08117168a) (ReplayFast.packedGroup 6 0x24fc27b85a70b2e2e7c11f8252807f012c133893f03e2088c2de85b51cf6140c0fd85c90316081409b87b9007e07fc1a580a5083502de33080b686fb165c3f38a38860b329c4d5422380960c14111834710ca08621bcc6fd007d0dd60d180b10dfa2e649f683e086d354ac02581f30d9a0a1c00a42e98f960ba21b3c04b04320b94111836b0629003600683e886cb003441e4231801a08c2054c00d01510d8e00683cc86c30034a78430b801a0c2a189c00d06250b8e00682e286bb00342d940a3801a028a1adc00d0b7d0d6600684a086af00342e2434f801a15ca14ac00d05290d3600683dc868b00348dc433f801a275219ec00d129d0ce600685fe803f003400f4263801a098a0e1c00d03850cd6006837c864f003459e4325801a129a18fc00d1d0d0c6e0068cfc863300341dd4317801a29e218ac00d18e90c260068a08860b00345714303801a0c1217cc00d12fd099e006826685eb00344ef42f1801a345a177c00d0f1d09ae006826a85d7003487942e1801a2b1a16ec00d2c210b6e006944485b3003467242d7801a545a16ac00d2a210b360068d8485970034a1242c3801a2bb2160c00d05e90afe0069198857b0034202429d801a3c8a142c00d0fe909f60068dae84f700347c94279801a3a7213ac00d0fed09be0068fa284d3003477a41a5801a0692132c00d1c2109660068c8c84a7003464f424d801a326a124c00d06fd09160068e6884870034685423d801a3a4a11cc00d1be508de0068380846b00341bc4233801a3cea117c00d1f2d08ae0068f9a845300347bc4223801a0f7a10cc00d009607cc496800709ca137210ac23d01bd080e00684dc8403003475241fb801a0f9a0f9c029009507c600685e283df0034479804a83d7003496041d58cf255620e8c00d0b561a4c0e887590fe90746006869307c246e20e3c45b2c6507160068e9e8383003417a847b034906f60068268836700e41c841a1801a5baa0cfc33f068a29920cec8f70725066e00690f0831f1124a3d96f70d15063600691bc830700347b6417f801a3db436540a7801a4fac51a80a7127e16ac3e28641048a2e7c3424159829e056421682271a6505ce0a781590856089c7a94159844e3d2a0a7c2271e9d05360068029079e23ca0a1c00d1a79009e00680268273003478041238d22048a098c3c7046d017e474805e8247185481281ae822f4b6cb1d4105801a192442395270319040620f8b1081f30b9445840f3924e093a076c61f0351037e0068fa081a3081440340c9801a4eca05ac3cb03321e044e189b3016a10944e340b58f960a444e293e11366547c75940b3840a2712047c00d011e36c2045c00d06f2081404584e900ce1ca4056c8dd08ad022e006808b015a0654b8f829d1d4902b6006837912d6432a04cc00d1b65022e006881b011636ca047c239047e360a045c00d10363d8a01cc00d195d00d6006814280670034b0c4031801a3a82017c00d11e500b600682dd033d008e40b8724803700341de4013896a1512006c013005e012c00696d7011d0036017804b022e090c0188395001a008c00d83511f0d008e017804b022e090c016839506a234da006c02f0096045c121800d072a0d4479b401b805e012c00d80ef072a008c1a8802f0096045c12180331b55008e04a802307e9004e017804b003600b41ca8013006a02643c381930b721f2c4058c110072386409e882110d6156c92b93e91cee14fc0e2818f04b2128a01cc02f0096004c01a8193016a0d647488117059a0afc7628e9b01da04c201ac02f073e00bc025887b022e00d45068a1b0e8a053a01ac02f009605641cf8202806700bc062801a805f00d41d487c5022e0e542d5802f00721b5423787eb011605fc1b1803320fe0e0c673408b805e00e401a83a90fd60e5436a801b01861f1408b8c6b063e0c9421c907e807300bc01a83a90f8a0e548e089a1020100be017801b006a0ea41ca8951224e1f14016800d003200a40d98c470306053436986c1125600e41b183590866076c08c806d20e100e60068105022d00d61cc8395006a00e436a808b0d921af40568139072a03240d0813c815b022c01c86c9006a006c1ca86d5018600340b983d707b60324056907b2cf6066a045c03500720e5436a838d02e500e6080801b006a00341ca89a1186a0e5c0e385f6806b00a400683951596053421e89511256213c2d680b3061e00d40f886890452114c6e9401b805a00341ca80190072022c068804b07ae0f6c1cc8acb029a00a421e803512a224ac31486ab0f6616b418780df00350346165808a816716b428e408b807200b46b98d15011603e419c878104f1022e006971b009500e601c808b072a00e4025898720f20f6c1cc80c913421b5443281fb08a602ca064c117072a04045f1883709060752045c04b001a0e542fb86d502e500e600683950026066401c808b04b21b542fb408b822e0e54a4280d106b202d41a84039802606640168117072a208409e907b148e13fc12c95a51cc20fc471185111d5900b608b83950072022c01680c9024603cc83d835c8247045c0648039106e048c01c800d1e6e0d641614123822e032401c8837001a048c76e83591849048e08b82d5001a38ac0648039106e0d641378e46819300b401c800d072a096436a80c9005a09641ca91c5001a0674091822b1ea5))) (q (ReplayFast.packedGroup 6 0x1d040088103021616c44fc81ed04d504161e382db1fee4a1c00880dd044102ee00283c702c245bc98d80bb04d501b6002806c809b44dc082400badae01ac0058149009a2a442a595b511be226c457404d800a2a441c58389030e1f2c0b083c7104a04e49f788d7228e01341488125147a2a5a0a4c7fb0271002e005815312ea2a745488c6102921894008415380125b7c549400b8b7a01acb6b8975153a054c00283c702c21f2c6ac89e308b645bc29984fd09f62044489869b094a002a0a9c3c701922a5c6ef88d3116613040b087cb0b7229fc20785ab02a6165c22c8495255a125a0a9c5350a660614931881080db08b4092406b80da01ac102815280d701b40358153852229c2036c00514b501ae00282eb14ea01ac539806d030e0034b268a7680db01ac539895d00da011c0a7c289024901b61758a7514de126453b406b94de1094002806b075a1f2c5078161078e20943bf833105ea0aac3c8806d05060a2418e8125110a220451e884d121e0d44a81406d851e26f2035c79114de29cc53b877d0a9a0ed48fe921f050629d4ac3806b0e7e01b45364143800a066209dc2fb151104e614789c6826b00140b3819525d504960028139026a28cc1da8125145604ec517832d0a9a22e490f829114624de40a18612827704e409a8a330f060ed40928a2b02765b94518413b826a28cc0928a2b05d628b4910893322423f846ef813a82871cfc1418a3a82772894b308a28826b04e409a80050272049451580c914624fbc4698881027628bc1a18153140e3b8c17a413badae04e40928a2b019228c49f788d301d6281cb1d9403144d04e60028a22824b08140924135852228b2092ca2d000a0a4451140f5800a064c1ac40f183520af2074c3e303b1022600280ef033235da00fc27b028610b41174013889e0b4c319400dae025b540098787003200343d787850cfa1c641b581a5003e0c22006c00500120034b6b8362801b00140ba801900261084338970128060024b6b80f1027a003407a80e90112376c1628dd481eb0034057830681e30dac80e815b0349004ea0196d70f96001400985610ab600240ba819b01a20e241c38357032e03a42b88de081a300141b140138ac2156c2a08787001205d4b6b87cb27c2075c00280f100262c5c9fe8b1a8027034400940f1800a109a068c0050f964ff458f92511571004e0028b2d16562c942cd8012815f001405740a9838e40e43cf408184ae29c453e84b5151d01b62d48a40803b0264002801d16de18b418a802902a21a742d587e702ca012e330824c803b080c00e85a703b9007610181e9003a24e2008d29f078e03d40d0400d800a0f1c0c9400581a200341b380050b22164c2b78236800b03440068369009601b400288070629001603686ab00220f0c0c880d1001a0da400283670432068c02584e90d7a02a41a3831506e20dcc272896b031604641878dbb0106152418694610e7e166404088c1038e04940788a93152a2b4453d412580220f041e183ab001a0da42e1888711a61d240758a1d2e6a2a0a040c011078600341b4800501020f040e940a980da0344006836700961dec4758295090d01b600681f2802303440068367062e08d415f836904320014025806d100e13a4008848680db03440068367057e012c18b8219091a004664c877a801b03440208005009600341e78cdb013e1ae42f4813503f6044400890c300da01dc195406d81a2012c006809f0d7217a44a58cdb008233341e78135000a07ec08881030022265c0c890c3127e12b40d1825b0cfa1a0400a806d0682095c44386af1f7d01b60b780048023001406881a304b6546c09c81d2801b07bc00880d1034600140258cd31aba120c23786d5090211ec0fd946f001a009c03691cf01521d5409280b1002a089c3224125800a1af433288c129461bbc80c40a981a21b5424191cf19a6357424086290082012c5b1830d25f217f409d92d5024a28e2036c00501a20044006806d029e231405441d3832238fa0a7c191000a03446698d5d03f60044006802702061b5423d86290082068c02581eb273a1f1436081d10eb200541a6814f03a6071c0ea825683d70344002806d015306441dc400d81a2120436a846f0906012c2fa82f313260034187836d06de02a40f58596802303440d183c3002218a417440118f960f0c124859301a20b2c1ad8005002219ec17282d480230f0c068804103460ce43e582490b1e001416588ef00220d6c1e1804b25ba3fdca6f822119322aaa0dec1b30b56336c0534191aace001209cc0050d6a0202068c04b0073060c0504005800a012c04c8005009600e405040a781a2029c12941378322006a06fc7c5068903460d988a7014e093201cc00519b600e402540a18142085409c40a18482551204ec7b10f6e1e243414005800a0274669804b11d60c5204ec04b005e217c014403f99a617da002c04b007e00140fd8347026a17a428281bc800b088c0f8803f0082088c1e1804b0b7a16d40028e7b037e22444ce80a1013a0c142d18ff5040a36ec1878ab1081604dc068847b05460dd4293837d25ee538c0a5828a81a3012c01f885f005d02de06f822b0e0a09ba01fc2230786012c0ff85b5000a00fc2d180d10746012c18a893f09ca49ac6dd80b681a3034418a41ff84320d1c0fd822303e30f040c8418b862a) (q (ReplayFast.packedGroup 6 0x21a09fca8f01d6285c00a854f0f960f1c04085b912e25b7c159815710262a6454388d50cc64bd40a0813f029d03ae04080150b7225c40758a870566061454b40eb951e02047f088d301d658040658ffd2c7629f20abca8f002a3f84ada8a8706f62a62040ca8f019a00540058a17033201ac2a58971084a017c04084d108b60a24092819b02ae15b42bc85c311a61f2c07588e52c022a1c06584ab0a5614c44f18a991a3605043cf87870de61bd4341816883370ebc54780150aca44340758a8711a60decada8a9881032a3c00a800b142e01ac2a58a7d0102171c46980eb116615942bb94d48333033436e8199151e01ac2a580150016285c2e388d301d6580406580d3121229f20ccca8f00d6152c00a800b096602043cf80cb019a285cb0080eb11a656d454c9325084a2a5a002c005033d065e00281cc812700140494195800a0bb20c3c005030d05ee002817a82bf00140af4193800a0efa0c6c0050fc10616002862a830300142ee404f800a013a0bac005167505b60028b6e82d700144ac414d800a064a0a4c00514b904ee0028b20827300145614135800a2982097c0051375049e0028a66819b001453140b3800a2832056c00506a9024600283c8811713f40b5824e802f23841098124800f1a7435c896b000e005c257406785ba3f12011c0670d7a120401185950b12163c2c181650629019e0148067034a11d440b872680cf11d40a68726804704d40338023000a25440828b6f2099008e09a80670046049a033c135030604d43138473019a008c102808b00ce02b4b32866901220c52056c005015a0c52045c005026a189c23980cd00460814045884301660e9c0cc971b06e602240c689ba8167001433f81a30f761b3435e88ed0e5204e43e6876f0166332409740b38f2a08fc18d408b92a204d423e846b0c4e11cc066802307f60014102806b0276068c2c3858d01160bcc3ad881d0b820c544b58503016606546c9408b8346022c33486048117001410286cd00d604ec98385870b1a0c541bb830d24d6022a09dc005074e08240cc8ebd1a2a10c475a413990121eca09ac0230051049e112846b177611f48268641036a0932066c77b0071008e23f8481019a049c81780230ef604e2011c48108ea04d431786210046069209cc6d7034904d624080cd08ea1cac3348091005d049e2408205024e217c0028352825f00144dd82612d9e280a093c4810086070a066c481019a0d74082c4f70006210a066c005090211b423f859716de25441944019800a3a6c10080191cc20b3c0c34019800a080400c82d1030d00660028201003238644358821008a00840938e910576061a064c45100d502fe18a8029100e0262046c57f0b2209d202fc1850302023450c805f14fe02fc06e8149011a28640b08a9101922a242a1805f14fe2a7c1708d50817f2a440648a8902ea023450c805f14fe02fc54f8fe111a643dc0b090ef05c22a72064c13b027205d205fc44700150236548805f14fe02fc36e80c9151204d40468a9d0b3a03344e3810500d6152c2e188d301d604ba082c17500be29fc20985591b1a053a066ca9100be29fc066810501d6234cb2c960b00d504d60648a8902ea2a7c09a813b80be29fc4ba833a81932a442a1859b019244ec54f40c981922a42097c13b020902fe548805f14fe02fc54f86f12c162a4405f8a9f025e2a4405f8a9f151203260648fe08277032cb0b412f952201ac2a5808d153a56d4064c8d301d6041406580c8820b58040ba40c980be585c53f40bf82ea0ecc02f8a7f12ea43aca768a8911a602fc499885902da033419d89c6817f2014401852127c9017e0ba849100be0414548812f152e032405f412f8766034c25d86e326dd03260ba805f01a6032454e960101d6234c08293ef152104b625a898c817f23ec54f84f10af202fa082c17500be081454b810502dd02ee2d184ec80bf017c50c849111f61b7494f405f9432061402f812d01762a5a096c29102e902ee270819680bf06145488a19092225d402f8a9709760c047e182210021017e50c8185027612440cb8a9102ea032454e80bb00be491c09683b681770eb40ba405f951205d40648a9d152225d40cd8d1b1fc204bc46f889b02c20f1c0d087cb104a06a4144838b024a1b2c33f81b7017628f402f826a83372a240ba80c9153a0f1c5488fe111be226c144812503520e2c3eb87d50d96066c75341a9915e05d20cdc00508520fcc46d8198827705d450c8185032e2a4454f813b03364d7a09dc9750b3a166c09d8a9c833724cc89093b91521065e548817500d6002c25a854b153e0ed426a95b30b8d0646905806a8317137c0354185840a06064f78174817f034c278898b126a15d442b8523017d05d60028a6482df3fd4035415b88b64cfc03541538f8a09d208bc9a90249041608b8778816700140c0408d8f7e45f400c82ee810f0cc476f400b820a01ac17a82ab0292021c0058331011a02cc3bf9595121e220457c408d820a05241478087a5ce0014299853d078e49e42dc852d035a0024043812513ae0d54199808d1a45021e1e382db00221d040dd81a1253e14cc29e92790b7214b40d6815304262bc40434153878e0b6c008929f0a6600240b087cb0cea38ec8d640878426021c77d4149a5ce00141e3853d03323f92082d6d7250e04141e382db0f02) (ReplayFast.packedGroup 6 0x1abc0fd4211840a021a0abc1570191080e062804e83ff1b2c04340d781ae00820fdc0c5091106d609b81b4819b04bc2554087819a0a3c04340ef81de5c62042c0ef0109039e07780e6828703bc9ae411f81de050a027c11f009d046e08d804e823b047402741a98352013a0abc157009d020e041804e80f701ec02740c5818a013a061c0c3009d07ce274804e83e3139c02741ef89a2013a085c10b009d0446088804e8207040c02741098212013a089c113009d043e087804e80ff01fc02741898312013a03cc079009d036606c804e81b7036c02740dd81ba013a06bc0d7009d0306060804e817b02f4027410d821a013a083c107009d014e02986e6800f069c00340bf800602fa098c161026100fe01f971a83db0b6c17441db85b6076a067c57d019d0546001815081470b8c05140b1800602c20f5c003067907a60018ad683bb000c4c041d98006159a0ebc00303b102be00180ae83a3188cac741cf800625520e4c00309b506fe20f840a837b107c345406b88aa01aa0dac44d00d506ce221806a833f0fec035419d87fe01aa0cac67f00d5020e041806a82ef199c03541678ce601aa0b2c44900d5054e225806a829f1104035407b80f601aa09bc41500d5046661d925481bf0afc19340d58716009a04dc14f1a85024e001839081030d04af6404b8dfa09ba01bc68100d500967fa8fc3096e01aa00ec2f7002b0464027400d8b721e3429f400381be00740de807d02da012c66d801d006e003402785ab00a61b340d9847b08de067400180d52ae21efc14f8014800714c40018c5b013612ac14d8227032a096200ec5ab02a60074040800d0b5611ec23782a30ba6149c049401d810200740cf87c5003a00342d5835d034a0ca401286a7026e165a012c01d034a0ca41ae85ab0049020600e8080819f162c0828484803b0034067885f05d60072067c315005e334c020833f034606fc017847b09021b040e880d10be601ac067845082b325acb8d400d81be1b34006408b80921b7c826400d801a00762d5801d0f8a0a12006c0df001a1204035808b021a04440aaccdb01a30564013400d81be0034068866f19a6067a068c0df001a187402980d103a21b52068c19f01bd003606f800d090203420a5cd2d085610c469541459e9a3d1c2168d2e81a3022c006810d004e0444113845100d6037c0688145029610b466d8f4c8297336c7a34145821a009c113861a81a3043401382270222114403580d1085610c466d8d2a81a304340888cdb1a59029e053823f0b9d029e13e823b04d1003600680818b56029c06f400d81be18a40068177001a138c0da80de801b037c366814501a20204273806b29b6492402f88430ca600320a2c0d10b6a037c04585ab02261734293816681a3037c045814d0b76012a006c027047e00342b58cf0819f188c33c81c88117022c068814501420d7c17f881b0295022e06881450142059405e830b021e033c3d185f7014205b42d5808a828b059406180d106be24e400d40d182ca02f451a8165090202f40aa8995021e014c0d98cd312521e8c041814500d6434c0b980d082ab05940aa8165039e1204035802708f605620e7c165090205940aa81cf0c3a059435481a319a61b5433781d0839f059423d845082cb11dc2d581652e3608c4453417781062aba025c5ab0096059e453831482cb4f140134155813e28d20a7cfbd085e3ec2093cfc91a8e10bc7da40538346069c0d94047829212ec09a40258f8a0592006cdbf19de371c228814e8017002c0068a1b004a1e04550402580a6011c0938025051e013a012c7fd01de0092006c167001a075c2e8400d80a60034023c20515250036029812712f2109402f800d008e55f2029c177024d002e09381d7152605340a180ef004a0a4400540258a9e049c1d68aa105fa1e0c14181772afa009402f867d00a624bc46b842280a70cbc8a3888302aa5ac418e832100d20b140e78a45030d0096148854f075a0cbc63c91df00a6182c4978933228e220c890841128be2b242e384310049075e0eb812683b302bc01341d7840a05da0ead3891a29074e75a87151d79073675a87131d81045e1088116826f058409b41c3804641420ddccfb1bfa10bc70041b5823206c64b5831480a3000441a882b00a23c741398f2e80a3079402841ad848607e401841a989c601aa0cfccdb036506762c2816d0b3d066e270806a8333090c018842f04f104e60a082a5027106161218d071a0a343c6898d110d2a1c4405d4139854e04e20b4c11b05ce013a08ac11507d6013a01fc03f0d51058e0e28279085600c20a5d537048208f4132814b0485055e277806a829f10bc035412f882601aa05ac0230d95013e0278205029d013e05a812f1386272c02784991391013e02782eb010d013e381804e829f021c148812e816b02d4097413f8aba01aa075d24f00d502ee16386110fb2067435840878102271201ec055007a0cd2005c00b078e0b6c04084ef03421ecc4a089fc81030204356808700d600540408971017629f422d84e7241a1f2c2d185b923c6149c29692bd23aa23bc406837102c6030c0d882c0817700540048a970efe13d42aa918d121e00540048a970efe0cdc7f193ad0e7e318454c40878176020606680eb142e020400a82f5055604fc54b8087150e428cb519246810f2a3c7f088d31102)))) (q (q (ReplayFast.packedGroup 6 0x87c027865b029a02bc29f405182da04148268266801f05b40828005209a0034062804904ce031410e80e3009e0abc65182f513ca0602006c1b7024a0034083803e801b001402881b7018a01cc04580490346003412a800f043a046c098816f0299003e1a6961d07b100360b68105009218bc0d1800f00f6015c02d8131037e169c72b88bd001a02bc05dc14d006d022e06280490c5e068c0b086df105201ec02b805b0d8a06fc08d865b20260532039c11300d101460db812500a2044c01f405180a201240d180730dbe01540454073836e03140b680bb03460414024800500a2169c039904d01f5022e062811b2492065a039c1ef234a116c86886de80a300140b680490c5e04140d181bf28f606a403d808b01f603340838036800b160400280eb000a01cc0d480c5105e05a4021862f0346181409b87cd0f9616440a1871b0c86059425483411a9201446e841438f9601cc0b48005010e06a40cb81d280e718bc0d18605000a06dc0248073013a05740bb872a813b021c0db82a5024901ce002819f0c5e068c30287c50f9e06dc0248473029e06cc0cd8087004e01cc04e81250016017c32a953c813b16542c081a30742124a039c1a305fe02745db40058f8a06dc024862f037e04940058143030a05740b48073069e0bfc3b380051a6d06160a181b70c5e01240df81a30c0a061431f81bd2dee1d9caaf90a4830b06dc09280870cae06dc09280751a89050e0ac81b7028605a606281f3038505660db806c8297027c27541458192052c0a241538fca021a09cc62703b104862ce812c815f04fc2ab81be8067002c057803281ff002c03380e18972038207ec11f006d03ee37e807681f3020c03440f792260332079c5cd08c204fa04bc073012d03a6149808681c3130c53d406f826e01aa021c62902a2094201bc06f008600fc01b8125010e0654046403d8106013a01bc043007a00fc0e980370249010e01e925d1d6a010c04384c1012b0a4409a4053871604d2021c06f0d9600f401f872b0cfa049201ec0e100a6021c037803f024a010c730803d0d963b02021ceb50416345407f8202807b1aac18580e100a6021c01f8125032a19a403789f904023ad40d581a504d600f4756842d1a2a083474d8361059e025201ec09f1826304475a8043037e169c062846d01fe03dc68a8de124d600f2070c05300de023604386cb0e55014e75a80e100a63af438781c91d81014e07081c901c20b0c6098c110e0e0234178863d00a503860e6800b03a63ad401f812500de1c34761863d01c203cc7308b551d5a12040b280e881e701bc105825d01d335dc02740e18e063ad4262946b0c3a18840fd8ec08183069424082c08177086c0c7409590c206ba037c06f012a5454013409599b625ac0b4406f80de01a423b85f7013e22ac3838077010b0654043406f80de07141208227047e3ac47408cdb1add01be00d806f08ee17dc04f80850046021c4558706810b02141208026810b2ee47558929085a3442037c06f02b205a2037c01b090201bc0b18227010a336c73f40858856336c741406f925234542168eac80d3049401fc1df0062021404a803f00de01a4ad1880f01c207941228e631cda03fc02780c119a6386cb428e7105ca39d438980bb1cc90386018806f03be02140f280e11ce21c7c03640e1810a00c403795a3101e07447048095048a077c01f86ab0612099c15c82ff05ca11d473a8e651cd618443ec85010e5a1d3c4838c5880df01bc0ef8095007e0214018870301d203e468280e10486340c07981e319a6386c6848d1105fe0b9468980bb1a0d03e604295fb006203e438c809507a503e601891c50e06077c04a803f04023a24760880f1a7e0b9476280bb1d2103a60ef809500621c7c1338d1502a6050c0874095812a03a468a40f399da013c07e8d0c81d302140f28e7681c3568c0f04095812a0214afd4095901e00ec0188c091daa0d7c00582011d821f64762408580620254018864303be410c0188115010a077c079975a812b190c0ef8bb4810b077c07d406f851a021a00dc183003500c666a802b83ea077c015803119a618a4037803f12ee0e9c08a406f83be426404240318056077c0188bf312d100c601885df005500c6018802b01d207d40ef81ad00de2ef408a406f83be01041279685030a07e475b8ebb1d1a02ec74140318056077c14b8299007e21b404381f300ed00ae0fa80e90056038469f8139006202540f3806f1ce102ee34a80ba812b3adc037c7d906be002a015c0e11a7e04e401d803103be334c314953f2abe0e9c15c806f04a202540f3802a812b39946b48e630e5a048404a82ad10fa21dc41c88892d0e0a841c740e983ea077c17280f901c234fc01d81392a7e03a209cce7503ce3aea074c1f505ca077c07488b10e7e077c172903d006204e475b87d903d6002a09cc03103ce35a47358e710fb2228c27f850104be01ba074c1df03ea0b9402081cb0bce04e407480e183ee07e407040e98bd6179c07441f79cde0794687413983be41ec5da806f00620b7c09c8141021e3a1438987151d6d00c612281e7006107d60ef81f503ee10040f38e6683eb3a5c0fa81e31a1e2eac737408584ba045402c803b010a09540d4811a80ef01dc3928086842703140f9814d009d070e41781c30d9503ae0c580ea819b116c06641fb8d56) (q (ReplayFast.packedGroup 6 0x744311803f0279003e00081f3000a0564004c005018a09aa002c00103e60362000c01b0012005401280010b46174c01b8627001e1bf40f488f1184e02a40028107002d003e012801b0002168c01b862700e6472c92480b900f602bca3d800e800300f400080ba807b0054012801b013a001402380ba804b002400d8015091201243628025007a012c37e86f9038e03740c9818c80970054004803d004a021c000819300e900f60128009003600542d18073090e064c22d86fd06823eb2012c01b01ae002400a8087007a0b0402585b50b4649ac22d86fd068200940bd404b807a01240048091008f0054004801b00021bf417c80dd038d000600a80090002011c06e879e808f021c1a080a51f8500f600d84890092011c00580150012000402180530096024401e820b00d9014e00480730121012600d8489002a01bc00040158012006c0008205009e008c24480150116065c0d8811a802b006c02780230912060c18a89290029002600d82630012013c011848900ee1072004c009078e006c004806b000201242dc87cb02c21d04044868d209a13dc0df4049803601ac024840704d60b040a8805280e706245d3406b80364144131848900e60b0434e800100d61a3432d880d00ef0f1c00440738036122402181a10011014e044868d0d8a076a004c053003601cc044868d001207b2039c053003602fa037c31500d71a7402181dd0272022a029c205017500564b58014809f1b2c0444009801202ea025c005010e038c03681b7030e0e2409a84c11e9e026c13681fd1e51002600d80bf01121a34362808704c600048e580090a4e017c329804b0582001418890511c76013c123404b8002021c004805f0ca6472c293801b0b4602fc02588e708b6013e0298fbd096e05ea025c01b04c6022434686c50255011e00181c9011100de13382c90111003e83880148003006c01b8089009e11f407580010f96000400d80370112003c34686c504c6091a000c037009e0014007815b0036022436580870392002c1a0804b1ba23f0c78b806d008e077c1c48000809f003c0ad80370036022436580870d1a1b14131905102de091c1a083010522011a01ec01502f2013a007c03700360224365800f0b4604fc01e80d7090e164c22d811900a606d201ec00f027e00dc00d80890d960014060803d26561bf40299229001201bc08b8083015900f600d8037011211ac0ce800f027e06442d186cb18761a343628263019a04bc06d810700d61b7c31e873a801f00dc00d80890d9601cc06680dd001e053401e812480e700dc00d805300da020c064800516d60302029c221240618f415b932b014e122201bc01b01b2008c244817f01b2006c01184890d7a1b2418a896b00e6287a00dc077003600dc062819502ce2aac01c403781b2031200dc01b1d6a006c06280bd021a0a1c043802302aa1c9c45582d6803701dc0628003001602f400d810d0206035401b8087096e05243cf88ab039e00ba01bc003001603541028023006e4e3445580d0803701dc06280e700a60474494801a80a7081406280230006002c05e80c30196009c0eb80d500a605ac01b859d01ba036c0598021055e037c9dc83ab2215039e06280030016021c2608027174e014a03bc0c500ee0366143808680ef031401180bd01f203ec086807701ce05cc06c40fb804e089c0a240f999b622ac39240e78502049203bc0c500ee008c0ab810d01f101de06280bd00da020c064848100ee22ac01740e384561c5411740d982c6020a06bc57d0b16121a058c7ad239502260448488814f001429b40a5896e1304148813a813b00a40588098811f1b2c393408b811e029c21582cc81130014135400180022e3441a407b8e52054a03acfad0e1a3e9a039c083002901c6371814880d30dac0d24061a812017a02ec0a500aa039a02dc00506490146381826b034a02dc0879229002d00161f9800500a212cc02d820503e2133404382a7040a021c0a4855300e2103c099405b80a2062c0024051800a18bc02480af239500de09a84b50291001600280930016061c81e81df009218bc01b80c500b6082c094805102be3e041148f831b561c541c4800120820aa2028c0790106014400c405b800a00dc06280930016061c31781a300ba06a40f981ef010e009c1c4813502921674371812d0196034c08a805b016501760d1804f029a016e0088196806f40f408f8019006e081c23a808880af0de4043405181de044a01fc57b112d003e0a6803e800b00140db8125001e0814006400f813a0012006c11f007d00160db800d000a041c0344005818a06dc024800d001e0574133821d03e6081400281a3009e0144010818119450146006800f040a0364109400d800a06dc0b680490c5e0414092800d08e607cc0d4847108ca07c40398087037e195c2cb8c9702c2002c0a680510ece01d418f4051837a3af2006c0c5036e01240d1811b002a00340ae820504ce08740a68131032d003e0db8125001e042c01f400f801a0314024862f001e160c0b0804f029a02bc2e6400f801a00140b68049020a068c826800f00a2015c124834d055e035c0484057818a0874071804f1946065c0bc89e480a306dc0b680490c5e04140d180d900ba036c0ba821f01f610ec3b2400f801a0314002816d009218bc08281a3001e036402e806100a2) (ReplayFast.packedGroup 5 0x3a00bc001002e133c0744017800203a400a800300b600040cd86cb139e09ac1338d7700ba00ec0be814701dd0056002811f0001003e043800985260002002c001040a03a2001c0050012010418a80090082000c0144009814211ec04c40058012000c000814b0051000e001800108f625ac0314003807200ec002800280130c5423d802e800b0004002811e8007000c0e0897306b1000e00080030012133cb8d805d0495000e00084eb013e000a002c001040a0a7c043400388f617da000c001000a000c0e485ab018a016c1b2400988ee010cb8d4005801200040f981ef01020024002800103e6021c0f781f1001e005c028847b002a0c6407a4015802a00040d481f3000a002400781ef010e070400b805108e606640d385b90f9608740104017801e00040f781f3001600540e081a70b720024002801b0716031413587cb043a008408a8017009a212ca4d4021800201e403f86df004213f4219401b800207c40d481ef03e6021c0058009029204d4038859d025a032c0698569016500560928009000a00c2007c009000a003c0158124801f0024002800103e6021c0d48061000207cc043800f050e06da007c00b0012001400081f3010e07c40f781a9001e00cc0628015022a032c00d86dd02f6048404a401b92d2021a00ac00f000207cc0438009000a081c0af8e970e223a62007c7cb034616e4004800108f618a4007811500fa081c01d80790d8a005436f8432802b514c055400f800204242398009000a07540d44009800a00040f981f10352044c004805b002a003c00d8043004a06840a64025802a00040f881968037021c3888126801f005400480010222098c085800503e6021c0f881ef035212cc00d802504a2024c0058159030e003c1c4821d0e121f6c0a4813500ae01b409681b901a604c40594025800206a40f981ef03e2044413386ab010e12cc148817b012a01c429d8716803708e400d82710465006e0438251016e48a413b829c802b00040d481f3000a044c085800900b607040f78017245206ec13f96e8801f002c0c3838900e2052428f81348013000408881f3017d001600081ef03e6001435580870ca207c425981a90392002c04a885111b2240438b86e302f500160008005018a07cc1358159000207cc0f78005018a099c32f826b0012016c41681a90126003c4c2806d04d6061c133865f04124c8c0138013068240741818f88801f002c0c3862300be06f4a358745217a082400d40098002001402d80c5105a07bc0f981a90126002c0048623008a0744133865f001e061cb49801500be51ac3a290bd003722b41a08fd2802b001402296930cda))) (q (ReplayFast.packedGroup 4 0x5840048003000a002c0d18435086e0b64080803701c9002e008800b000a05842dd80090006005400b801b007200bc49480d10032120c2378cd300421cea00cc00312d6007200bc0090016000c02240158006008c0224011800a002410880930006000430f861d01fd003e001801a80170024002800b0c46005c1cd81248017009c31e8211061600440b085bb0126000c0008ca10e020af40d285f9019e22f400580e10b4e40740334005801200040428004801b0a7c000400380060004002c125002a0032001c0050012003c001803d018e000408f804b0002047c026803d009200ac0ea8209003100ae00780030002047c01e847b009e00ac7608e611d8634543488096809f000408f804d030e00f4049800b0092085c0cc83230712461409a404d801e11ec001803d03be012400082b9036e047c02681d500563b0473081231d85013600780030002047c063803d009703bc02c805513cd0126001805a808f013c0434045811e021a021cc45010d00fe38181bc807b066c043403b816a021a011c023010d00de0bf8086805b00b404340338626021a018c739010d00be35e808680571c7404340278e32021a012c6eb010d0086334808680371c9c04340178cea021a00ac001040a0a94043400f801e005c00a8001157a192c6f0400f899e) (q (ReplayFast.packedGroup 3 0x14004808c800b003400540018006000407e800b000e001400185a3016200fc075400b8006000410880fc800f0014003820d0422168c00180f30001001e00180fd0001001600280090422000c05d400580120014001800b001e009c01d81ff02b6001c49480d0801f0024001801b02c2001400581a30012000c02186230c0a033c01885bb004a0d240078041103e0f3c11b80f104be0ac415a8141238a03dc009801e801f000c0148046801700240018005008605840008037061609ac018800b004a00d4063800f01da028c032839b024a0214107817101dd003e185802d006601a4489891a8017002401b800e800b) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36998 : (runProg 6 (evenMask 217) (s36998,get4 s36998 0) p36998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h27 h64 h76 h78 h87 h88 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s36998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z4901,Z1023,Z1023⟩,⟨Z1771,(R Z6266 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z3572,Z180,Z180⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z5176 u14 14) u78 78),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u102 Z1988 102),Z6562,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2674,(R Z7326 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨Z1349,Z5615,Z1349,Z1349⟩,⟨Z2175,(R Z6764 u16 16),Z2175,Z2175⟩,⟨(R Z2839 u87 87),(R (R Z7460 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z774,(R (R Z4188 u14 14) u78 78),Z774,Z774⟩,⟨(R u93 Z1517 93),Z6046,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2316 109),Z6939,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R (R Z7758 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R (R Z5075 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1840,Z6316,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z7193,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1218 24),(R (R Z5192 u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2028,Z6614,Z2028,Z2028⟩,⟨(R u113 Z2719 113),(R Z7365 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z5769,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u43 Z2213 43),Z6793,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2887 u128 128),(R (R Z7530 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1556,Z6102,Z1556,Z1556⟩,⟨(R u109 Z2356 109),Z6988,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3078 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1110 24),(R (R Z5098 u14 14) u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1874,Z6366,Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z7261,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3713,Z285,Z285⟩,⟨Z1311,Z5324,Z1311,Z1311⟩,⟨Z2066,Z6664,Z2066,Z2066⟩,⟨(R u102 Z2768 102),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4122 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,Z5954,Z1431,Z1431⟩,⟨Z2242,(R (R Z6868 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2953,Z7608,Z2953,Z2953⟩⟩,⟨⟨Z926,(R (R Z4762 u14 14) u78 78),Z926,Z926⟩,⟨(R u93 Z1601 93),Z6158,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2457 u16 16),Z7017,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),(R (R Z7839 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1930 109),Z6498,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z344,Z3765,Z344,Z344⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨(R u102 Z2087 102),Z6702,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u23 Z2796 23),Z7435,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4164 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z6002,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2276 107),Z6913,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2985,Z7695,Z2985,Z2985⟩⟩,⟨⟨(R u24 Z990 24),Z4810,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1674 u128 128),Z6220,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2500 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3252,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5058 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1777,(R Z6280 u16 16),Z1777,Z1777⟩,⟨(R u49 Z2523 49),(R Z7174 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3598,Z190,Z190⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z5180 u14 14) u78 78),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u102 Z1992 102),Z6570,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2678,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z386,Z3843,Z386,Z386⟩,⟨Z1354,Z5639,Z1354,Z1354⟩,⟨Z2195,(R Z6769 u16 16),Z2195,Z2195⟩,⟨(R u24 Z2844 24),Z7475,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z812,Z4280,Z812,Z812⟩,⟨Z1532,Z6066,Z1532,Z1532⟩,⟨(R u109 Z2321 109),Z6944,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),(R (R Z7767 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1098 24),(R (R Z5082 u14 14) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1847,Z6330,Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z7223,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1227 24),Z5213,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2043,(R (R Z6626 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2731,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 (R u12 Z1416 12) 27),Z5776,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u107 Z2227 107),Z6810,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7556 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1571 u78 78),Z6114,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2361 109),Z6999,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3093,(R (R Z7811 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5117 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1879,Z6386,Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3721,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1315,Z5373,Z1315,Z1315⟩,⟨(R Z2072 u38 38),Z6676,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u102 Z2772 102),Z7401,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4128 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1452,Z5962,Z1452,Z1452⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6882 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2964,Z7614,Z2964,Z2964⟩⟩,⟨⟨Z932,(R (R Z4766 u14 14) u78 78),Z932,Z932⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z6168 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2476,(R (R Z7026 u64 64) u128 128),Z2476,Z2476⟩,⟨(R u109 Z3145 109),(R (R Z7845 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z1146,(R (R Z5156 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u102 Z1973 102),Z6520,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2661,(R Z7311 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R Z350 u87 87),Z3794,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1337,Z5490,Z1337,Z1337⟩,⟨(R u102 Z2091 102),(R (R Z6712 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2815,Z7444,Z2815,Z2815⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z4168 u14 14) u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u93 Z1501 93),Z6014,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2299 45),(R Z6918 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R (R Z7722 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z999,Z4835,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6230 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3262 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),(R (R Z5066 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1807,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1807,Z1807⟩,⟨(R u49 Z2527 49),(R Z7179 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z5184 u14 14) u78 78),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z1996,Z6586,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z394,Z3859,Z394,Z394⟩,⟨Z1358,Z5648,Z1358,Z1358⟩,⟨Z2201,(R Z6775 u16 16),Z2201,Z2201⟩,⟨(R u24 Z2853 24),Z7483,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4366,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1542 u14 14) u29 29),Z6082,(R (R Z1542 u14 14) u29 29),(R (R Z1542 u14 14) u29 29)⟩,⟨(R u109 Z2325 109),Z6960,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z7778,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z5086 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1856,Z6338,Z1856,Z1856⟩,⟨Z2574,Z7244,Z2574,Z2574⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3656,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u93 Z1287 93),Z5243,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z6638,Z2048,Z2048⟩,⟨Z2756,(R Z7384 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z475 12),Z3884,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u27 Z1420 27),Z5784,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2232 107),Z6814,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),Z7584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z906,Z4732,Z906,Z906⟩,⟨(R u27 Z1579 27),Z6128,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7003,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3100 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R (R Z5122 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1886,(R (R Z6398 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2628,(R (R Z7291 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z310 23),Z3756,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1319,Z5387,Z1319,Z1319⟩,⟨(R u102 Z2079 102),(R (R Z6686 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u102 Z2776 102),Z7412,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R Z4132 u14 14) u78 78),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5972,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u43 Z2250 43),Z6895,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,Z7623,Z2973,Z2973⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4774,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u24 Z1636 24),Z6178,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2484 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3158,(R (R Z7851 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3547,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R Z5161 u14 14) u78 78),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u102 Z1980 102),Z6534,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2665,(R Z7316 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z354,Z3810,Z354,Z354⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨Z2095,Z6726,Z2095,Z2095⟩,⟨Z2821,(R (R Z7452 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z752,(R (R Z4174 u14 14) u78 78),Z752,Z752⟩,⟨(R u93 Z1506 93),Z6022,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2307 45),(R Z6928 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2994,(R (R Z7729 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z1004,Z4865,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6238 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z7139,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5070 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u107 Z1827 107),Z6300,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1214 24),(R (R Z5188 u14 14) u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2020,(R (R Z6597 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R Z7358 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3864,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1371 27),Z5757,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2205,Z6784,Z2205,Z2205⟩,⟨Z2867,(R (R Z7488 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4568,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u93 Z1549 93),Z6092,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2329,Z6967,Z2329,Z2329⟩,⟨(R Z3074 u64 64),Z7787,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1106 24),(R (R Z5093 u14 14) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1863,(R (R Z6348 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z7253,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3688,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1307,Z5271,Z1307,Z1307⟩,⟨Z2056,Z6654,Z2056,Z2056⟩,⟨(R Z2760 u38 38),(R Z7389 u16 16),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3988,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1425 12),Z5854,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2238 107),Z6850,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z7597,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,(R (R Z4755 u14 14) u78 78),Z921,Z921⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6138,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7008 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3104 u128 128),Z7833,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z5126 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1890,Z6440,Z1890,Z1890⟩,⟨Z2648,(R Z7297 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z331,Z3761,Z331,Z331⟩,⟨Z1323,Z5412,Z1323,Z1323⟩,⟨Z2083,Z6694,Z2083,Z2083⟩,⟨(R u102 Z2780 102),Z7419,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4150 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1493 93),Z5986,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2270 107),Z6904,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2979,(R (R Z7631 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z985 u87 87),Z4795,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1657,Z6202,Z1657,Z1657⟩,⟨(R u49 Z2491 49),(R Z7055 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3176⟩⟩,⟨⟨⟨Z173,Z3557,Z173,Z173⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R Z5172 u14 14) u78 78),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u102 Z1984 102),Z6550,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2670,(R Z7321 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u24 Z365 24),Z3816,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1345,Z5611,Z1345,Z1345⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6745,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2835 u87 87),Z7456,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z758,(R (R Z4182 u14 14) u78 78),Z758,Z758⟩,⟨(R u93 Z1513 93),(R Z6038 u16 16),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2311 45),Z6935,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2998,(R (R Z7740 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u24 Z1008 24),Z4887,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1756 u38 38),(R Z6252 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2515 113),Z7149,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,Z4902,Z1024,Z1024⟩,⟨(R u102 Z1774 102),(R Z6270 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2520 113),Z7167,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z186,Z3575,Z186,Z186⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R Z5177 u14 14) u78 78),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u102 Z1989 102),(R (R Z6565 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2675,(R Z7327 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z381,Z3830,Z381,Z381⟩,⟨Z1350,Z5622,Z1350,Z1350⟩,⟨Z2176,(R Z6765 u16 16),Z2176,Z2176⟩,⟨Z2840,Z7464,Z2840,Z2840⟩⟩,⟨⟨Z775,Z4220,Z775,Z775⟩,⟨(R u93 Z1518 93),Z6048,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2317 109),Z6940,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7762 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5078 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1841,Z6318,Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z7198,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3635,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 Z1219 24),Z5201,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2029,Z6618,Z2029,Z2029⟩,⟨(R u113 Z2720 113),(R Z7366 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5770,Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z6796,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7534,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1558,(R Z6106 u16 16),Z1558,Z1558⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6990,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3080,(R (R Z7795 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1111 24),(R (R Z5099 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1875,Z6370,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z7263,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3715,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1312,Z5342,Z1312,Z1312⟩,⟨Z2067,Z6666,Z2067,Z2067⟩,⟨Z2769,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4124 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1432 12),Z5956,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 Z2243 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R (R Z7611 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z927,(R (R Z4763 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1602 93),Z6160,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7018,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R (R Z5153 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1931 109),Z6502,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,(R Z7307 u16 16),Z2654,Z2654⟩⟩,⟨⟨(R Z347 u87 87),Z3767,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1334,Z5477,Z1334,Z1334⟩,⟨(R u102 Z2088 102),(R (R Z6706 u64 64) u128 128),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u23 Z2797 23),Z7440,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4165 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2294 u76 76),Z6915,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2986,(R (R Z7696 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u24 Z994 24),Z4812,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1675 u88 88) u128 128),Z6222,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2502 49),Z7078,(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3258 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z5060 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1781,(R Z6282 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z7175 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3601,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z5181 u14 14) u78 78),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u102 Z1993 102),Z6574,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2679,(R Z7343 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z388,Z3847,Z388,Z388⟩,⟨Z1355,Z5641,Z1355,Z1355⟩,⟨Z2197,(R Z6770 u16 16),Z2197,Z2197⟩,⟨(R u24 Z2847 24),(R (R Z7478 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z813,Z4334,Z813,Z813⟩,⟨Z1534,Z6070,Z1534,Z1534⟩,⟨(R u109 Z2322 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R (R Z7768 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1099 24),(R (R Z5083 u14 14) u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1849,Z6332,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨Z2044,(R (R Z6628 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2734,(R Z7379 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R u27 Z1417 27),Z5777,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2228 107),Z6811,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7561,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨Z1572,Z6116,Z1572,Z1572⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7000 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3094,(R (R Z7814 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z87,Z3436,Z87,Z87⟩,⟨Z1115,(R (R Z5118 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1882,Z6390,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1316,Z5378,Z1316,Z1316⟩,⟨(R u102 Z2076 102),Z6678,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2773,Z7406,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4129 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1454,(R Z5966 u16 16),Z1454,Z1454⟩,⟨(R u43 Z2247 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2965,(R (R Z7617 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z933,(R (R Z4767 u14 14) u78 78),Z933,Z933⟩,⟨Z1625,(R Z6170 u16 16),Z1625,Z1625⟩,⟨Z2479,(R (R Z7030 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7847 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3521,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1147 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1975 102),Z6526,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2662,(R Z7313 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z351 u87 87),Z3795,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1338,Z5491,Z1338,Z1338⟩,⟨Z2092,Z6713,Z2092,Z2092⟩,⟨Z2816,Z7448,Z2816,Z2816⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z4169 u14 14) u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u93 Z1503 93),Z6016,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2300 45),(R Z6919 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,(R (R Z7726 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z1000 24),Z4836,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6232 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),(R (R Z5067 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u107 Z1815 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z7183 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z5185 u14 14) u78 78),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2006,Z6588,Z2006,Z2006⟩,⟨(R u49 Z2686 49),(R Z7353 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z397,Z3860,Z397,Z397⟩,⟨Z1359,Z5650,Z1359,Z1359⟩,⟨Z2202,(R Z6777 u16 16),Z2202,Z2202⟩,⟨(R u24 Z2856 24),Z7484,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4448,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1544 u14 14) u29 29),Z6086,(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u109 Z2326 109),Z6961,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,(R (R Z7781 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R (R Z5087 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1858,Z6340,Z1858,Z1858⟩,⟨Z2575,Z7246,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u38 38),Z3680,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1290,Z5244,Z1290,Z1290⟩,⟨Z2049,Z6640,Z2049,Z2049⟩,⟨(R Z2757 u38 38),(R Z7386 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z484 u14 14),Z3885,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 (R u12 Z1421 12) 27),Z5785,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u107 Z2233 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z907,(R (R Z4751 u14 14) u78 78),Z907,Z907⟩,⟨(R u23 Z1580 23),Z6130,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7004,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3101 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5123 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1887,(R (R Z6400 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2645,(R (R Z7292 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u23 Z320 23),Z3758,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1320,Z5402,Z1320,Z1320⟩,⟨Z2080,(R (R Z6688 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u102 Z2777 102),Z7413,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u12 (R Z589 u11 11) 12),(R (R Z4138 u14 14) u78 78),(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5974,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6898,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2975,(R (R Z7626 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z972,Z4782,Z972,Z972⟩,⟨(R (R Z1648 u16 16) u64 64),Z6190,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2485 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3163,(R (R Z7852 u64 64) u128 128),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z160,Z3548,Z160,Z160⟩,⟨(R u24 (R u23 Z1152 23) 24),(R (R Z5162 u14 14) u78 78),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u102 Z1981 102),Z6538,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2666,(R Z7317 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u24 Z356 24),Z3811,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1342,Z5503,Z1342,Z1342⟩,⟨Z2100,(R (R Z6730 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2827,Z7453,Z2827,Z2827⟩⟩,⟨⟨Z753,(R (R Z4176 u14 14) u78 78),Z753,Z753⟩,⟨(R u93 Z1507 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2308 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2995,(R (R Z7731 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z1005,Z4866,Z1005,Z1005⟩,⟨Z1731,(R Z6240 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z7140,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3323,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1067 u29 29),(R (R Z5071 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u107 Z1828 107),Z6306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z7189,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1215 24),(R (R Z5189 u14 14) u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2021,(R (R Z6598 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3866,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z5759,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨Z2206,Z6788,Z2206,Z2206⟩,⟨Z2869,Z7497,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4576,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1550 93),Z6094,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2330 45),Z6969,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3075 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),(R (R Z5095 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1866,Z6352,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z7255,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3694,Z276,Z276⟩,⟨Z1308,Z5273,Z1308,Z1308⟩,⟨Z2057,Z6658,Z2057,Z2057⟩,⟨Z2762,(R Z7390 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4012,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1426,Z5857,Z1426,Z1426⟩,⟨(R u107 Z2239 107),Z6852,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z7600,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z922,(R (R Z4758 u14 14) u78 78),Z922,Z922⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6140,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7012,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,Z7834,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z5148 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2650,(R Z7298 u16 16),Z2650,Z2650⟩⟩,⟨⟨Z333,Z3762,Z333,Z333⟩,⟨Z1324,Z5413,Z1324,Z1324⟩,⟨Z2084,Z6696,Z2084,Z2084⟩,⟨Z2782,Z7421,Z2782,Z2782⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4152 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1494 93),Z5990,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2271 107),Z6906,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2982,(R (R Z7632 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R Z986 u91 91),Z4796,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1663,Z6206,Z1663,Z1663⟩,⟨(R u49 Z2492 49),(R Z7057 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3178⟩⟩,⟨⟨⟨Z174,Z3559,Z174,Z174⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R Z5173 u14 14) u78 78),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u102 Z1985 102),Z6554,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2671,(R Z7322 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z366,Z3817,Z366,Z366⟩,⟨Z1346,Z5612,Z1346,Z1346⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2836 u87 87),Z7457,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z767,(R (R Z4183 u14 14) u78 78),Z767,Z767⟩,⟨(R u93 Z1514 93),(R Z6040 u16 16),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2312 45),Z6936,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R (R Z7747 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z1017,Z4888,Z1017,Z1017⟩,⟨(R u102 Z1768 102),(R Z6254 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2516 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3236 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z4903,Z1025,Z1025⟩,⟨(R u102 Z1775 102),(R Z6274 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2521 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3578,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R Z5178 u14 14) u78 78),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u102 Z1990 102),(R (R Z6566 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2676,(R Z7328 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z383,Z3831,Z383,Z383⟩,⟨Z1351,Z5623,Z1351,Z1351⟩,⟨Z2178,(R Z6766 u16 16),Z2178,Z2178⟩,⟨Z2841,(R (R Z7467 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z776,Z4248,Z776,Z776⟩,⟨Z1519,Z6052,Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z6941,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),Z7764,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1096 24),(R (R Z5079 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1843,Z6322,Z1843,Z1843⟩,⟨(R u113 Z2553 113),Z7200,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1220 24),Z5203,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2032,Z6620,Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1414 27),Z5772,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6798,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨(R Z2889 u88 88),(R (R Z7538 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4684,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1560,(R Z6108 u16 16),Z1560,Z1560⟩,⟨(R u109 Z2358 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3082,(R (R Z7796 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R (R Z5100 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1876,Z6382,Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3716,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1313,Z5346,Z1313,Z1313⟩,⟨Z2068,(R (R Z6670 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u102 Z2770 102),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4126 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u12 Z1433 12),Z5958,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 Z2244 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2959,Z7612,Z2959,Z2959⟩⟩,⟨⟨Z930,(R (R Z4764 u14 14) u78 78),Z930,Z930⟩,⟨Z1608,Z6162,Z1608,Z1608⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R (R Z5154 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1970 102),Z6514,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2659,(R Z7309 u16 16),Z2659,Z2659⟩⟩,⟨⟨Z348,Z3769,Z348,Z348⟩,⟨Z1335,Z5478,Z1335,Z1335⟩,⟨(R u102 Z2089 102),(R (R Z6708 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u23 Z2805 23),Z7442,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4166 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z6010,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z7703,Z2987,Z2987⟩⟩,⟨⟨(R u24 Z995 24),Z4828,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1676 u88 88) u128 128),Z6226,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z7091,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R (R Z5063 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1784,(R Z6284 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z7177 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3602,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z5182 u14 14) u78 78),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u102 Z1994 102),Z6578,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2680,(R Z7348 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨Z1356,Z5645,Z1356,Z1356⟩,⟨Z2199,(R Z6773 u16 16),Z2199,Z2199⟩,⟨(R u24 Z2850 24),Z7479,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z823,Z4336,Z823,Z823⟩,⟨Z1537,Z6072,Z1537,Z1537⟩,⟨(R u109 Z2323 109),Z6956,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),Z7772,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R (R Z5084 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1850,Z6334,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z7238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨(R Z1279 u29 29),Z5219,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2046,Z6630,Z2046,Z2046⟩,⟨Z2745,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R u27 Z1418 27),Z5781,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2229 107),Z6812,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z904,Z4720,Z904,Z904⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6120,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7001,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3098,(R (R Z7816 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨Z1126,(R (R Z5120 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1884,Z6392,Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z7288,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3724,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1317,Z5379,Z1317,Z1317⟩,⟨(R u102 Z2077 102),Z6680,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u102 Z2774 102),Z7409,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R Z4130 u14 14) u78 78),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨Z1457,(R Z5968 u16 16),Z1457,Z1457⟩,⟨(R u43 Z2248 43),(R Z6885 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2970,Z7618,Z2970,Z2970⟩⟩,⟨⟨Z934,Z4769,Z934,Z934⟩,⟨(R u24 Z1627 24),(R Z6172 u16 16),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R Z2482 u128 128),Z7032,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7848 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3522,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R Z5159 u14 14) u78 78),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u102 Z1976 102),(R (R Z6530 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2663,(R Z7314 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R Z352 u87 87),Z3799,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1339,Z5494,Z1339,Z1339⟩,⟨Z2093,(R Z6715 u16 16),Z2093,Z2093⟩,⟨Z2818,Z7449,Z2818,Z2818⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z4170 u14 14) u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u93 Z1504 93),Z6018,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2301 45),(R Z6923 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2991,Z7727,Z2991,Z2991⟩⟩,⟨⟨(R u24 Z1001 24),Z4859,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7129,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R (R Z5068 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1818 107),Z6294,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z7184 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1212 24),(R (R Z5186 u14 14) u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2017,Z6590,Z2017,Z2017⟩,⟨(R u49 Z2688 49),(R Z7354 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3861,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1362 27),Z5754,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2203,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2203,Z2203⟩,⟨(R u24 Z2859 24),(R (R Z7485 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z827 u78 78),Z4460,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u93 Z1546 93),Z6088,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2327 109),Z6962,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3067,Z7783,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,(R (R Z5089 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1859,Z6342,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3683,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u93 Z1299 93),Z5245,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2054,Z6646,Z2054,Z2054⟩,⟨(R Z2758 u38 38),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z495,Z3886,Z495,Z495⟩,⟨(R u27 Z1422 27),Z5786,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2234 107),Z6846,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z7593,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,(R (R Z4752 u14 14) u78 78),Z908,Z908⟩,⟨(R u23 Z1581 23),Z6132,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7005,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3102,(R (R Z7829 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R Z5124 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1888,Z6424,Z1888,Z1888⟩,⟨Z2646,(R Z7294 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z322,Z3759,Z322,Z322⟩,⟨Z1321,Z5404,Z1321,Z1321⟩,⟨Z2081,Z6690,Z2081,Z2081⟩,⟨Z2778,Z7414,Z2778,Z2778⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R Z4140 u14 14) u78 78),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5976,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6900 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2976,Z7628,Z2976,Z2976⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4783,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1652,Z6194,Z1652,Z1652⟩,⟨(R Z2486 u128 128),(R Z7037 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3165⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3550,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z5163 u14 14) u78 78),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u102 Z1982 102),Z6542,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2667,(R Z7318 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u24 Z359 24),Z3813,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1343,Z5505,Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,Z7454,Z2830,Z2830⟩⟩,⟨⟨Z755,(R (R Z4178 u14 14) u78 78),Z755,Z755⟩,⟨(R u93 Z1509 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2309 45),Z6932,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2996,(R (R Z7732 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u24 Z1006 24),Z4867,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1754 u38 38),(R Z6244 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2513 113),Z7141,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z5072 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z6310,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z7191,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1216 24),(R (R Z5190 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2022,(R (R Z6599 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u113 Z2714 113),(R Z7363 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3868,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z5760,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u43 Z2211 43),Z6789,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2872,(R (R Z7500 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1552 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2332 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3076,Z7791,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),(R (R Z5096 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1870,Z6358,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3707,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1309,Z5294,Z1309,Z1309⟩,⟨Z2058,Z6660,Z2058,Z2058⟩,⟨(R u102 Z2763 102),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4036,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u12 Z1429 12),Z5858,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 Z2240 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z7601,Z2942,Z2942⟩⟩,⟨⟨Z923,(R (R Z4759 u14 14) u78 78),Z923,Z923⟩,⟨(R u27 Z1591 27),Z6152,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2435,(R (R Z7015 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u45 Z3108 45),(R (R Z7836 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R (R Z5150 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2651,(R Z7303 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨Z1325,Z5434,Z1325,Z1325⟩,⟨Z2085,(R (R Z6698 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2787,(R (R Z7422 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4154 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1495 93),Z5994,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2273 107),Z6907,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,Z7688,Z2983,Z2983⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4806,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z1672 u88 88),Z6214,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2495 49),(R Z7062 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z177,Z3560,Z177,Z177⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z5174 u14 14) u78 78),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u102 Z1986 102),Z6556,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2672,(R Z7323 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u24 Z369 24),Z3823,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1347,Z5613,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6758,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2837 u87 87),Z7458,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z772,(R (R Z4184 u14 14) u78 78),Z772,Z772⟩,⟨(R u93 Z1515 93),Z6042,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2314 109),Z6937,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3005 43),(R (R Z7753 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1018,Z4891,Z1018,Z1018⟩,⟨(R u102 Z1769 102),(R Z6258 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2517 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3237,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R (R Z5057 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u102 Z1776 102),(R Z6278 u16 16),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2522,(R Z7173 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z189 u76 76),Z3579,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z5179 u14 14) u78 78),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u102 Z1991 102),(R (R Z6568 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2677,(R Z7330 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z384,Z3842,Z384,Z384⟩,⟨Z1353,Z5636,Z1353,Z1353⟩,⟨Z2179,(R Z6768 u16 16),Z2179,Z2179⟩,⟨Z2843,(R (R Z7473 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z811,Z4262,Z811,Z811⟩,⟨Z1530,Z6062,Z1530,Z1530⟩,⟨(R u109 Z2320 109),Z6942,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R (R Z7765 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1097 24),(R (R Z5081 u14 14) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1844,Z6326,Z1844,Z1844⟩,⟨(R u113 Z2554 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1221 24),Z5207,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2038,(R (R Z6625 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R Z7373 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1415 27),Z5774,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2226 107),Z6801,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4688,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1563,Z6110,Z1563,Z1563⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6997,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3092,(R (R Z7807 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R (R Z5101 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1877,Z6384,Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3719,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1314,Z5350,Z1314,Z1314⟩,⟨Z2069,Z6674,Z2069,Z2069⟩,⟨Z2771,Z7398,Z2771,Z2771⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4127 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1450,Z5960,Z1450,Z1450⟩,⟨(R u43 Z2245 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,Z7613,Z2962,Z2962⟩⟩,⟨⟨Z931,(R (R Z4765 u14 14) u78 78),Z931,Z931⟩,⟨(R u93 Z1614 93),(R (R Z6166 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7022,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),Z7843,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z139,Z139⟩,⟨(R Z1145 u88 88),(R (R Z5155 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1972 102),Z6518,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2660,(R Z7310 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z349 u87 87),Z3773,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1336,Z5480,Z1336,Z1336⟩,⟨(R u102 Z2090 102),(R (R Z6710 u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u23 Z2807 23),(R (R Z7443 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z724,(R (R Z4167 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1500 93),Z6012,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2298 45),(R Z6917 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2988,(R (R Z7704 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u24 Z996 24),Z4834,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z6229 u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2506 113),Z7092,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3261 u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),(R (R Z5064 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z1789 43),(R Z6286 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z7178 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3603,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R Z5183 u14 14) u78 78),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u102 Z1995 102),Z6582,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2681,(R Z7351 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z392,Z3858,Z392,Z392⟩,⟨Z1357,Z5647,Z1357,Z1357⟩,⟨Z2200,(R Z6774 u16 16),Z2200,Z2200⟩,⟨Z2852,(R (R Z7482 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4352,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R (R Z1540 u14 14) u29 29),Z6078,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u109 Z2324 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u91 91),(R (R Z7775 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z5085 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1853,Z6336,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3654,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z6634,Z2047,Z2047⟩,⟨Z2749,(R Z7383 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z474 12),Z3883,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u27 (R u12 Z1419 12) 27),Z5783,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u107 Z2230 107),Z6813,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2908 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z905,Z4724,Z905,Z905⟩,⟨(R u27 Z1578 27),Z6126,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7002,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R (R Z5121 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1885,Z6394,Z1885,Z1885⟩,⟨Z2626,(R (R Z7289 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z309,Z3733,Z309,Z309⟩,⟨Z1318,Z5380,Z1318,Z1318⟩,⟨(R u102 Z2078 102),Z6682,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2775,(R (R Z7410 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z4131 u14 14) u78 78),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5970,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6887,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2971,(R (R Z7622 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z936,Z4771,Z936,Z936⟩,⟨(R u24 Z1630 24),Z6174,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2483,(R (R Z7033 u64 64) u128 128),Z2483,Z2483⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7850 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3546,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z5160 u14 14) u78 78),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u102 Z1979 102),(R (R Z6532 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2664,(R Z7315 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨Z1340,Z5495,Z1340,Z1340⟩,⟨Z2094,Z6725,Z2094,Z2094⟩,⟨Z2819,Z7451,Z2819,Z2819⟩⟩,⟨⟨(R Z750 u11 11),(R (R Z4172 u14 14) u78 78),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u93 Z1505 93),Z6020,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2306 45),(R Z6926 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2993,Z7728,Z2993,Z2993⟩⟩,⟨⟨(R u24 Z1002 24),Z4864,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R (R Z5069 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 Z1819 107),Z6296,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z7186 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3616,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u24 Z1213 24),(R (R Z5187 u14 14) u78 78),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2018,Z6594,Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z7357 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,⟨(R u27 Z1365 27),Z5755,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2204,Z6779,Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R (R Z7487 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z828 u76 76),Z4464,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u93 Z1547 93),Z6090,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2328 109),Z6963,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5092 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1862,(R (R Z6346 u64 64) u128 128),Z1862,Z1862⟩,⟨(R u49 Z2578 49),Z7248,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3684,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1304 u91 91),Z5270,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2055,(R (R Z6650 u64 64) u128 128),Z2055,Z2055⟩,⟨(R Z2759 u38 38),(R Z7388 u16 16),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z505,(R (R Z3980 u14 14) u78 78),Z505,Z505⟩,⟨(R u27 (R u12 Z1423 12) 27),Z5787,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u107 Z2236 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z920,(R (R Z4753 u14 14) u78 78),Z920,Z920⟩,⟨Z1582,Z6134,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7007,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3103 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R (R Z5125 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1889,Z6436,Z1889,Z1889⟩,⟨Z2647,(R Z7296 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z328,Z3760,Z328,Z328⟩,⟨Z1322,Z5405,Z1322,Z1322⟩,⟨Z2082,Z6692,Z2082,Z2082⟩,⟨(R u102 Z2779 102),Z7415,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z618,(R (R Z4149 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1465 u76 76),Z5980,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u107 Z2269 107),(R Z6901 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R (R Z7629 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4789,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1654,Z6198,Z1654,Z1654⟩,⟨(R u49 Z2490 49),(R Z7054 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3167⟩⟩,⟨⟨⟨Z164,Z3553,Z164,Z164⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R Z5164 u14 14) u78 78),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u102 Z1983 102),Z6546,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2669,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u24 Z363 24),Z3814,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1344,Z5507,Z1344,Z1344⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6739,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,Z7455,Z2834,Z2834⟩⟩,⟨⟨Z756,(R (R Z4180 u14 14) u78 78),Z756,Z756⟩,⟨(R u93 Z1510 93),Z6032,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2310 45),Z6933,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2997,Z7739,Z2997,Z2997⟩⟩,⟨⟨(R u24 Z1007 24),Z4873,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1755,(R Z6250 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z5073 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6314,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z7192,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1217 24),(R (R Z5191 u14 14) u78 78),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2025,(R (R Z6600 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R Z7364 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3873,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z5768,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u43 Z2212 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,Z7526,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1554 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2335 45),Z6982,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),Z7792,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1109 24),(R (R Z5097 u14 14) u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1873,Z6362,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z7257,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3708,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1310,Z5296,Z1310,Z1310⟩,⟨Z2059,Z6662,Z2059,Z2059⟩,⟨Z2764,(R Z7392 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z509 u76 76),Z4044,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1430 12),Z5869,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2241 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R (R Z7604 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z924,(R (R Z4761 u14 14) u78 78),Z924,Z924⟩,⟨(R u23 Z1592 23),Z6156,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2456 u64 64),Z7016,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),Z7837,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z5151 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6494,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2652,(R Z7305 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z341,Z3764,Z341,Z341⟩,⟨Z1326,Z5440,Z1326,Z1326⟩,⟨(R u102 Z2086 102),(R (R Z6700 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2795,Z7434,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4156 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1496 93),Z5998,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2274 107),Z6908,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,Z7693,Z2984,Z2984⟩⟩,⟨⟨Z989,Z4809,Z989,Z989⟩,⟨(R (R Z1673 u88 88) u128 128),Z6218,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2499 49),(R Z7065 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z179,Z3561,Z179,Z179⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R Z5175 u14 14) u78 78),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u102 Z1987 102),Z6558,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2673,(R Z7325 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u24 Z372 24),Z3826,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1348,Z5614,Z1348,Z1348⟩,⟨Z2155,(R (R Z6763 u64 64) u128 128),Z2155,Z2155⟩,⟨(R Z2838 u87 87),Z7459,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z773,(R (R Z4186 u14 14) u78 78),Z773,Z773⟩,⟨(R u93 Z1516 93),Z6044,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2315 109),Z6938,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7757,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z1019,Z4899,Z1019,Z1019⟩,⟨(R u102 Z1770 102),(R Z6260 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2518 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3232 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36998 ok36998)
