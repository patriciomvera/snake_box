import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32677 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 1035927981128999074) (lf 900818886352863260) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630279) (lf 1080973869248512072) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 93467883945996) (lf 16040911047) (lf 16040911047))) (node (node (lf 756688309476966532) (lf 3506545) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403915789) (lf 9150341752166807830558) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 1098994317085540366) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302051044) (lf 1098959680723943444) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 11289920812058490978322) (lf 8855301938875533361192) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777815) (lf 1044957720908464176) (lf 1777815) (lf 1777815)) (node (lf 7852564565) (lf 8560226089090658467876) (lf 7852564565) (lf 7852564565))) (node (node (lf 86871821664394) (lf 100065759117336) (lf 86871821664394) (lf 86871821664394)) (node (lf 66524816023593) (lf 864791189114060854) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 936836692550746120) (lf 15101305045) (lf 15101305045)) (lf 115457101795695841518534718))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 12885426204) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 950356287525617672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 114358605185036) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946263563) (lf 3441021) (lf 1946263563) (lf 1946263563)) (node (lf 1062946280693858444) (lf 8264961087021922041886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223437) (lf 122606553661476) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485263) (lf 855775199403425830) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810731505810817156) (lf 17046683715) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 810742496027377708) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 127557509644344) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 96768432144426) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282383) (lf 864774696439644184) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956087) (lf 136352327729216) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890896033) (lf 96766150443016) (lf 123709890896033) (lf 123709890896033)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 927851479636181020) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 116009215295500) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 91268994875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301854223) (lf 100066497314844) (lf 5301854223) (lf 5301854223)) (node (lf 4228177935) (lf 8265006123018195828766) (lf 4228177935) (lf 4228177935)) (node (lf 696403) (lf 1044951123033391140) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 114359947362360) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282175639) (lf 954846689523630104) (lf 12282175639) (lf 12282175639)) (node (lf 65424767508531) (lf 139649520484396) (lf 65424767508531) (lf 65424767508531)) (node (lf 761883) (lf 1071979320820219984) (lf 761883) (lf 761883)) (node (lf 66528440295481) (lf 114361021104176) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 303139) (lf 819741997224149020) (lf 303139) (lf 303139)) (node (lf 1144019871287656606) (lf 131955623329876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892547) (lf 134149546344456) (lf 1892547) (lf 1892547)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 1117009263874179100) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 14966423564) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 130851414065166) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219407) (lf 107212987531294) (lf 5436219407) (lf 5436219407)) (node (lf 7583703085) (lf 8264961092519480180776) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406036) (lf 1062965521677123622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 747687701855387684) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520954929301) (lf 7084306412609045069848) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953558581) (lf 7379562419573154644020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 16376291444) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 8560226103384309628990) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 92364077334556) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 1008911876090331200) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1062937482385784844) (lf 15638241445) (lf 15638241445)) (lf 3424553)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1080962874132037660) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 9150666047623862812768) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 8707655913298387664908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294652502148) (lf 3375481) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577771) (lf 94568603549726) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 950349691261059092) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307833233580) (lf 114359142055956) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 15944596496389) (lf 13825761358) (lf 15944596496389) (lf 15944596496389)) (node (lf 1089971177462849698) (lf 9371846801737359360040) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023647) (lf 1098994319367241776) (lf 2023647) (lf 2023647)) (node (lf 134706483601589) (lf 129753378816036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164980977407000588) (lf 8264961083723387158552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94300641436780481776877608) (lf 9150449851752004452406) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778271) (lf 6493992579054663139336) (lf 778271) (lf 778271)) (lf 1148555360443547838))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 14227767324) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 950367282642059272) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 129751768203276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 7449485355) (lf 109961766567966) (lf 7449485355) (lf 7449485355)) (node (lf 7583965257) (lf 14161281080) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374734) (lf 792727003643379754) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087250813060) (lf 1008911880586788928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 7379517379178834346028) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 134154579509304) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 8707800044979138199594) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843104910) (lf 9150449835259330035736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 131954818023496) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764448) (lf 7231979435594699227144) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490065))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 1117002666804314140) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053955576127045770) (lf 1004399483322499084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579047833768) (lf 7674638246268285353998) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955783) (lf 548892) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567661961230) (lf 1080950779504328734) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1990867) (lf 14161313828) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 1310776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 1143997876691763224) (lf 12282224791) (lf 12282224791)) (node (lf 93696104703966975552176150) (lf 1144008871808434220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007691) (lf 1071984268823871592) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466033208) (lf 129754184122416) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351843) (lf 86866519113756) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 136354475212896) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 6272532573176966791180) (lf 1990851) (lf 1990851)) (lf 3359007))) (node (node (node (lf 1677795333) (lf 3309929) (lf 1677795333) (lf 1677795333)) (node (lf 26941055131661) (lf 1144037459110920220) (lf 26941055131661) (lf 26941055131661)) (node (lf 100948774286038799349235726) (lf 1004393985898496014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194667) (lf 1098966279941685268) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436219401) (lf 11543085091) (lf 5436219401) (lf 5436219401)) (node (lf 7583834161) (lf 109962437656616) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 14966636582) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 6494019616045590200356) (lf 16577896691) (lf 16577896691))) (node (node (lf 720660063086346376) (lf 9150341748868272947224) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953558569) (lf 8855301945472603127860) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 6124949611188743929864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 114362363281476) (lf 17114816755) (lf 17114816755))) (node (node (lf 125906229502117) (lf 1080956277062172700) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7822347334334842257472) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8560027917512914272268) (lf 16443547845) (lf 16443547845)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 864791188308672540) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 116010288668720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 9395699724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 8855211861385427648542) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 950357387842568212) (lf 5436465225) (lf 5436465225)) (node (lf 8523751535) (lf 801730904363253796) (lf 8523751535) (lf 8523751535))) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639475) (lf 9371900844932887904296) (lf 3825639475) (lf 3825639475)) (node (lf 2023575) (lf 950367285460631602) (lf 2023575) (lf 2023575)) (node (lf 134705544077493) (lf 96768163708966) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399830) (lf 10201169944) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532509) (lf 9371954895824997842998) (lf 532509) (lf 532509)) (node (lf 1826975) (lf 6494001586253917896712) (lf 1826975) (lf 1826975)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 17046683676) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 1071972718918615048) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 747685508603494414) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9463480452) (lf 3506559) (lf 9463480452) (lf 9463480452)) (node (lf 7449600049) (lf 123155906297886) (lf 7449600049) (lf 7449600049)) (node (lf 132506252353743) (lf 130856850292846) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 96767761121328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910023) (lf 774702701744455704) (lf 1677910023) (lf 1677910023)) (node (lf 99517749035156) (lf 105564659515436) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101272265) (lf 1071979319612260414) (lf 15101272265) (lf 15101272265)) (node (lf 16712130743) (lf 801737494453698608) (lf 16712130743) (lf 16712130743))) (node (node (lf 123705863954585) (lf 8855446045267516456984) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691372703) (lf 15033172044) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 8560172030501967134728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 1044928033423917192) (lf 131948912148508) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 950373879980359692) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 1098956382189060110) (lf 7449960523) (lf 7449960523))) (node (node (lf 113260302033034) (lf 123156241842204) (lf 113260302033034) (lf 113260302033034)) (node (lf 7583703085) (lf 9150593953745941037086) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 1004399485067329574) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856721) (lf 1062963872007028816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 86871619387416) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505322675) (lf 109963242962996) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827037) (lf 15571083368) (lf 1827037) (lf 1827037)) (node (lf 136905641238745) (lf 12751192120) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 1080950779503951900) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 139654620758136) (lf 12953567408) (lf 12953567408)) (node (lf 7047258181) (lf 8559928838321111941132) (lf 7047258181) (lf 7047258181)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 6641584558137745408030) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967755) (lf 950357387439915022) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194637) (lf 90169885884436) (lf 7584194637) (lf 7584194637))) (node (node (lf 1225023082331226124) (lf 13087703092) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 132504104607913) (lf 123156577386536) (lf 132504104607913) (lf 132504104607913)) (node (lf 778263) (lf 14161362986) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 8560081973902582349860) (lf 16846315699) (lf 16846315699))) (node (node (lf 972865490711134344) (lf 94568200896536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 66524279136297) (lf 109963377180726) (lf 66524279136297) (lf 66524279136297)) (node (lf 794717) (lf 7231754255613330292744) (lf 794717) (lf 794717)) (node (lf 1007725) (lf 129756331606096) (lf 1007725) (lf 1007725))) (node (node (lf 8412526040113556504708) (lf 11543085084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9371873836529263165504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 7010510422517748121612) (lf 7449944167) (lf 7449944167)) (lf 3227955)))) (node (node (node (node (lf 1335435) (lf 3375433) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 954863182198259740) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 950340894362599432) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8707745985290935238668) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 7084360459103108497438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 1062965520469164052) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 11007164452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852171315) (lf 9372062974519473537064) (lf 7852171315) (lf 7852171315)) (node (lf 8120901717) (lf 1098994319501459506) (lf 8120901717) (lf 8120901717)) (node (lf 9150688575524852891828) (lf 104464745218086) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88521357615247) (lf 131951596797976) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423172670111186972) (lf 113262583201856) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1585320401457348696) (lf 7231889363602151653384) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1080969471201902620) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 14966390792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1071944681774759950) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 7449436199) (lf 7379562407478526738462) (lf 7449436199) (lf 7449436199)) (node (lf 131956429430990) (lf 950356289404665892) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 11812470832) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691241495) (lf 864774695634042904) (lf 3691241495) (lf 3691241495)) (node (lf 134152566636692) (lf 116559775957036) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564270233) (lf 1062965523690389572) (lf 14564270233) (lf 14564270233)) (node (lf 17114783927) (lf 1098975073886732336) (lf 17114783927) (lf 17114783927))) (node (node (lf 123156108132504) (lf 9372062965723380514840) (lf 123156108132504) (lf 123156108132504)) (node (lf 105565935550622) (lf 116562057658446) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876163) (lf 114358336749576) (lf 1876163) (lf 1876163)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 10994736873683535806474) (lf 1008919572671741980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 1071979316256817164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 107761669537806) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288457229) (lf 10603487262) (lf 3288457229) (lf 3288457229)) (node (lf 532529) (lf 9150395800859894513704) (lf 532529) (lf 532529)) (node (lf 102762974726248130400632852) (lf 1004407181648838694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 15839002732) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573011789929414664) (lf 9150296712871999160344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 123157382692916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 15839420524) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 15972810808) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 819747494782369820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953452704) (lf 8855337980866691924032) (lf 12953452704) (lf 12953452704)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549)) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315267629) (lf 756691603917439006) (lf 7315267629) (lf 7315267629)) (node (lf 131405532684431) (lf 1044951121556996110) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315497005) (lf 8707655917696434176020) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 864791194952532022) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685160) (lf 7379562412976084877352) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038938879508502) (lf 122607358115888) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131109) (lf 936838887815708708) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080595987) (lf 9371720692151699734552) (lf 2080595987) (lf 2080595987)) (node (lf 31339638497305) (lf 123157516910646) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902529118)) (node (node (lf 88859811120682653817520134) (lf 1144008871808172060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 9371900858127027437632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 6494019602851450667020) (lf 16577798375) (lf 16577798375)) (lf 3178809))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 98961147199516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 1144037459110920268) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 7231916387398939181068) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 3539313) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234829) (lf 9371702681051725103134) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092016033906830) (lf 14161133582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 9932570644) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617462112403) (lf 9150449844055423057960) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728711) (lf 1062965522348212272) (lf 1728711) (lf 1728711)) (node (lf 7852433461) (lf 114360215797796) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946378261) (lf 7084369463003828371480) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023577) (lf 7600923349557583544374) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1098966279136378888) (lf 794719) (lf 794719)) (lf 140204578824383))) (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 13422362652) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 1004399483054063624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 8707908114877520871436) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946263557) (lf 3473789) (lf 1946263557) (lf 1946263557)) (node (lf 3288686631) (lf 9150404802561591132190) (lf 3288686631) (lf 3288686631)) (node (lf 7583965261) (lf 122606687879206) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452495) (lf 1044926383753330726) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 17047249022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557072917) (lf 7600869300864496861228) (lf 3557072917) (lf 3557072917)) (node (lf 8120901705) (lf 127558314950712) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 11408965674) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 7600923333064909127704) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 139650862661696) (lf 4362592287) (lf 4362592287)) (node (lf 123709622460577) (lf 97865662087176) (lf 123709622460577) (lf 123709622460577)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 954873077803057180) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181279307) (lf 950350790235832332) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063144) (lf 7010528438015769264142) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 647183) (lf 107214597963804) (lf 647183) (lf 647183)) (node (lf 7449600039) (lf 8855301933377975222302) (lf 7449600039) (lf 7449600039)) (node (lf 942163) (lf 1044957720103157796) (lf 942163) (lf 942163)) (node (lf 13577312604388730732592) (lf 127554087092280) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546515) (lf 1008889885857382424) (lf 10671546515) (lf 10671546515)) (node (lf 93694038668630720082395158) (lf 8855337969871575646252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 14161674320) (lf 778315) (lf 778315)) (node (lf 66528306077753) (lf 9003056039848619868208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 10603446300) (lf 319523) (lf 319523)) (node (lf 139650796011678) (lf 136353669906516) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990891) (lf 720654015100207116) (lf 1990891) (lf 1990891)) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 128654337392778) (lf 1144030862041055260) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028331806791) (lf 950340894765252622) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 738678309751390228) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288440841) (lf 13087604776) (lf 3288440841) (lf 3288440841)) (node (lf 4362477609) (lf 9150404808059149271080) (lf 4362477609) (lf 4362477609)) (node (lf 9002984002601856041108) (lf 1071979318001647654) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 7674593222366639472676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88520954929289) (lf 756688305382555672) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772813353) (lf 864790089602433076) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 16376389748) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 114361960628286) (lf 1007731) (lf 1007731))) (node (node (lf 99517145063557) (lf 927833887449874460) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 1080969471202000960) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 10738565132) (lf 16443613413) (lf 16443613413)) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 1116991671687872540) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 9372026976508780085344) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 9002803818478277361676) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 7379472335485979164702) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 950350790772703252) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957302001836) (lf 9003056024455457079316) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 29139004497941) (lf 13826023502) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089970077883973778) (lf 1080956277062467624) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1826967) (lf 11811840048) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 134151425392676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 94300641436780481776877592) (lf 9371810780636921724982) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1843423) (lf 7231862342004387381256) (lf 1843423) (lf 1843423)) (lf 1148555359906676926))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 15033171996) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 1044951121154342920) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915945) (lf 130851279847436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288653839) (lf 10603823134) (lf 3288653839) (lf 3288653839)) (node (lf 7584096337) (lf 14966587448) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788341966) (lf 1071950180540858410) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 819749695282135084) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368585) (lf 1728568) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 114360618450986) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843072142) (lf 9371810764144247308312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 136352864600136) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714698912) (lf 8560145008904202862600) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 792726454291169416) (lf 1144024264971190300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551710789) (lf 950357387305697292) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052578913616040) (lf 96766553096206) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 86871016292486) (lf 1597468) (lf 86871016292486) (lf 86871016292486)) (node (lf 11142328850567661928462) (lf 8855364983772758523934) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1728659) (lf 14966620196) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 12751994942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 6198817661073102192664) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 8265096202707324796972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 614427) (lf 1071984269629177960) (lf 614427) (lf 614427)) (node (lf 13872496543862660726840) (lf 130853695766576) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368227) (lf 927828389891653660) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 139653010145376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 6493893502061884063756) (lf 1990819) (lf 1990819)) (lf 3408159))) (node (node (node (lf 2751668233) (lf 3342697) (lf 2751668233) (lf 2751668233)) (node (lf 3020251173) (lf 1117024657037197340) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 1004396184921784334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722712141) (lf 10738630676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1225005487863463944) (lf 12080021539) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 106114751766697) (lf 11274911784) (lf 106114751766697) (lf 106114751766697)) (node (lf 729111) (lf 1004399485335765034) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 8707628904894762926116) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969714099905612644488) (lf 9371702677753190219800) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558553) (lf 9150449850652492824628) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 6272523563778688778248) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 129755526299716) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412526040113757855906) (lf 1116985074618007580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734143692805) (lf 8265069192104676802624) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 900819985864507420) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646665) (lf 950336496316022792) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 7674701295563557027852) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 9150359766565317345310) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 116008409301012) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 90170691354660) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 15033720928) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 8855446054063609479208) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002143725928598) (lf 1044951123972915250) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 855775192826708006) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960982613777399822) (lf 113259898847256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 434221) (lf 9372062982216054931510) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 747672308692598792) (lf 1843297) (lf 1843297)) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9463472261) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 900825483422728220) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443769540) (lf 1071979315988381704) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 792721504877281294) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11543879818) (lf 3539327) (lf 11543879818) (lf 11543879818)) (node (lf 7449485327) (lf 131951999451166) (lf 7449485327) (lf 7449485327)) (node (lf 132506252353737) (lf 1728672) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 936845490254381104) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 810731499300290584) (lf 3691192343) (lf 3691192343)) (node (lf 134152566751396) (lf 109962706092076) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711950553) (lf 14161526846) (lf 16711950553) (lf 16711950553)) (node (lf 17114783987) (lf 855780690384846896) (lf 17114783987) (lf 17114783987))) (node (node (lf 123708011454623) (lf 9150593950447406153752) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 16107044940) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581)) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881915957384) (lf 136347495530524) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162573) (lf 1044951121422778380) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 9529917454) (lf 16040960235) (lf 16040960235))) (node (node (lf 113260302033030) (lf 123158389325852) (lf 113260302033030) (lf 113260302033030)) (node (lf 4362477609) (lf 9371954882630858309662) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 950357389050527782) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 1098992669026058320) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31337759301641) (lf 7084261376612771282968) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642742935) (lf 12080218164) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 1071986467847127148) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 13959299128) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88253503491431971867082756) (lf 1116979577059786780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953567392) (lf 900825483691229248) (lf 12953567392) (lf 12953567392)) (node (lf 7047258149) (lf 8781289767206029213708) (lf 7047258149) (lf 7047258149)) (lf 3522847))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288703013) (lf 6715371534432717832222) (lf 3288703013) (lf 3288703013)) (node (lf 131405666967751) (lf 116008006647822) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 6567833605142233874452) (lf 7584194605) (lf 7584194605))) (node (node (lf 1225023082331226120) (lf 12214255651) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105564995944616) (lf 131952670539816) (lf 105564995944616) (lf 105564995944616)) (node (lf 974919) (lf 14966669354) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 8707655926492527198244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711117960) (lf 7822194189957278826520) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524279136281) (lf 12214435894) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 8559919828922833928200) (lf 6510321693) (lf 6510321693)) (node (lf 958573) (lf 134154378182736) (lf 958573) (lf 958573))) (node (node (lf 1368103) (lf 94563100622876) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 7674593209172499939340) (lf 7047274567) (lf 7047274567)) (lf 3359031)))) (node (node (node (node (lf 1597579) (lf 3408201) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 1008906378532012060) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 122606285029384) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 107761535320076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 100066161770526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 1071972719723921428) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 765703206855852070) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 16643981347) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639461) (lf 6715425585324827770924) (lf 3825639461) (lf 3825639461)) (node (lf 5973385241) (lf 14161428530) (lf 5973385241) (lf 5973385241)) (node (lf 1103514964915290292) (lf 8560226090190170095654) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014166282395) (lf 136349643374616) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 93467615510536) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 1116998268757737500) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 950337596096102412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 10738581518) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 122891) (lf 864780748853870616) (lf 122891) (lf 122891)) (node (lf 4228210703) (lf 864777994974527518) (lf 4228210703) (lf 4228210703)) (node (lf 1080987069898670280) (lf 1004399484933111844) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510992464) (lf 97867272749106) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893331) (lf 900803493189877784) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 1098994320709419076) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 11811618864) (lf 16577781943) (lf 16577781943))) (node (node (lf 1008911880453079192) (lf 756691601501437980) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139650863194294) (lf 123159127523406) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131)) (lf 3473689))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 94569476931722) (lf 1117005965339246620) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827885064449117683724) (lf 1098994316951322636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 114358739402766) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435940877) (lf 10603749406) (lf 5435940877) (lf 5435940877)) (node (lf 7583834161) (lf 9371756729744811786280) (lf 7583834161) (lf 7583834161)) (node (lf 134704470204565) (lf 950367284655325222) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 15973220462) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560988180) (lf 9371657641756916432920) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986125593821334) (lf 131953475846196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 15839518828) (lf 2056415) (lf 2056415)) (node (lf 136905708339416) (lf 16375513144) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88255274414894044026257412) (lf 11274616860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 9150485886046581620800) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 792721504743063564) (lf 15906709733) (lf 15906709733)) (lf 3326245))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 7600815249972386922526) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 1062965520066510862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 96766955749396) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422724115) (lf 12885426211) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 864783492532666408) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 1004407182319927344) (lf 1777875) (lf 1777875)) (node (lf 8121131093) (lf 1044925280483213348) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595979) (lf 98966247473176) (lf 2080595979) (lf 2080595979)) (node (lf 66524279119913) (lf 131953610063926) (lf 66524279119913) (lf 66524279119913)) (node (lf 761933) (lf 81372987424776) (lf 761933) (lf 761933)) (lf 14093884496544902398014)) (node (node (lf 100616656707719) (lf 819754091852234780) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026930679425286276) (lf 9371954901322555981888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 7674611223571009454092) (lf 15638257863) (lf 15638257863)) (lf 3211577))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 927840484519739420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 8265096221399022469198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 7674638245168773726220) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812293645844612) (lf 3391859) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390292645) (lf 6641602572536254922782) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 14966439950) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 9002866873271107174420) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 133602945179827) (lf 9371810772940340330536) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023635) (lf 1071972721602969648) (lf 2023635) (lf 2023635)) (node (lf 136905641320661) (lf 8707908128071660404772) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378253) (lf 7379517368183718068248) (lf 1946378253) (lf 1946378253)) (node (lf 66524279021593) (lf 7822284278442500816950) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 10738532360) (lf 778319) (lf 778319)) (lf 140204310388927))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 622620) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 116007603994632) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3020136461) (lf 3506557) (lf 3020136461) (lf 3020136461)) (node (lf 4228259883) (lf 9371765731446508404766) (lf 4228259883) (lf 4228259883)) (node (lf 62128917192777) (lf 116010289201200) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 1071947981517602854) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954862087250813074) (lf 105564055633984) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7852171301) (lf 9371756731943835041836) (lf 7852171301) (lf 7852171301)) (node (lf 5973286937) (lf 129756532932664) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 8781505956480817807402) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191075032088930599054) (lf 7822284261949826400280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 116561655005256) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764496) (lf 1044909887320424456) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440913))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 1008916274136809500) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 1004393985764278284) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 7674611224670521081870) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301854223) (lf 286748) (lf 5301854223) (lf 5301854223)) (node (lf 7449403407) (lf 9150449838557864919070) (lf 7449403407) (lf 7449403407)) (node (lf 1745107) (lf 1062965521542905892) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 130852622024760) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 1080947480969052184) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 9150485875051465343020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 1062977069569114216) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 127555160834096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 352291) (lf 864777994168942620) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 139652204838996) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 6051171644292049518604) (lf 1925315) (lf 1925315)) (lf 3440925))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 1080987063388209180) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 116009215311886) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 801728704534691860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435924489) (lf 1144006672784883747) (lf 5435924489) (lf 5435924489)) (node (lf 62126769446953) (lf 9371765736944066543656) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 1098994318696153126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332403) (lf 8560036937906308562980) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520954912905) (lf 8264898033328603856920) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813337) (lf 7600923348458071916596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 5239505895649074839560) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 127556100358206) (lf 1007723) (lf 1007723))) (node (node (lf 125906229469349) (lf 954855485616750620) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1116998268757835840) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 6272631652368769122316) (lf 15906676933) (lf 15906676933)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 1144013269854748700) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 9372063005305799114848) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 96766418878476) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 774706002426953758) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465229) (lf 950356288330924052) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 134150351650836) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 14227767331) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089971177395601554) (lf 1144006672785178664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 14161412144) (lf 2023623) (lf 2023623)) (node (lf 136905641205941) (lf 792724797640802342) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 34636696870935) (lf 105563317338136) (lf 34636696870935) (lf 34636696870935)) (node (lf 532533) (lf 1116992771199696950) (lf 532533) (lf 532533)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (lf 1148553160883421374))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 16107044892) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 1044957718224109576) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 134149814779916) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136196747268) (lf 3441023) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449485351) (lf 113260301500446) (lf 7449485351) (lf 7449485351)) (node (lf 123709085573321) (lf 116011228725310) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144045712696983758) (lf 11409817642) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677910035) (lf 711652306021744664) (lf 1677910035) (lf 1677910035)) (node (lf 134702322573461) (lf 9150404810258172526636) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885013) (lf 1826872) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 8707908131370195288106) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140077751713934) (lf 8265096191712208519192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 139651399532616) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976446263456) (lf 104462731952136) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3440987) (lf 4764803079) (lf 4764803079)) (node (lf 1044931881915957412) (lf 113254932774940) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 116007872430092) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 7010564466812788293646) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 105564055535644) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 9150512888952648220702) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1004396186532397094) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 936856485370658884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715326495144419672198) (lf 6346391613663047041048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 100067638165556) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 1099005866588143720) (lf 1007643) (lf 1007643)) (node (lf 13872496542763149099064) (lf 11945836594) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400995) (lf 954849988058529820) (lf 1400995) (lf 1400995)) (node (lf 106115691323553) (lf 136355548954736) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 7010402336126691033100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927))) (node (node (node (lf 4899151881) (lf 3178861) (lf 4899151881) (lf 4899151881)) (node (lf 3020251149) (lf 1144046255204073500) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 950356287928270862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194661) (lf 738671706507608084) (lf 7584194661) (lf 7584194661))) (node (node (lf 1225023080049508360) (lf 12080930868) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 132503030833321) (lf 113260972589096) (lf 132503030833321) (lf 132503030833321)) (node (lf 680007) (lf 1004407181917274154) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 93469494558756) (lf 16443662515) (lf 16443662515))) (node (node (lf 972865490711134356) (lf 6641602569237720039448) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524816023607) (lf 9371810779537410097204) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321749) (lf 6493884492663606050824) (lf 6510321749) (lf 6510321749)) (node (lf 139654823035114) (lf 134153572876356) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 8412490009117514285188) (lf 1144006672784883740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 8855365002464456196160) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845)) (lf 3522863)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 100060658843676) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 1004379691844468744) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8781505939988143390732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 9371720695450234617886) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223439) (lf 950367283447365652) (lf 6510223439) (lf 6510223439)) (node (lf 8523735119) (lf 1044925284241702948) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187621) (lf 9371954888128416448552) (lf 3557187621) (lf 3557187621)) (node (lf 6510288981) (lf 1062965522482430002) (lf 6510288981) (lf 6510288981)) (node (lf 1117027414004498612) (lf 1044926379994841126) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10551960982613777367054) (lf 116558433779736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 434205) (lf 109964048269376) (lf 434205) (lf 434205)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 89464347826477860678582280) (lf 105558217064476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7969930299079227113608) (lf 1098994316682887176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 855771899660582926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 94567463469188) (lf 107212584484888) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228210727) (lf 136350046027806) (lf 4228210727) (lf 4228210727)) (node (lf 1080987069898670280) (lf 1826976) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 1071953479075741744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563219) (lf 819738698689249304) (lf 2080563219) (lf 2080563219)) (node (lf 134152566751380) (lf 11543347244) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272217) (lf 14966833214) (lf 15101272217) (lf 15101272217)) (node (lf 16577880247) (lf 1044931877552980016) (lf 16577880247) (lf 16577880247))) (node (node (lf 123708011454617) (lf 9371954879332323426328) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117023) (lf 16643981388) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915941000) (lf 139646433067036) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928551661581) (lf 1062965519932293132) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 7674701296663068655630) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394254614662) (lf 774708756708950046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401449) (lf 94569274638376) (lf 401449) (lf 401449)) (node (lf 102762974726248130400632900) (lf 116009617260582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 13959954512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759285257) (lf 8264852997332330070040) (lf 31337759285257) (lf 31337759285257)) (node (lf 855784546461073558) (lf 113261777895476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 1071986468652433516) (lf 1810635) (lf 1810635)) (node (lf 136905708437736) (lf 1099005860212703288) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414894044227608610) (lf 1144001175226662940) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624206496) (lf 7600959383852160712768) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637)) (lf 3178789))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 92369580261406) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 122605076414478) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 792714902036152340) (lf 7315693645) (lf 7315693645))) (node (node (lf 1225023082331209736) (lf 12215148598) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 131953275011240) (lf 136350717116456) (lf 131953275011240) (lf 131953275011240)) (node (lf 581655) (lf 950357389721616432) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 96768029491236) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 8264916047727113371672) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 113261912113206) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 76974940848136) (lf 6241820749) (lf 6241820749)) (node (lf 1711434936395595868) (lf 129757942218856) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3691323431) (lf 954857684640038940) (lf 3691323431) (lf 3691323431)) (node (lf 117111478853765) (lf 8855392024062220468288) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1116992771199516700) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 1004392885984198664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 8707800028486463782924) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907596) (lf 7084369466302363254814) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436448841) (lf 1098994317488193556) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058063) (lf 792724804620124198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136316053) (lf 16644595832) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639445) (lf 98967589650476) (lf 3825639445) (lf 3825639445)) (node (lf 6510288969) (lf 116011630624824) (lf 6510288969) (lf 6510288969)) (node (lf 1117027413064843444) (lf 792726996664057898) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88521357582479) (lf 139648178307096) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592311) (lf 123158187999296) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 792708304966385672) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 1144019866924613660) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 1004380791624548364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 90169483231246) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 122887) (lf 89620801110044) (lf 122887) (lf 122887)) (node (lf 7449600043) (lf 7600923336363444011038) (lf 7449600043) (lf 7449600043)) (node (lf 131956429430984) (lf 116009483042852) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577312605488510992432) (lf 1098976176351641650) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671562903) (lf 83567984214040) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930803) (lf 131952938975276) (lf 34638441930803) (lf 34638441930803)) (node (lf 761931) (lf 14161576004) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 104465416306736) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 123158188531870) (lf 774706000279355420) (lf 123158188531870) (lf 123158188531870)) (node (lf 1144019871287656606) (lf 136353267253326) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 128654404575394) (lf 1144027563506122780) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344827939109294114947084) (lf 9395920908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 127552879132686) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457225) (lf 13087522846) (lf 3288457225) (lf 3288457225)) (node (lf 925745) (lf 100066832859176) (lf 925745) (lf 925745)) (node (lf 9003002018649834406084) (lf 950373881725190182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8892402629997261095088) (lf 16375873652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560988168) (lf 6715371531134182948888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974220062870) (lf 136351522422836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 15973638254) (lf 1728715) (lf 1728715)) (node (lf 136905574121688) (lf 7674728344649111994430) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 99517413531813) (lf 864783491727163420) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9371846814931498893376) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 882793497290637324) (lf 16443580645) (lf 16443580645)) (lf 3162407))) (node (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020201997) (lf 8264898036627138740254) (lf 3020201997) (lf 3020201997)) (node (lf 8191291231262545068174) (lf 1071972719321268238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 97866467393556) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 11289650596080848748562) (lf 7822284270745919422504) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1777863) (lf 950367285326413872) (lf 1777863) (lf 1777863)) (node (lf 8121131061) (lf 1098968476816965668) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671579283) (lf 7084360455804573614104) (lf 10671579283) (lf 10671579283)) (node (lf 66524279119897) (lf 136351656640566) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 792721504474628104) (lf 6241755165) (lf 6241755165)) (lf 14093884496544365527102)) (node (node (lf 127005875314855) (lf 12080021532) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 9150666030031676768320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 8560054939110678544396) (lf 15638257831) (lf 15638257831)) (lf 3277117))))) (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 954862082686615580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 9150593983432754987092) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 8560081960708442816524) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812294652502150) (lf 3252619) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318390292621) (lf 6715389548831227346974) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 116009215361044) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957302050988) (lf 7674728321559367811092) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 46731190509587) (lf 1597516) (lf 46731190509587) (lf 46731190509587)) (node (lf 819754100241744018) (lf 9150485872852442087464) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728663) (lf 1071979318672736304) (lf 1728663) (lf 1728663)) (node (lf 136905641320629) (lf 127554355527716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946329101) (lf 819738700165857304) (lf 1946329101) (lf 1946329101)) (node (lf 94298575369917379513745432) (lf 8265006136212335362102) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1040479) (lf 6125057697579801018376) (lf 1040479) (lf 1040479)) (lf 1148555360443678942))) (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 13825064988) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 122604673761288) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 9003074034455920082956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167620109) (lf 3359103) (lf 5167620109) (lf 5167620109)) (node (lf 3288686607) (lf 105563719991326) (lf 3288686607) (lf 3288686607)) (node (lf 6510223433) (lf 122607358967856) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796814) (lf 11141382182) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087049461892) (lf 927847087293972544) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852171285) (lf 100067101294636) (lf 7852171285) (lf 7852171285)) (node (lf 8120901657) (lf 130856044576824) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 104465013653546) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843104918) (lf 8265006119719660945432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 123158724870216) (lf 69823350956063) (lf 69823350956063)) (node (lf 8302034753247350751392) (lf 9127264264) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1080973869248479260) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 950356287794053132) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 792711603501269006) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124955787) (lf 1335324) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449600015) (lf 9371810767442782191646) (lf 7449600015) (lf 7449600015)) (node (lf 1728707) (lf 1071972720797663268) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 134151156957240) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 1116976278524887064) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855638) (lf 9371846803936382615596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679963) (lf 1062977070374420584) (lf 679963) (lf 679963)) (node (lf 13872496543863466164280) (lf 9003074054247129382960) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 417827) (lf 900806791724777500) (lf 417827) (lf 417827)) (node (lf 4362592313) (lf 131956428636256) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 6124958620587021942796) (lf 1925283) (lf 1925283)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 1117015860944044060) (lf 3288703019) (lf 3288703019)) (node (lf 100949364644900102929465414) (lf 950349690858405902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 87970862792724) (lf 1941613) (lf 1941613))) (node (node (lf 5436219405) (lf 1144006672785104936) (lf 5436219405) (lf 5436219405)) (node (lf 7583703081) (lf 105564391079976) (lf 7583703081) (lf 7583703081)) (node (lf 729159) (lf 14161330214) (lf 729159) (lf 729159)) (node (lf 111830139851395719213236274) (lf 91270471270436) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307817394313) (lf 8855193843688383250456) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279136309) (lf 7822284277342989189172) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056347) (lf 720652915320127496) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 130854635290686) (lf 8523833459) (lf 8523833459))) (node (node (lf 99517413499013) (lf 1008898681950502940) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1144019866924712000) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 6493992581253686394892) (lf 15906676901) (lf 15906676901)) (lf 3244331)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 12214255644) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 116007872749580) (lf 13893165191) (lf 13893165191)) (node (lf 66527500754985) (lf 97865930522636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 7600833264370896437278) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 1004399483859370004) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 747687708834709540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 14228414548) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 8855392010868080934952) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 14966718512) (lf 1630359) (lf 1630359)) (node (lf 136905641074869) (lf 8560081975002093977638) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960965571011592206) (lf 109961363914776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532525) (lf 9150593966940080570422) (lf 532525) (lf 532525)) (node (lf 2089183) (lf 90169080578056) (lf 2089183) (lf 2089183)) (lf 9408965512754617893054))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 16643981340) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 1062965519663857672) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 81373390077966) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 94567463469188) (lf 3473791) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228259855) (lf 116558836432926) (lf 4228259855) (lf 4228259855)) (node (lf 132505178595529) (lf 116012436684880) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 801737501433020464) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 756688302966538264) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 9371765739143089799212) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368537) (lf 950373883335802942) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 129753781469226) (lf 16712130791) (lf 16712130791))) (node (node (lf 106113677910169) (lf 9150539907251877609496) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 14227767372) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187)) (lf 3227925))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 8560081976655523119240) (lf 123151745384476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 950367282910494732) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 855761998687174670) (lf 7315742763) (lf 7315742763))) (node (node (lf 113259295359110) (lf 10939367452) (lf 113259295359110) (lf 113259295359110)) (node (lf 401453) (lf 8855392005370522796062) (lf 401453) (lf 401453)) (node (lf 48933972254741) (lf 950356289538883622) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 13154648132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 6715326495137909162008) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 105565196386356) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608356753915930) (lf 15570985064) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554793) (lf 1098982770468175928) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 1008893184392282140) (lf 1466531) (lf 1466531)) (node (lf 106115624206496) (lf 139654083887216) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 7674485122781442850828) (lf 7315726437) (lf 7315726437)) (lf 3473695))) (node (node (node (lf 4899282953) (lf 3195245) (lf 4899282953) (lf 4899282953)) (node (lf 7315234859) (lf 1144050653250650140) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644899552838074382) (lf 1004399483456716814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722662989) (lf 9002749779680795328532) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10035389090457404407816) (lf 12080144436) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 132504104607917) (lf 116559507521576) (lf 132504104607917) (lf 132504104607917)) (node (lf 974931) (lf 1071979318270083114) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 792723698129174564) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 6715389545532692463640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772715033) (lf 105565330604086) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 630578718380752904) (lf 6510321741) (lf 6510321741)) (node (lf 1007733) (lf 127557308317776) (lf 1007733) (lf 1007733))) (node (node (lf 8412526037914533249156) (lf 810742494416699420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9150512907644345892928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 747674507715854348) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 927841584031383580) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 950337595827666952) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 104463000387596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965263) (lf 1044951121959649300) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 1098968479770247204) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 16107044899) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187605) (lf 9372026945722454507560) (lf 3557187605) (lf 3557187605)) (node (lf 5973385289) (lf 1071972721737187378) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004367540) (lf 11140530214) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 86441664369572064459407374) (lf 123155503644696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 368669) (lf 12885524544) (lf 368669) (lf 368669)) (node (lf 12986944728738600517712) (lf 91268592222216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 954868679756480540) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 14161084424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 936836692953399310) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11543879812) (lf 819738698689306648) (lf 11543879812) (lf 11543879812)) (node (lf 2886000655) (lf 139648580960286) (lf 2886000655) (lf 2886000655)) (node (lf 131955422773448) (lf 1004393987374891044) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695729) (lf 1098975076840013872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563207) (lf 10200776728) (lf 2080563207) (lf 2080563207)) (node (lf 1098977826827436180) (lf 113261241024556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 950373883738456132) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 1071953475719856176) (lf 17114783975) (lf 17114783975))) (node (node (lf 105563922088088) (lf 9372026936926361485336) (lf 105563922088088) (lf 105563922088088)) (node (lf 140200551833759) (lf 17046683724) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 954876376337989660) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1071972719187050508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 104463134605326) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739465) (lf 878296495940796446) (lf 1006739465) (lf 1006739465)) (node (lf 7583703081) (lf 98967321215016) (lf 7583703081) (lf 7583703081)) (node (lf 102762089264516544363790356) (lf 122606687027238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 15570567272) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330428896601853558792) (lf 8855148807692109463576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974220161190) (lf 116560312827956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 1099008065611399276) (lf 2056413) (lf 2056413)) (node (lf 136905708437720) (lf 15570108472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88255274378863047984037892) (lf 810740295393411100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624206496) (lf 7822320312737077985344) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693605) (lf 6493920523659648335884) (lf 7315693605) (lf 7315693605)) (lf 3260709))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288702989) (lf 7379454321087469649950) (lf 3288702989) (lf 3288702989)) (node (lf 131405666967695) (lf 1004407180038225934) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693613) (lf 8560081965106489327636) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 139649252048936) (lf 131954281685164) (lf 131954281685164)) (node (lf 974871) (lf 116010288349232) (lf 974871) (lf 974871)) (node (lf 8121131123) (lf 97867541135396) (lf 8121131123) (lf 8121131123))) (node (node (lf 2080612379) (lf 9150359763266782461976) (lf 2080612379) (lf 2080612379)) (node (lf 66524816023605) (lf 116560447045686) (lf 66524816023605) (lf 66524816023605)) (node (lf 761941) (lf 720654014831771656) (lf 761941) (lf 761941)) (node (lf 2089087) (lf 134155988795496) (lf 2089087) (lf 2089087))) (node (node (lf 6912663591) (lf 1080958476085461020) (lf 6912663591) (lf 6912663591)) (node (lf 1026937276696404162) (lf 9150539929242110165056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 91268860657676) (lf 16040927463) (lf 16040927463)) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 1144014369366392860) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135164195684672269221896) (lf 950350789967396872) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 9002947933666353479692) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 819741998700740638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 14161182740) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 91270202982438) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283269) (lf 17046683683) (lf 117110136283269) (lf 117110136283269)) (node (lf 7852204085) (lf 7379508371979579588652) (lf 7852204085) (lf 7852204085)) (node (lf 8120967257) (lf 116012436029496) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 8707655929791062081578) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282391) (lf 7379562404179991855128) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211743) (lf 131954281152576) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709890961569) (lf 8560081958509419560968) (lf 123709890961569) (lf 123709890961569)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 109956263641116) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 950340894631034892) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 7010510423617259749390) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 253967) (lf 107212987154460) (lf 253967) (lf 253967)) (node (lf 7449436175) (lf 7822284265248361283614) (lf 7449436175) (lf 7449436175)) (node (lf 1728595) (lf 122606552809508) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 11946688562) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893319) (lf 927825091356753944) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 136350985551916) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 1062965524495695952) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 8707746005082144538672) (lf 2039929) (lf 2039929))) (node (node (lf 123158188531864) (lf 810734797835190300) (lf 123158188531864) (lf 123158188531864)) (node (lf 139650863194270) (lf 123159530176596) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (lf 3522841))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 1053936882281627786) (lf 1080980466318344220) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 14161117196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 129751902421006) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940873) (lf 864780749256523806) (lf 5435940873) (lf 5435940873)) (node (lf 3288703017) (lf 7084369471799921393704) (lf 3288703017) (lf 3288703017)) (node (lf 8117540287063797563540) (lf 1044951123167608870) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919390896) (lf 6494001601647080685604) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10330573028832560971784) (lf 92369177608216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 15973736558) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8560172060188781084734) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 900812289282998300) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 927847081589702720) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 936836692819181580) (lf 15638241477) (lf 15638241477)) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 8855193846986918133790) (lf 7315234853) (lf 7315234853)) (node (lf 8781650092566125297806) (lf 1071979316391034894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 855765297222058004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (node (lf 11289920813158069854242) (lf 8265006128515753967656) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 2023641) (lf 950373882396278832) (lf 2023641) (lf 2023641)) (node (lf 66528305913909) (lf 11006312484) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671579275) (lf 9371756720948718764056) (lf 10671579275) (lf 10671579275)) (node (lf 35737953443865) (lf 139650191573046) (lf 35737953443865) (lf 35737953443865)) (node (lf 761885) (lf 87970057486344) (lf 761885) (lf 761885)) (lf 14093884494345342271550)) (node (node (lf 819747502366670982) (lf 864790088797028380) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1026937276495052932) (lf 9372062987713613070400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 8707628891700623392780) (lf 16577847527) (lf 16577847527)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p32677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8426085190df620ea87ed0bf0e893e367c68190a1f7050487cc52f02d943de26090f58df61362879c191207f40fc1e550f18b1643b2877c47701a143b629a85a8a0f715642a8907a9077136441d8841113e216c44588ab114a1d143bc86b10ee943ae7d6888aa1d313041f484d48fe722a43f950e791161d22872d07111112116454884509f1438e39987370b99438683b83caa1bf153483550dd8b1612cc29885a4a1b70c5474948079012201a86cc8af106721fc41950d78df6415a86ac06d02b9433e0bb8589219d434e086815aa1a3029c6f150a38b120eb485150cf8ae6166442888a90f9243361d48f7ea197147c2b98598a1931dec839859889c3047427050c78a4618543a550c58b0e0ebc83245958a3a12942ca50c38bfa1912860c095004132c63548cb0a17f13cc21050bd89ea056285dc06d02b142e62c883b12172014c0d550b98b220ec483e902f02fa0082851c76121463dfa85bc51d094e165a85ac57320d142ce34886c0a01b131480650b1a0d204bc42e81910fa720243e950af911e1fd2856c5730a4241a40ad90ab90aa42a644787b8a14f1c0c82b50a58e5e1cac2e650a382e641aa850c801100a22a442d87c910b206442a08598a07b40f4453509f8d3e11ea84ec58f076a069c2b38788a0ff41fc3e4509b8ed61da42e65099898a138284bceb51d520ae474e44dd898a137284ac85b10b10c1e080830681133e4c0ad4087810e0014044504f8c5a413a849c36b079542462c480bf0329423e34686c0a11b182c3ad508b90ce1882844c7070e1a1732843c2db079542163ad85dd0e35420e34b869b0b99420629d816ca0ab161c82a507f9152214283ec591076241ee0a481a6a0ab166442888a90f92229c82a50798a764132833c58b20cd415e28d84c120ad1fde40487f6a0ef216442d8804a0eb14dc31c875aa0b3416441d507390a241c645488a6a0df035c0c4506d8b0e1ca41d0877aa0d7161c39483ad0ef541a62908598a0cf14b42c085a8a0cb1a443be5063880e10ea44ec89f1139378605386711bc14186211905f9076206e44f881aa0a714ec829483d911e20f282ec4c10a2a136482dcfaf1f01416644f88aaa0af13640ad87b79076227c3db5055832213dc3bd5053835e04f40b650518bee1e1a7d1cfa31139413e396858f0c4617343b586970f0d41360a0816ca0971314385865d0b991f4642d87d0a0931cc43ab47c3913e1f0a823c5110ead411603380f2a0871d24820c85910b6224a81fc7c9207b22a4400503b828240e639c8358a06f163c39687888d17162c34550358e5a40ce38790318a5a1d5a817c17f034d075e01881d6a05b0e0c293815ca057111c7cc50298c0e181428950278cbe1a92812c7390f11408e01d80b4a043224c3dec85b0f79407e04980aea03b176c32142618cb2024c14782609fff17f47ff40b7813615a2059c0b3000e02da80dc5370a25406632c825ca01f073c80750178bd21c5280ac653053d404e2fe823f1fdd207e27e84ff103d1ff643a87fca02317dc352500f82020cb47ea500d8b021382805c731201314dc31f8758a00f026412f4813800a032a3eec84f10251f563ee87d4a00b0a1c13050038a56144a7dac5dd0c891d760218fb48eab1d5427f875ca003194c3414fff80ba081a7fec5c30d491e463c880029ff7068c065461d8d6a18727fcc6610ad13fde44388708fdf225c3f747bf82ba1e763ce87be87ff0f841ff4ff580c6144a7f9c5f70c893fc62fb86429fdf0174101487383fe080400785bd04c51f7e2d887df113221823ccc79910e51f7644b87dc9fdb072402285ed03dd3fae1f1805f08f218042084fe98d02195432b85689fcf052c1ae4fdd846e07247f381ed0b6616d47ee4fe7800a001c10185bd04bd3f9632c825e9fc703ec17e479f8fca1e7a7f0c3e1008a17b41fd4fdf87c201142f683fc8fcb225c3f24fdd8406003c12f4fdb910e203a7ecc1c9008a17b40f641db8bae00b40ed4fd78cc602741304fd58dda0c2a7e9c65f04bd1a2e2c085290b4d1a1e34385b50d153f463d080d391521f22068c0d1001e034a38cc6ed06561c627e5c3c71ec53db67e584191ed93f3e129824b0bc219027e6c6ed0bba1c4a7e5cda70e8637027e4c0990cb2098a7e3c6030ca61ab27e2c7210e963f0e1e58fc1911a223c401481f8b16168c3c3856308f5192e43f881e8c93192c2d986489f7f162c26285290a25363610b820b1b193ef62c585330b513e6e2c68f9a9f77197c3534fb99f1606b47dbc17f004110f6204840b040d10de21e84fd086d3ed61f084db0bd20ffa32ec65d0cb615a27d9c53902dd3ec629c81709f5f214c7d6c89f10753eae2bc84d71f5306247d3c83d111e1f127d2c5730312165c3e18fa3913e214a7d0c44108b120d60e481cb04a11e6e3cd88349f3f14c42c584ad1f3215542d24f9d823a05ba278c4f709e21dea7cdc40709013e66203858b095a11f2378c6f106153e5e6c88d9d0436367a355c65f04c51aa635585bd0d513e560ae8f938f9222a43da4f918e720efa7c7c53b02e13e363bd81738fa2216c458416982e614040b44f8b828605f40d64f898bba19027c3c50d09fe01fc21c4f858a4e0dcc3a44f83873e3dfa7c0c5830a2a15b42cc4f7f827206427bec583095614842ce4f7b8a42165204ac091012a15a27bcc03b0161) (ReplayFast.packedGroup 6 0x406602c8512a00b04142714fe38b0216927dcc14500413eae1b791069f4b1c148254f9d8b0a463a6c6c53b1ced22a62489112913f052485c48998b0642b244bc5832141223e2c88fb8911b13047d548878b063e92442c729224121fe2b6905c90eb12bc84f48738b0642da0ebc5d903ad21be2c190ca90d707344394863839a4062430c1cd2009217e10a8d8c90b7071c7f141db8382076a427c52f1f39064e2c481928b3b160c2ce42ff838e0bfa180c1c706010bf60e382fc84b3071412c43ef87b60fba1f8c3db07e107560e081d488d3161423444d98982136226ac4c109a9166e2c1859a8ef7161c3bd41978b12065a0c7c589031d06562c481948efb161c3be47798b0e1de23c0c5870f0111be2c2846e88db161423644678b0a119a235c58508d507660e081d883a707040e947a990b61ea2410c85b10411e4e44387928f5f221c3d748479132211a406c8991019213644c886e905321fc41447a790fe1e9a3f1c87f0fc513e644784f88fc3223c3f0484b911e2232373c89f0dcd1e5e44f8796904b227c41248179152205a3f4c8a90fd11ffe3ff886a902b1ffc40a4405909e10123d8c8750f6116c644b85b08f23225c3c846e7910a1b9a2d8c85f0b61212643185b0908f21842d8454f909a153a40bc8490a9d1e5e425854e89f3211c27c4405902e1012001c79700051e563ca80028f271e4c00151a18bea07e60e181f88b2b160c2ca519f827206462c48190a33b14842cbc5830b2d466e09e81a68eff161c3bf4f858e463e127c1c5891f0541462c79050a29714ec8a5502f8b2240ba183c1cf060d3ffe0e58ffea00f07348034fef83963fba7e4c1cd1f911c662f587189fab073c7ea443d839610f2378c1cf0de11aae0e686aa83e307240f841ef839207ba1fbc3e107ed0ff61f083fc8de7132437941038996040a0f5c1c903d507b60e481ec840b072c10242078396081a12dc1cd04b516ae2c585aa8b53162c2d445a78b16169a2d2c58b0b49080e0e582028403072c10041ff839607fa272c4c509c9137e26284de89c71314271444987ca11221fcc3e107f10fee1f083fa88fb163423e45ad8b1616b2208c3e30821098e0e6826284bb073412e425f839a097a23fc58d08fd11ee2c6847a8903163424044838b1a120a3c7c58f0f1d1e1e2c787868f17163c3c5430b839e0c2a186c1cf06190c260e78308a33305047c741ab8b2206aa0d2c5910349069e2c881a6835316440d447898b1e1e223c6c58f0f1909860e68260a027072c8094fd7839a3f5a7eec2851fb93e2e2c88f8aa32f182c3aa51958ed61da434d904f21121d520d6c5910359464e2048512a3230fa420f518f831e152c234518d8ce23b628c5c1331ef714842c1815d21563dea3dfc7bf10b9462629b91878c721d4a8c2d0e50e91460e2b887b8a0f70edc83d51818b7e190a8bfc1330695414639b9050a2fb0524289517b8b1a101c2895179875643228bbc4270a2545d61b7813320ad45ce2698d08a2e3162c29b84b30b5944462c1836f22213fde17386c0901f3fdc407516f82ee428a415c85b1055210642088a4a2db1bd43aa481b88063e8420f881b104945ae2f08644a0d305040b74e778e5a1d5c3ad8707209d216682f841c8f73160c834885910aa216c44788930f7239da85ac583216943d6293857f21e939de293838500e2186c73b47c991521f2486645998b0616628b4c1772199459e1b887230e9145960ae90210e95458e0d8816ca2c3222c3a250fb823a43ea8afc589025e06428aec4a50d81456e854815ca2b340f41e55157820a42628aac10502d92076447881c901342ac0ab47c790121f1a8a9c06b02ad45460c380ea9cef39dc0ae48a79152161c453877a8fe3221c3f8514fa0821d2a8a6c53b0ead41962c39064a0ab415427584e91f19452e398875aa22701bc889514986e2451e391874aa28b0b540fa8e9ca04b16441db9024903320b440c44d78982135a8a1c58b036e16a28a0c06f01e943ce2c490f29cef13dc3a547f58f9a223c3fa910e9c0f39dc0c38e06a227444c079913f903a223c3d2513d905a1e8287fc57d21fd44ee361888d111e21ea89cc1c9066544de3ad85fb0a2544d63968756a2530ccc8948334a26715cc0bb90b18b1242c27e9c1cd1fa544c62ed85cca25f04bc0ad512d80d60572595c0a716553dfe2c483ad1efd44ae260810509b144a602081eca19b1624866509f880e427a893c64b0f75210642d88408f5720243d55125a1521e92891c05f019d20b6454882ca23f00d40404fe58b0e1c8488f415f839a3f920abc15f09d6055a890c3ab221d43b62c581b121d9447e34886c10efe44768388876a23712542b98583088244543d087a7115221fc416885708d2139c2cb511989d613a41a551178982146408986ff0af2136288ac0a7091a03c2889c61b0a4601bc2018491084121f643f887ca08f14048235111826642b2169c2d3074a0f2a869c51b21a53e5e78782311f2d1fb640487eca2170e04885510f83ea0d2a886c4af1f35442e16983caa21322bc3f5c87f0fd5441e0998349043a0572270c4c509c13e362c38f8c86af149c1ab51058a4e15fc260810d0df61364881d0eb0e9143d6260810d21e9440630a8420a1ff029c0c450c98b0615c43b090c8907715dc41d435782b640843a4435586aa14441ab483b8ec2)) (q (ReplayFast.packedGroup 6 0x4d062d8880aa24313dc89047c98f92214299fd0f5167d4cf61b990e6a67705dc86680d310a242d299cc6d50b494cde1b29056a66b15542d2533386ca056a896c38522594cc637a884b1f094cbe86f8850a65b1b4c3aa532b825e4242994c03907fd49ae37e926aa64f17ac389532585e20f428dbd1b720823e02991c06f01e54c860958358a63f0b546d0531d90ba4c6e3d580f2a6330ebc8485317818611b298ac56d0b2d4c4e59984a716754c46069930f90a221ca986d07f1f014c2e0b9877e8c6b18d43aa50858e724c0c8429134a6130b74983c0bf01e545e63949178a60b01b41da87890ace06b405c80f3059a0f42981c731226a0ecc3ad87890f1a1c34980c5f721354bfe036861524514bf63c4878d226a1d6c3b5876925f717dc2ee85cca5f30ea484852f7a1361e1a97ac06b04694bce1d7915ea5e31c843a452ef8bc64bb632985cca5d741047c252e987523d42973c8490fba0fba972c06b25c60e1444987bd02b94b8e1c286170e994b8631f875aa5bf152c22e52dd8ec2448296dc18b03714b6606080eca4ef03040c751a580ce055493b91a4a5af215485488510fe604cc0ad815d020a019c19a825305f607cc1a44b4b8766426c3c4497584423cea4b9c97512e614845a549758a3614544ba52d580d64282969c6a30d421732968c3e90226223295fc7870f121a341cd92bf08d94b3e0bf80c703494b360bb8f7ea59705dc0c852c98822144a963c0c124254b1626a91ef08bd4b0e2ba8fa123de1352415c82b11614b0626a90eba1d61d126eec3e91bb94afe41b87d3032549f693e818ea57b4454359845ca57702fc0c952b98b7e1c5295bc5e907ed4ad631e84b308754ace05f8e4aa5631bac38a52af827e0212956c3670e914aae0a08170a553101c23d52a78a921172929c84b103a46ca22bc67124a6115a952d0950b354a8e34f8786a543110440b529f807e0fe294ec51102d94a6e29d92998c761d6a8f5c56d0a2a12641f491eaa3eb47d426c529780ba081a94ac61b22914a4e0618468a1fb01bc30d90fca5231cb43ad528f8e5a1e1a946c4fd0a1e05ba945c72923c94a2631a85cca41f2074425920ea50f14ec0b745ed8bda0ffa942c68d0f193f361988fcd06714a0e2888170a50320cc42b527f827a05c293ec4f508d149ee3058744a4f311b423584f50a96063a25cc407097149de1f384d6a15b14a4856527580ae0932939c531096616b2938c7c3031149be099837321a549b61db81a6a4d70df43a4526987ce1162933c5f70d4d41861f4857520c2135a932d10309b146ee03691ba908321043ba5263a46622ba930d05d04a9497e8548830a4bb14440d35219895e486292dc63b0ea9496620180c124ae20c28e0d1c109b1495e40e8420a17b108c21084d32179495622e92538a921dd2928c0bf01d9456e8ad8830a49f052439c83b706b1487e29286f509ca0f9c211921f083d49360fe873b0c11492e39c83b70f1d492605f818ea4731d843909238a48b19c4922524780220482922c0a71c51490e3c4878707361a340ca846b248320cc3e7512b8dea44aa91fc7610ef148f61be815b247713dc3a452398d1e1de23dbc7b702ad445e88b86ff22051bce39a83050de548de2a48778a1bf034c83890df1efd48d62e68867888a1a6423d484d909a219a919c83308d548c69088f68a45f1d84916c7210ef148ae05f83af032a05cc3bd5229a42e40848a35227806a020a912c0170241488e2df8712a443108c82fd05f09a9040e0a281029f3b02647e948318f9a20c47ce5207a42e40847c2506b875a481c835521f89ea1d0c0ae51bb8c2a108c21083e709ea13cc0ac8745020a46ea90ec7210ef5486e34a877ea2af1bd48ab514786e6451a90cc40708f9485e099837302b9485639090c8a427100c234521180720fe2907c6fb241b185487e520b85ba03ca904c50f08f902d604780b49f73052c7dc5207916248163e88194a3ef47dc41c52038a661692900c4fd0b493ea62bf810d1f5243d28ffc12f02ee063a8fec7610ee93ebe2b686fb1f023ebc26a51fb8ae616640bb91f990a247de069818ea3eb3eb44298598a3e7436423351f187d2135c22b91ef905220fa8f6c46d21b21df28f5c4d71f5a214c2cb48598aea0fa442c84d6a3d3119c35d879b8f3622028f3c72123cb1d843bd51e38ce21afa8f0c5210b39469629b863f234a10e28efc06702b14776305875882070c0c08151db8bd20fea38ec40308d91c5e38e85b70e2d439e28d86fb0aee136482b8fad09ee439a8ecc5330b59475e2208468a3ab152c23451d38ada1bec8e8c5971f5e13628e7c143020547363018206a3973f8419c51078afa043486983e9220d4726348877ea38f1ce43c451c58bbe0fea8e1c527021a43d48e0c7b702b13f9e0fd8fe6a36746cc3a251bf8b0214a42d251bd8ce21aea8d6c84b235a46c41f391bb8dea13928dcc7910f5946de37d8f84a36b01142f681f0a36713cc20e51b18c2a1d328d7c8510b3946b640e884b0c2a1074279874aa357110423351a9865208ec1ad51a78ae646728d2c50d0eb1468e26e9099023e0fea8c7c50d0eb5462e02183faa2431a443bc51138d220eac3bf51078f6e135a865c761218942e63988758a16f101c2194fe38a5a3f8a856c5810b5142861b7918aa13f1bd43ba505d806a00e426f504b8296) (ReplayFast.packedGroup 6 0x70e0e181c706914ece3e788330f9a1624060840309f215162a28468a4e349c43e553b18a4e056a97fc52725fd455e2938f8522ae056a415c4410d1e11744158778a75f1bb42f18714a75b14a42c084dd2132010c090530b875a4c2c96650e58ec21d248728778a757101c23b843aa753001405853a7a052081a9d2cf8b274606b44478565081e11f29d1c50f028e11f49d0c44700414e7e240847f0a1e15940d6539d8162128c0538e04a7370aac7525399807600fc26f51f38d2a100c22091f30f014e5e12f8fd71ff14e56871878ca67f023c0674849894e4cfa221c77501524a9a026c5450882110c4228849009a10129a0c45d08be110c9a083f0a72714842cc53918ee611729c7c61f0ffe1f6a9c6c1770f923e029c5c0990d554e260699168a70f14042878438a61b4c348cf53859f0a410485a53838bd210e29c0c72921914dfe0be8143034d4df6381887ea3eb15b48fa51cf82fa473a821d0430b31000e0518002a6f704cc44c537981264dde01980b0a6eb12249b9c44108d54dc614d936f85424db60498262a22f146488b5057821e415a95ac53125694dae05f82dd01e10226086851b02ee02229b4c133025e27029b3c7230e42287a92ed25d0b524d9627f8501213949762ac8557076a49749b1c3b50f11440e37d9102a6c305dc8af535f8a4e01b490b535d87d23b3a881d10309a9429e08790a6a6b711242b452c58aea0fa496250578aee415a044c1390112467a9acc72316594d5e14c8fc90541379e6f3827304d609f46fc4de7a6ae379c1368ee8a6af099c13b8de481fb03f40a65355808207c62f581f0a6a70ebc54d53518c2a3f929a7cb7d269b0ea41d58ab6935b147c4d6534b825e02248af533f80da3dea99ed0e50e954cde8398596935b146429389ac884b10bc2128512a66717ec2fc8512980f15b426c49af935e1484603530584d609cc79052f9a48a165a979c5910b1e0f0a975d0ab0b31358e3908b2c9ab7356c3b98d62a5870fa426b52658dfa46163b091850ef5470e3a49107a082165a86bc7210e462e42869c527109642a43a584f702b5235e29388d6a14f15dc8e14fa987d24b0a6b7c4b10b552d1e2a0853f1f192cbe17582a08fef1fdc4594b2d8a321bec2bb92649657370c6bb80e31c652a4e20384af08752a1e255859a92e701fc0a08fb091af15c437e92eb0b310e261c48b3891ab1f3c053849d0f4e494241ed32908652036085933287130e244b847fb8c3636f23e2c13925f10e265988973036627c44068b3d166204343fd87c5107a0e2454993050ec21c8445590e70ef60e141cd932515a90e263e386fb025e05dc19d851b021a15e4380839525e61f2c3e687c31f5a42a40c484d721a6056405180a7071120f628d810d0a6641bc39886f520ea1d6c305863b15aa1f1c5468a8b00d6127483047c58b0e146c0868579098220f429987c50dea136441c87c7150e04cc39491752382211456a806700da100495a8a8a907b04342bc883d168e2a4a41ec7c70df62caa3e2c0b30f8a2a1c54680a70eaa18ec31c8ad5010e0dbc0358d6e8ff71fec41e8b3f20de1bd43e38a9511aa235c7d4483d907a2a223fdcb2d167e14cc3fd8b2f0dea1f1c54a88d511ae39da3fdc10d0af21fec54391c315091fee0868579025e1fec8534b2d821a2cb25a3d0d7150d2cbe28d85330eaa44d431d863916922a545978ad5168e04bc1b79106a6271cc483a5245914e21428a9d07f262904a61c29152824b04a40048124a3ef12840538886a3e34a04236497393e220344b98970a2431bec3a4497392e62cf2594c5370c7210ca4b9d121167625cc594873120ea04342bc8f8110a621547d6881d2152136437a87550c164c4a594cb291675470e0998703266d2ca608685791f02214c42a8fad103a42a426c86f50eaa182c31d863915aa444459484a700d642f28cac72d0f1246543c65121a2422cea86bc13306e6435a8d2c5fd040d429e99f90a7164944867c0930510a520364068b38a10b001c041480d901a25c27d4c73907661e243b485332109203659889f1224220340d98fa8a0df14cc82447c7825e05dc28d810d0af21f1a7d4ca89107a2cfc09781770a3604342bc85330e621d5c37a87c7a382136441c884301a61f1c837818e9eff145c8f8480d901a25c23fdc51b021a15e43fd480d821a06cc4068b2d907a4cf4543483d825e05dc7d490f52386035c8fb480d8366203441e8a93165745bc596483d8f8a1abc40ac6870166491454647c58a3604342bc8177025e20540c487c10f8a034c854883d1efe056c0ac84d900d601b437a8ad5234a2ca240ac17721462caa406cb41167e14cc28d810d0af206cc3fdc7fb09b21bd489a47fb9072034c5448b27025e4be2001c0a701420fbc40a8002871301ac036838907de20343fd5349807a02ba9a3c60b21670b748595345813200829a1c07700414cfe5928365165d4c4e9898b33268a42f2890c9f122422ce459d8f8110a625c4982cfad267d4b6e086933ca2432ce44b892db12e627c49a18b3b166242d44298a89029215e40868fad09b21bd442e87ab10aa42a442890710e6212ac9828b410ec24d148908158a68b01ac0368ad520162cca982d135260a14dc599534392e627c459d8579021a42d44298fad09b21bd442a90a9164e04cc888889902b22b5403691a51665))) (q (q (ReplayFast.packedGroup 6 0x306e3018200959701740ff42bb875e2e8a147d437051e0aec69a46b98c9a19ea15dc2bb0b1a163c16386b905de2b2a35cc5910d720e941d78aa68d73163c2c88c1b0d722b1a60dc58d0b1e0e8c0628bf085770a3c60d82bb055e0a9c67642bb99f60aec6754c1b851e02e4622942b183633641578cd098370b041558cfa851f0a3ca1d47fd806a0212284c5fd18c10a3e14782090ffa14241668cc3183632fc109822b196e1f5c60e4c1b8412082c10f822119ae1f5c61345098ffa0a3c6168c391836142465d83cd1941306e67c83cd195514261478209041a089461183cd194614241a683310666178c60d8057006a080c6358080984708246618cd10fae308a61cc28f1a5a332c6ad82090a1208341128ce9069a0cc461c8057006a080c04085b318d716fc2fe8d01023a1c4a634c057040530b661683cd195632841048227041a08946344c2d8412330c65d8cf90c1608341128c2d19a131a66518c2d840207fc2fe805718592bb602b81fe8ffb0a3c3fe82930412343c696822b045a084c61c8d510fae33a23fec28f0a12142c6ad832b25e60d6c69687fd1a1e0f3465a47fd841208ac1168c3900ae080c2fe8d508faf015c1ccc5fd04050a3e147858d0b2250bca1a428f95da0a3c04f8265061e077459782eb053231ac6378c8507320acc6af4399999650943eb87fd0732035c6114399878a0e640c38ca7191e05946344c6f813231ba63fc1730f0131de1d78af698df16342c88d232852092a634c58b0b2206e2622cc4518d131aea19942b0499311662282b118dd31166228cfa98d331fc69882af1a0d2bb65768cb498c3080c00a85cc98b31d8482a4c49877e0d62622c2b3055a31dc6918cd8987b08f402b8c338c06080a576c58b0b2206f2565c6a91abd1ae62c7859109770e941d18ab6851f3124147858d0b220374a1a428f996231241668aed051e0a6c630858d0b1e12ec7e386b918d60a8c63446b9854e333225dccef054e31fa147ccb1189212ec1478c59182a16342c785911f8e31141558c3d013250a225dccb118920b34576858d0b160a84049936d186635546798c7f15961abc35b86b91a9612ec6a04acb8556338c166858d0b2202fc0618a7b04821b6c5654cf38b1a1644a1444bb886212ea658cc490b1a1644159943498c316342c880d083ab174c35a85f1271e0752624cd0f18920a1c6304c499a1e312469a858d0b1e1644a1d82ef079a03446588cf3057e3212a1dc58f0b220efaa1cc05700413126576943918920a24143858f287650f457b83a3165e2e8aa1ec3af2877163c2c88ab714ea0e945978aa6989350e4a1d8c48a86329d4a188af6a877024c3558d0718df0b0c6688d23058e31baa1cccf3057650de2c68591286b034464254338b1a163c36286a8a85716342c7865f28552bb6576828b18c150c61d68adc95db31840ee942f05222bb42c6859101a231ba576d43119e62bb4a1954078eb61d5c3119088a62b1c3ca0352458a2a4c52576c1dd0b1e2bdc0ee858b15e20774152858d248a13dc0ca80d310a22bb427484950b3949162c68aed092a15c43b092450b3550ce0ee859114e950c61538cf2a85f16342c8942d94ea0304576542b8c061ab2666c2ab199950a602980cca84f180c7f754258052074a691c58d0b22026402e80d49987330c6918cf9044632fa680c53b0eb5330e6618d01044e32ea661c21f045a330a1a2c3af15110d0e1a284f70685136e19984db0661508e031805d08f9508632c8289200d507e7f083fb00720952a0ec6950ef9506e29a81b502d90d4e28887870f12180c1a98206a83300cc9dd54178bba17dc32f8f890e0a1732a0ac6530d01504e34e840d08f510b6200868d09050ff621685df00720ff2a03c53b023a501c27152d9891a4b627d3c4d91f4e43fa962c517258950462ed85e30ea5503e28e848f0b2d025e07f80970041503628e859ca817148c30a9252a81322bc4588833212a119c2738596a6df4dbc12e54078e620504a02c75902de500e01c85df085a0feaa00c6590bce0a34342534985164d22888c10d22214ffe1318298a7fb21f442b4d91948e185c4ef4d8993d218544ef4d879b12088c10b822f1b0d36266c48229042236429e8d3fd27fd36269e88d88a7ff3bd413e8e0ca7fb09cc13b8deca7f7024c409c81301614fe600480b0a7ef4fd4776827d1c014fd6136826b1bd94fce19c8101061937ae6f5826d04fa3baa6f5cdff04d637aa9f8c007002e048a9f7c0050022048a9f6c8f511ee438a9f5c9f1014e2cd29f4c16501014f9e009801521c54f962f381eca7c70bac1e84df3856a37ca9b6c65f26d9474628a91d0a7c31eac42e53df835e069a8a9c51522a54f7605380f4a7b70dc48a741eb8bd607aa9ecc0a5015228929ebcef51bda09ec7845107a20e1d2a9eac65f04b94f4e0fa8f16a7a3087476f514f8a3e185c8a78598a79f07d474f53cd802e049a9e5c5e703d54a5e30192968bf317e439e53c98a3e16629e3c46b0a7a165a9e2c78b0f1a1cdc84d53c38c7a2a4a9e0c56f0b2d4efe06480c700414ef601f93bb811e02c2434c0930161101629084a700da1674855921687bb0f742f9840510d2187a9dcc041008a137a9dbc5c10b8a1a9a9dac5b50d4d4cbe10387370c061e3a5a3c1390e46147c1d68b47265e16628abc39b2265071e42590a922ad) (ReplayFast.packedGroup 6 0x538624580c528a5537e038815ca9bb00f4a4552b98b664ae277ec3231df9536e2ae8482a9b3081c2068603090552be2d994aea9af17042e4873d1b213ffe1258fff04a9361e2e083e30b8a0f946c354d587860f4aa69cc6902e153460c583c2a99f0ea45c854cd80a6032aa65c35d06aa1cd418545ed85d60f62022c0450bd953261fc83f71fc200e42ef8254a98f0fa44ca54c5810e36122a7c4f90a9d530e02081ee983b01ac60e54c183ba0ce29f9d3f3066552fe04780caa97b040418554bba4ea01dc12a54b9825e48aaa5bc5b30e7952d60ff820100c240a2a59c529201a476c67143fb885641741fd5229911247168389112a1ef0274131440b8816400a22fc1c9039a0a6222dc45b0a7a117a7a6c3171e993cc618b8f309f13095412585fd1f112cbe035861724511f760ee8b2e8fb310a48e2468190fa1eea2ecc51921ed07662f286570d0107062f381ee806300c42ec83f10fba1f640e0839303b152c632c8680a95f16f434054ad85de0f62a55c4ff0a020d62a54c40b00ee10e2958c5b50b861c523b6c6eb0eda16d495854a780a6020285bc761216d471e1d991c6a94b16d42e18712a9471d8457b54a18bd60a44635549f870a3b22a4ec34d061905161aa835d028a0c2aa30c24d28c20952a42d4952909526e39c878ca16f42dc8f35499852a1a1aa4bc6ed28cd52562db85c30d01524e3468ceaa6e71a540619372a9231bf491e53c189124f02a47c2d51c95523606580531525522e2f581eea9130ebc5e552658e424992a43c0d30f8952162f18712a9070dcc391884b215e3e141a386f505f60cd2a40cf2104e63bb2a3fc58d080e400aa3ec76123ce19e485b547b84aa49d40198b2ea4eb49d412a547980da2dc2a3bc6fb0dfa2d5a204c4090c1151d617783d0a8e70ecc1e854718cfa1732a37ccef03ba49d693a8082a8db0ecc1e944438df6110aa35c0bf059e03c2795cf2b04de3dc291ec51f0b32215442590a9247912e621c84b9086d4ab639192aca8d30fa47b45465913a3eb42bd85190df61354a32905ea0871c8482154678bd61c52a32c44b0ee9518e2f19370a8c3015c1034443913a20942bd86790885517e0e48330a8bb149c0ae874b00ce182c129545b8a9a064aa2cc3a522b2479aa2bc2db0e421a441d28ca2a8ab128c34994530f3633aaa29c69326e55146002800701954d0e29884ad20c540fe05f83a3207e06527e2c3a7268613ac7e2544f888203040c7924108d1513689d874aa89721dc43c9071104a1dec953c53f254d3efe39d840d1f7d4d0e39083a7079643cc400854d114d211e29884ad080e10cc21d8039268519be337866b108d30762938c1ca893189c318909aa88f3bcc1358f1ea88b1bf437d8b668d6b340c6a286b51aa5382e0ee824a9b230f8c2638512893312642448a409b13364430d8d888933121c24c8a58896b103c25a4dd79c16134c6eb529d89fe4a72a21c13f00c951060e781cb06b550fe2058064a87b10ec21a943b8bbe0ffa63acc7518e6144a82fc4c10aea1e5a20ec5230af60fa437d905f08391d1e3a384e90e9950de24d861520c150d63bf9433a1b24dcaa17c33906621bb4186542b827e01d40b5542980fe05a28f4c6710c2a126c220840323d1509629884ad0b4d506e2bd83e922054b0e2ba92c28a13072c28441d5844607529f6c73927d94f6e39193daa7d74f649f550e58e42439282bc70320ad2036099880ca25b149c89652078a4e481a971c52725c548a62939228a0d704e483550618a2e418242cc51710b146c628e91b08d0b196434253e9806a4fa2889c729222547462b691d0935f26b44d75353a6a6485e3bb934c9f5f14547d751478a4e451a373c527242d130e26186e6a7cb1d8483653df827a4f7a1a9c06106a54d260499348a76f026412d526d8a6644d243ac14924d9075e2c78874838307040eb53a18512218a41dc5871075338e2948ce2a4bb06cc92e5355865e4d529b6cfbf237e11d47f5860109661a9a979c14128354a26240847f081e4e8290dc595094a215c43e86c28f1706d485647378e6e1ccc84d90830f15400e262900288cf123c2018466a3c705048e9c07f109d459619c83310dda1c4a8a9c06d241542de455889d0ee920ae245882aa0ab14a42c084dc9f8f1cb46804d878d4a120a698c24303d9217e6c38d3110be3b941108d949abf4edc9474d5b89ee06426aac2f107b135460e8827f1bd5352e2c784c707c633ee39c8cfa9a8320a442b4d319b0e367c778820f1e1d2ca61f083e3165134b6122912898df09146374d238a5a137a683c53b098e0f8c3988cfb8282144a67cd153032133ce0a4835c8d0b0a243424cef83ba0bac12a4ced8a7644d2430c09310c11956a0a86810caa1e1a420c57710821362675c4a323c533a625790b699c7160426f4cd98c564a2232dc5f70cb6173266bc5330e5a4bf2668c6730d7d333628f91d298b305dc62c4ccb8b3641fc0c94cc38fa622cc90d4cbf8bca0ffa65dcb030df62bf265bc06701e932d69a68b7e990b096c12e8007190932c61e683be995719942e64ca780ae0202651c3cb207a1dfa650c8970795323e01e93e4990b16d40f64c6f8bc231ae01e81ec98c317f41004c458bc2091c61cc03703d9308e1208c22985b0cbc3ab408986de0222613cabf07d22ae2611c5fd00ae081260ec12f22c9)) (q (ReplayFast.packedGroup 6 0x5506060954108d5437e86f95b8ab8f08fc17c55c5820a21faae1c4a72819570605f906aab7f043c8e855bd81a641c43be877f0a9a356a90dc6192435070614e81c1053113c683880d3075e13c498c55bb8e5e1d6aadcc8510b3556de3e2907f0b3556d6314875aab6718ec12a55b19b9e038c72455af86d20f2aad6c6f510fd4816a0e88b1018a4812ad5c7610ef956a69408468ab4f0dbc44255a580d6569296ac4ab25a93e363948f8ca54b4a9445850a180e24282ad2c36f02b9568e060906aab430ebca0e559f802a006c1f180cb08f9475641680d3018206540c984f523a956760978194859302fc16c82c8a70f01fc9c355998bfe1cf2a80c0bf2a0118be3179598a70f14e49c3816eab372b9c03382d501e5566631285ccab2f0db41cf83caab2b09b47905327a64e0cc2ac9c4ab0b39564604f8cb69eef18043534c49828231227b6cf6d1eed563e8258084a8bf073ca2f558d80ea3ecaac5c383130115b62b684d4ab13132c264830ca35b1f145bf4edd8a3e1854aab84a510aa3b748d655878ee63dc2ac2c68d0d7d560e0609278ab030e148a7557f8ce2116c1ed9340a41b01b4906557d817e454aabdc6fb0e8955e63e28980aaef01b4079557580ce41a2a43d48710a149f62a085969e371ce41d9878c9e031104060927c9b6f1f3c069883310a24f1a107cdb71e02083c78d55738c2a486a875d0eb09b14306283813f218155c616b8fe4aadf1034289556d82e6065a941c4ff2505452630b91488bcb1c8c1b885e4aad704ec08b816aaad3043426c5567801600740905565830e116a226c44d20bd558e84c84e50a563f8239bc7370f111bfe2b6810f0dfe48f2ab0c4a5093e2f4aaafc041024d55761b683831311556e242868aaab30e0c49b5557894a1672aaac4fd08f946a612991a90495457630a915ca3b7137c8ed9098aaa70e0476454c7a98e2642aa8c1cf03960d7aaa7d07f10dd55369fe86c0aa971bd4806543f83f650faaa4d2d30f1d551e0c38de28f93147c3e4952ca21f0ebc0c9488986e2185c391914911121fcc2f2441f8806121c20f420580ba08122f2c1390752443a2f1c5e50bc61372aa2c6fd25591fd609c83a90fea4332aa1c03b0245550641b87d3031d49a62209268921316f434149039206123c484553baa76224aa9fc8ad10961d1282cd1e720b254d2a9dd0952a6d3e560978f95031d54ce24286c0a9c71c2437950b18ae242c2a14c0530041448628c9120a8371bec8d944578af6115a94ac523283546862919294a207146437d9166911b029c1f4888c8fab1f548d0509180f2046c0b4503f873e04e48794d6f87464aea50ccd6f032525cea5a85d983ea3a9a0bcc39102f2440c4b983912a4a424428f952d10a63eb42b8903f020a04742ec8a18a123147ca96885d100e21443f980d329c540fe28f952d10ba1eac81f838102d2019c4ec94292a66284a81fd0910a3e54b442a884b14321bec91d903ea123147ca96885101a614bc0b6812b074642424b9c3912206549487d851f2a5a21743d588531f5a15c476483811452276c2ec8973020a288c0b480672a6553d616c80f2a9db129c07a5103a9ea54e20bcc17914553e0e3b887969dbb04148694b2d9dba1d3676b87431d9105e6a9d814f2a4a0c3c1c8874d165a05e450784cd0a6a413408d927314460fe49ae8a248e9b0e44a9d814f2a4a0c3c5968179141e14d4955904d020a28b451286fb00ce14643389437144625cc3a689da965b0e448568a2882f31bec2bb851909821624391836d073e04e4a769103165a22241ed802f01a61fcc4228f83032a070c0bc474d89460e043a6553d81a238ea3cdc6930f3554eea9c83831d914e6602e80ca87eb4e64058404787ea41749cc93b9008d54e61c88936903f207c34f84b10aaa155c23d850d0f0d54de28f952caa6b15dc2ec5533894e54c616c9306aa5f14d42d3552d8ae216628e1c51f23851e6e360879b08d954ae08790e6a0af04bc82b523b89d648eaa94c4730a25405e26f90172131538e391836d29c5549e1d18192914721f4451552587220e344fe51b3893646caa71c39f0272538aa91c48923ad54861f4913aaa3f1eac421474d85ca185c3a651b38aea0fa430a91b2a9f71104a7d551d95d2185c5d4513b8a3215d426a474da2761d32a8dcd1f19ee038463953c380fe4f0a8c9c73b23254906060844124814e0e29c807f03ba4a348b283391f9a4e0aa8cc5e507ed46ce29191b2aa2f0ee43c455158282544e03f8fb2aa2322bc41992c6aa1f12c48df550d813e0a62960c5192581542e30586f50e8954262989507895a1692920c195248253ea8d9c4d5107e3eb4325888b23653f0e7e18748aa0b198c2245503891a3e82a80c2d901e1516616c9458a9ff1bec85b54fd89ee063aa7dc48d08d14b1e24e8441258d4036294900ca9f314c420384ad08694956412889d24a94ad620092b4907b12b42038531107a4d0aa7bc803079553d61c1812f207d35be7e880f0903f1a7c2588d6f103e1692a79d2d30f0d40862c49020a9e3420c3c354ef8e721e1a810c44101821234a27818f09da1e5c3e5479580da35d20bdc52700da18540ae90210e8d05e6028817902f61e543d88114a9db1c8c1b68748a9d7176c32054e98882417aa73c3390bc64592a72c3af23cd538e0ca834b05560f2a81fc2d9207d) (q (ReplayFast.packedGroup 6 0x377c94f8eccad2705a494e84311a013ea629186fb1f51450616f9140ad2301e40b7568f817e443ab46c70f09c15a2e08290fead13580c2cd55018aa6144a6b7cd6f1fa25402b43cf010f814cbe0ee932ead0b029407a568387364aeaa76c06d29d953de85494f6a9e714dc39691350eb61c34383958329e55a0629b875aacff177c3a956438b6617dcb21567d8a6e45eab3dc537087559e623b86a898ef31dc53a5123827a448aa61c5eb29853b8e289842702e108a60e781cb06a9083e1148ee3043a083a114c1d10452083ab3bc7210efd4b7eb1c86d8910f029c96f8886aceb0ebc8628173259559ce03f8fb0ace30b54964566f85ae1a4c165566d8276045c8404de79bce0a645984809901216627fbc6171fed59ae06b815881230244058566989920c2a3fec0570ff9599e09e81a48f37030c3cd4be385ce2f8a6edcddb01ae35f2b32c3a3073a2a6aaa4d09b2a91598e3248f4299f7163c67d5445827e4062484c5b312112daea228bf70e062daa7bbc5130cba3ddab30c141027a0ee2860c13b218155d60829574983b185c1c28c1cab1f46640a09081006a1cc429a858b1f7a4a6c8b885532b1d406e32286430e62406ab2fc6cd2c7159760bf81a4acb700241864efd87620c32736ce6d064e3bf2997c2eb19de093402b932ea44312741f49220acb31a6495456579a02177467656558a761cb409e8591036243c42a985570ab2144c9478feb0349594e0d88eb4aca314ec970564f8d9658e2b26c1a101a1498e34a80c324c61de2b25c68f092e1d846758877235720b483891ab09e61de2b24c73106b1591e29090c8ac8b05041ac47f586e21fd2b21c71b0eb159062fb86a50b6a190aaffd5ff0355090629d81410e62162c83781b525e6585475a8d012332403c2a984250bba4ccc1ad82410c8958fe69994b51e3158f63b09064a38b471442852158a3e4852276c7cb0f9e1e5c41984ed08dd58de1b69086a6a30b6c9a85123836214d4b1b92a4a0f706c429a81490b161ce41db887520f64a9481785610b4e144c23a9122a8af0e0ca2b563b80c6080ab1cd04f0ed24a3ab1bc097034d56f634895bcac6b04fc03a8fb082b704cc1b9815aac67141c27d816eac6341748ed562f8e1a176c3aa52e787b64b9ab16c72d0f1958ae2fe8fee9957131c264855d0abe32aa734d62b1cce0c7c734562b863a0c9c763539b88520fda75ac5350b591e7e3278258815b193c056879f04b138e60bb87f49c6338c475a939b1c7138c671882b3058a3a72718ce33055a38c2057c0af01220692b14c00f000e0212b13c28d1889589606d8dda9bd7003c00380809bcb37ac141826f1bc9588e35986b8ac434ef4a0c8434ac3f0524aee961d8ace06b286ac52521a9586e03694c4ac33014c99f561782921ce4925835d0d463fbab0ac1b521e11ede3db90f69e0320b406981771e014abe0b692af02d139c607d8114862b0c5473883171ded0c5619183151cf9584e8719611888a120ab07c011002e033a0e0c0070381060607f8180a3f305dc8fc859a838302640e0560d94fe19c453c560b8c2e2bba986c1772619441e28f9106ac13147c8fd4ccb82ee332ab03c4a1015258167859603a7c203c2820c51f0c2a16548208744a13b06bc09e872d213958060fa8f18abff14ec04bc17102da014c01a8096abfb00dcafdc5e103dd57e63a18d60abef1bb418454c3865e530aafac09904c557ce24a942aa7af001c0674f5b9eb64f5aaf8c4eb09ea1082af7c06f093a36e20a9c52509ea054c21044e18a5e1382023c52b008d57b60da8388abd720b483895daaa970414aa555e987620f4a97ec3b30e7214b497e52c983ea0b2a88acf411ea6087c7814efb88f611fc20780ca9a47003c10147158e36348c38a4eef9dde3bec10b8ee09eb709cc13f827d1c11198681492c884bb198412e4f0b8ade12842cd446b88821234061846b227a4452190ce8d1eb60c8478555e781fe0482af2c4c509921c6aaf1c3a5239157861dd92a4a2a712a48a955df80fe4d0aabbc4a72aed421e1ce9086abbb1ce43c755db88da11ac2799236ab931cb47de91d90aae1b3c3c34ca38d2a0e9416c8ca28b3b1254a2988512b921672aa0c195032613d427b854b0a9a11bc86c8780a57b110424680c10afa029c0bb818f2a821f2c3e788250f4e4af2952c13d036206aa740d2a5222539b674083251cd9576629d8141233241e4398914b2092403c12487d706b5575e396929aa00f1964803534b821a4d2a993d327066957562b98598aba704140aa921eab9705043989440ab0718cc314909aa4fb06540c984eb24f9514e41680d32b054c8e17193229b6f1f3c6db883309ce11b22cec59b0b3a14f4ae5542b8ae2166a93cc0c101a620b48ea839b0f1a1a3493c52c380260064065448b8916514a603c515180d15b628a856ca1ef145c96146638a7250aa2a1c66321ed01362a1804c838f0dcc0e350bd8a4a42f27d3c5791f4d4b9629392e4a1fb148c87e520f8a2e483aa0bc1cd282d4ece24893b2a3e7121c8f953a382864e8a929c52324a5488628b9220a5a3145c9684b4b8e722d2a8e0c51b2381206e243881aaba30cac376871aab9f2144278c3af09e157360358ae8a8b7034472d518f89fa463a7c6c1391f1913c6069945b09e14e6604c9398ab9713acaa0545b817e516aae4c5410b35) (ReplayFast.packedGroup 6 0x3400d81b30162241c86888ca8243048448a44e9abd656e2090c91d1216048427488dd092a248c396927910a257ca274c4952ed61d8424a88e10d2a15bc220940923561de442884e90b2d048648e8121233b2404849c3911195383e16c833d873a424a090c5711216125400685c9003e006c48388cb0162029c6f181af117214848ce8853104a3eb4bb689110a5a0484ba38923061a23dc7079381067a3842bb6c441014e4e44ab4576b818a1a541d78db72a8141fe83f942aa2db18ec8b65769821a232abb3c39b25955d96062910eae6f0eacb9b56e98d1a5ac2b4cc06b2d31514e2b98177092a03046db94532dd1453e1c2914ea0fb41f49efc3b527bd5d7e3468f1aa0fb41f4baf576386da0f2abb0c53919f55d7e09e94d6a527121c220840325255d7626383e30a5e33eabadcce326aa41520ddc5930375587e1db961eae0705240df81aaac3b0edc81281492c39379629b92e08243003400f8de5206a04826f2c72d0b1e0f8429684df0aae1e249b183b32ded35466a88de4a9a714ec398907929a65c0c8245759845608647885021825e4082594c4b316515d5e1f0800d003e338c82a870f02415d56398974aaea714b43988d90aea31c3cb8f574f8a5e137ab53c51f020a5a9aba6c51f2d4d5c7e297971e8b5306cc2d4574b8b1614cc6c855fd848e57f2ba4c3b507a55d1e39897458b2205246c84c59875e31622adc55f0ab6144a2a8c5510aa64ccaba1d6030b2d4f869f09576ae831a4c5f85259825e4962a38c67f28e15cfe2998752a29f15cc8a784f7113157462f595d0aaf70a146984f139e260ad41528f0ca96f145c30a957aa7af3de414c4d6781b2359a99fc08f27524cfa414c6e9296e1c4a40cc127000a4f5a20fc40307d2110420f881908d111664148458ae7b4254a1553b182660dcc9d890ab279143e608e90f8ae770e6c90a5739aa5a13a48f257378a424e02894d13922515cd610f8f10a45348a48a451a58496469412a4fcf840e3f3a8f8d40f080647c2b99c36b210d5be645690a9217553de09994f692ef0dac1b68976ab2f128cb7c54f780da14941b594f702b93f06391836d05d2431c7e09596ad9b412c82e8080912701b430a84a9218e2244449864b0f7a5b32b98c20d1e695cbe0b9968ea6a312a49a8572d8a664a663989298ae5702cc9f58de2a6a30e949a85729acf23b6a340d12d0d023fdab93c3b30e725bbc3c45725836642b2b91cee30eb15c862038cfaae3f0474271571d8a3e433ab8dc0bf23f55c662999298abb7125caed4d6f82ee029c6b757178e1e40328c6cb3324e61a1cb8b918d13e55c5e05990d116694b6624692d8ae2b01fc7c755db874e576ab89c82308b95c4637a84e0abb71a3caed80c12a8148e6394877e99471c8465152338d2248ba415d23908821a3c415964b115e0364919518da31a27da9d9c10d107549de25885aca3e71ca41d591f28a8f4ecc27c854724ed1ede1ba87b6ad0f05dcb4390fea65314cc86e84b30c7241d42c087550a1a4ca285dc52521755c3e1db949aa4bf03042488403025e497c86a570dabce001c0c0570b8dea1f1a92cc52500da4962994c4332cf617a499457098a1a1cac91a570786a619867fa8660ae0b1d5408f87d8aa3f043403690f72a3e4f72b7cc177017e5be2b75c5772dd55c0e0a08ea3a01e0d6a332c5570cc93a3e75182271d1d534e0a094d28c471cbc311875aae031cbc39596fe9f0f14447c3807f0eba3ecab7fc6e325de1b82ad3c1332b4d34b669683329aff35fc5768e9ea1b7436c75d56fd8b7e1cec1858358adf7023c7bc56f985ba029c50c4f139e660a8c78956f7802a007c0a68d90adeb0ecc1ae56f38a5a1d6ab78c06d0806030c24880f3227a11b2b77c72d0a6e560c3ad56ed9e2a088c78656eb8a2e1362b74c18f10a25b9e2758596a6031cb4b1693010f11206e1f4881aadcb163c60d94b50abe4a3a991c04307f11ede08787b6a3ab47543d09322a69705dc28d934aadc7148440656e18a42569609995a4adbf080460d86050f195b7625792a8adb7177438985bf0c8d48862ba9220a78f148403582d5092a030c07987a10f4e20b442b93c6adb306dc85656d7896646fab6ac557251d5b4e34a846a8beb3bec06841f988fa1ab2025c04b0bea08740fc50c3847e430a698c0371a615b462e18688ad9f099405955af85c656bab66d5f121a940b620c902cad97043487356c9836242b2b63c11d2019071e09981c6abb71f4c45987cf1066030434795daad8b5a3cb61c17321895b0629884ad266a4aa2b5fc5370e624b82b5ec4e902b95aee43a856724955ae6036849101d95ade2549309017e1e843d280d3103a57c40ca56b58e720d72b59c4f10f424c22b58c403092211b28f6c69523d95abe9f093228fdb1fb441b56ada15e44628c2c5190df61c848c256ab99ee33d419f8ccead0b1acc35b8d48a46f1dcc68442cf859e5a12233d40f0d2a21444169071246e119ab54c10d09ad5a9e37d91f4ad4b1604294870f20aa59fc8d154918afe042ca4855698af255a296cc0a71e021e8496c55078b0214a4a834047823e011ab51c03301065a8600780b0ad3f1dcc22d524981a64922b4ec579021a0622b4dc72d20115a6617180f2ad2f1a543c0521f8afa029ca814157818653d20a9d21f020a055c0ac874302a55a5620983e9093a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbe2a984fb26713db68708f809e3f132426385db25d9382632986a69bf300cc26384cb011e50a26b7c4c50996550a69bcc8d02aa3082662ccc5050609bc6fc4cc59c1209b478f427b84ea09ec6624cb184ca4d546a84c019fc2530c26e4bd982ee1d84b624acf88aa34da352c5b30b6a1a92564c4531a71294625384ab180111d60f4829e8037005400d80ca84a306841e68f9103420f341dc81a1079a06dcb268251037a14d423a90ef0282156c8fc4a438a2e43a2128c3cd034206dc6588a43234e0684a28964d0b1a0f341cd81bd2356207c8df853505ee0be42d28a5115920fe42aa85570f0a1e1c23c8cfb0a264a5c0b1825103ba2dac38b8acf1eda28ec5628bfd2b2e2f92567cbd317b228ccacb8ab8959314e403f90628f0b14343c2847a94a346743ad4a439962469c0d09451079a59340db81bd103e46fc17c95df07f2290c8ce8d0094872944521839109523da47b7861514a60fa45304a5f8722271a521c391147e290c25186711ee2521452486fb1ee529465288391148d29465288ac9159e1274a344a5194be0e445284a5f893a35bca348a5e9ed7155423d4e1ba4d6386c7b484531ed549ae9358f7108a238a2935c44f08aa3882906c099019548161e5903d0ef932c60d08cb0a3f30ee4a7783bea34f0684b2683cd234e06f48fac81f077d40560088017019539be3529027202939b6736831d06360c7c73751ab8abe14142a983cd034206dc0de853523561e1a8d3c3cd034206dc0de853505f2091412482f7202659341dc83bf2cc241a439c835b201e49b48d385530abe53bc8d5d0ef0b49469e39c858d19f645ec999805f29d6032c0478099053d3e467c883b8a33b1cc439683c09c0704040914dd79bae380a1fbc3f7256e59fa8c0c5710a3e4cdc917515b8df65482875c0b92aed43960b296a1244d070604781c0a1b315cc8fc4ef185ba3bc26afc5151abd056e293815a8377062c0dd50d182825ad283ec51b2d51417e3969656a07f1cb4b9f4f978a3655a276fc4452cb1052e1f28ede80ef052c03b4d879b0e0032637c29118dd323e14b8c8e813b0274a8243df8af655fa026c3df00993dfe291920c9e6b04cca414f1585d651ba001c3db00053c3e28c90ea9e070014a5d4ef181865152777c48d289d3b96293926a8933164c24c4ee18aea3dfa76fd59f00193b4628e955680ef01dca1f4eab8ef23a9686c96b09d371b049fe92449c9b1cbc2fe8d009c7f16cc2df872f0c565bcc38d4da5894258126ced6af10e53656174903f079615044029095150d174e01980b4805b174c016938f03a5202e327808b10161f9412c4d939db63b643588ed69b23429c5bd421d843a36447cb822d045636526c8c21d1b263c341178f14843b364410e8215042e369210ecd911b3a087479a4d918426086c10c8d9e999736446658eef0426086c7784d919b225bb410f82271e1d36467708edf045a3b92665c20b04225cc2594ced108aa3b324ebc53900f605aa140ce211ee20a0478146ad8bee197c0e683b50d561ab48138007003605fc06386cb27460692491c1492995242e4858ea505523a6a485c2ad05463aaa483c9d703ea27ea482cabf0df62b1247bc5b7230123862b98cca91730e94b1e41898a7606bc93f40a38af2028c08881888b730314a934467875e48120bac1dd1f9903560979674803f14d40db400d803e062c485801b002a0334060800d003602c44708dd4803f035423388cb11721cfc00685c9003e16e40ba89110e26048c2d4c6fb021a3a320bac8dd02ea245446585290b020e442d4890091c701ac98f45c18df64392233c8dd02ea245406a919d0b2214d40d8873f20fa1564b0a417591ba164406a873f0a3e46742e0813d035e238c23389050a7241f40ba88cb02da04148fb890691c706bc09e859101aa1c7c3908d9126ca248a233c5c1035e04f4485801b002a033c46581ab0ae60ed423389228b8303542e088b9120a238c20288f691c7242c2e08905091e22e406a88cb234e21444168b290e42238a594c8b912161704482848f1196469c428882d0ae6119c471c8e31245247639181331089137e26e832f09bd1396194832b09c9170606a851f121622e448e85c1165224426afc10d23e917062e285b90a56232c85a938510a223dc838974527da17044914b29aed247d248ec90b123a244437d80d4923b1bd445c83e10a56137446589070ad642d4220848910a62094470939091c7242c00d8015019e030cb74961e8b831a549174597814e38aa06ac59701aa2372090c78b2ead035606a891d0242242c48085c11246232c4719757122215e445c81770ec2408448348e3919605dc2c585851a0e1e2c3b088f71222241c220905f0f964b322e0c121123a035448085970b823f1c0da961523b2155c94786cb1abd1706396974b1196007c00a814d11725d5c837970b12210356090858b123a242c06a97551a0e04ac2e088b9124638fc48c8b292e5a241c48288e30806121c29280c506fe01c48ad4e3f8b16341c45c87310182125c17492790f4203cc035806d11c65afc48245c18242247406a890b0ec20e9cbaa812b2409035606a88f6832705dc0c940d5802a1704103801b0b2e03541cf83c51216172400f80c5061a0ee47268e3f067e393a63fc3ad0e5231fc9664597a126165a470c8cb014e241a2cbc1211202) (ReplayFast.packedGroup 6 0x231c3b4876b1f8e417c66c930113b614241d98a0f03ea0d8c78b459d9196231c3b4859d145e413c7e3459d8ace4f7c4e187bb141e3c6c346869f0b3a289a3ddc51f0dfa54ec95646ff93ca192c2ab9615126d192e4f289fd0c961bfc3dd4121876608a43b4906f19ae1acc090871a8f7728ac46388cb0f76283c44ac3b319ad1eee2ab85330b4a121492e89c3025e1cb41b287c50f9a1f3c85488330f4e43545648a23145a3794984806b13b51bfe2b8864b13fa1bfc50790a7145214b446588c70e5a1da43b596ef0eb6288c66c904f13b628b425290a08dff232c463864b13fa5c9c97e8a2314521c0c25395be8c9727f437f89e50c964974515464b8dfe28ac3258a2f1452270c1be90568c9728bc4e1837d0a4e1bf48df84850aae1da432681050ac644bc3da87bb0f3a034c3258895159e567405c89f301823dfc5138f9914452b3e2ab87690c9a04141be89e50a4e44bc3ce88950f6a20b437e839b159228b41c992e313e24f8c4ed4ac98aae437440f8a2514464b1c51349f3945a030440f8a2693cb549451048d7821e28da37fd52514421bfc4fe434587660d1237fca2f06fa1bf437f85710ed2155ca9b923d11ae21540828a0f1096405c1d9852b1446460c8d889db264a28b237fc9fd145e1bfc514467b8cf641224bbc5010cf6411a32dc7692c5a3f1c82f865a92df13cc92b885489bb177c2ee84dc909b159c2ab852d20621d6c2fb8fa48fb748240d646b5a7c21ad23ccc00901091ad62b988728d671cb4299926d0cf717743ad464d8a52405a300c6010821187629790168baf04f40d881a688a73fb42f5871487fb509ca4d4345829240e2159c4cb2cd10a96330835c84eb356c8f24269863e0c7443f422195922b3c69f41db868a2d020eac5050a0e0d620afc30f03b6057c68d8275054a074c3ed879923560b3404f82210542075456a422184d233c406c8fc9190507566ac82b30bae0b3418784c51a9e35740ea82210826532469e42b3898a35746ac85d70d661934110867b1a7a114c2ef939b1a850a960af8cc884f710ac908427584ea057c1348cf104f609948d58cc7200e319a0afc27707fa07740af91ab04d233c426285030a0a0a946448609200e08e4159963307920e2463242a582be46ac16682a52d0a1ad2152c3fd03ba0a940af81db2356213430e82cd0db627da426c15f1a9d0ff60af81db235609a4678827715aa0a344268c971a8a061cb4283fc909b46ac0ed815f054a09a4678827715aa0a344b783fd0c3b061c64d8c9912ee17c42e78221109a18721fec2cd07f925de2628045192925be16686b70d690a9613b82a487fb1b6c4f442a583b60a9456a81e904d233c4146873f02be1324262871307fa325c64e874319250ff639f84c509921c4c0c389e50df64b346f38d28854b0ff40f2873f02be13242628713054a088a438c2ad1a2d0ace69382b318e50ff60ee815f235609a467885030a0a141c27d8c890c12493411c816f1a560b3426282770e7e0ff4598838907b1088e1118d44898f32646ab84d31a710ff61c1897712dd088e6ab87431a49057e1fe824702be35240ed82231a662b240c38d3d098a279422a83e91a7e10c44ef4223988a0994123803702be35240ed91ab0446061c64d8c99192a1754110802b10e23f6c1f784131ee50ff60af8d4903b609dc0718c19185230bc0c38455044727840ee89f282bf17841348cf119120a34111862703da001c0af422384d2500467841db83b6084c8d582ad1a4d076e0ed8ce684431acc32684550cf5076e10491ab04d233c46318c2b044658ac2fe84c704f632f410f8221182e34940ed80d918f9076e26283fd061e175c0ed86b30c9a1f6c3cc867b08aa347260bcc17186132f6104962b198e319e1598c66898f073426484c72261088e6158223198208b465e4223843e088c6904c2b84d233c4615820923564a5c0e68d2325da30c47f78c178566305a976c4c7099600dca1c52cd9a8a4ade3b98d4ca52f0824115822f1a4258ac94b4d49898a0112644c1cd0992131c32c85e70b9930ae2fe8c2b045608bc6904c2b8bfa3224615822d184931ee1598c7a991309a46788037098e132c0e68057004202642fe8c8918f208b46394c898bfa46ac64482b31a9132268d5822d0566349a631d1ab04d233c40e684c70996326c64492b70bfa325c1178c19006e015c010809918c54ade64491ab193608248d38c19045e325cb158c638566318a644c2091912088c64b962b01b2318a898c65922614a5e06c8c72a4f3001c13151f984ca4f5266fc213045a337a8d5c26919e24e2c06c8c82a1c3180c101800f0d5534ce64c84551929321e26484c725f50a963b98d6084d309a415182a51a66321c6734de789f614143ac822d2bf227aa68dc029004e3222564c451159109a61348d1a990f1324265949c84d349e4870809f04ae0bec93c8c930792517c19a8269059a321c6f3860323f1379e37a84c52356379c14e8b39071221fc0da8b3a9bcf13242638b311bce07a4976829ca4f309a412b82cd013e061c4f8829903ba0b544ed526b834206da8fcc2a3191546ae26484c725dd469e11c8c688f5f1ebc738519d8546307a874cd2705723352870c2a91935418e1548d269f230aa46784c6581b231927b9c0d9010a014c6314adf84260cfc56f4cbf807232fa78fc5f71e3d)) (q (ReplayFast.packedGroup 6 0xa61e9839b05de0bac0148b1715ca2c542558ed502fa2a0c05f88e113d905f6764831907a60bbc17581431db605f47538acb10d638ec15f8eac82fb3b6c659828f058a0ae471d8ead03460a2414295f51b2616d42de85c30c8a190c9f9874f0849050e6ad8c1b2cf23a9c71d833f056e3afc7568efd002e1aaa014c31907a60c3c17782eb04ca050c5bd8ae10d2238ec76d80bf017a306c5398ea7056e3ab414282870d5a3a646f18ed700521f540e9414385d60bbc0a1869115e5050e1e982eb05de3b24a688a7d1db6356c60d8ea7067e3afc77e814302fa0694b3c8ed51d161ae45894e8b85d612ac5784a7d94fe29f42558e810ade29e2734c4ab263a3df2733c4ab2c063df2732d4872a6d398e34696ba9ca312ac3614de7a05231a26c0c6a90d4a20f2235c69308d535f600b93f8864b1ca4191c761027248aa18cc2eb15ae07be18c81ef064a403c19141ef83de0c6618c83111afa0c6c18f8e9129863af218ccebb21b60c5c18c8e6729863b1a6becebb063a39926aed4c32bfa1d526adc5bf1ff934fe278869110ee1afa585cb0d0ce22c5a191cb0b1d260c8c7334b0b86360c74731432596160c9418f8e9296173b1c18d8e968d7312ac2508b0a83df07bc7348fd500121ae20f7c041297a16dc0f74d338fa622cc8894923a6fe05240d589232dfa3fba693c089238d2b865bd8ae115ca12ac3488d23ae523b5268dcadd07562bda68bc72d01121e2267cc13f2b19339e2b187830905335e06191ec999306bc09e95ff2335330653a8cc115ba2bc457a971d13b5330656e89db02ee2bc48518af7198240d49c68aee998f3eb47cb4cc1872a2b5a3c0c47b08fa1a3405c956d0f0132f618495f70dde453240cd60f1031326e0529140992f127c8de4c7da50e05a409e81bc98e71e843d380d310ae5b9c0c74c67a0e24254b9c4c65a1523cd4082815a98c704947018332986359945b783a9154d30ae4ec83811439306629b872d230d305e66c875496ab41548c5900c965312c48ec4acf836204f484046b98656522a358c6b10d7127ce2ea802b07dd279604c80ce936726cc6dc8e3701ba3aca4d9c9b301c203a46bb49b39afa037c71949af9d6636040718dde935b1b34367843a91e303946f1484d8bc20914322405b8a26016c7fd475f9652377a37fc7112131196e4d789ad0a2a146c4d9461d894a574c76e45a98ed21dac84193948b3b00149234453a986114a284c1fd06b9042e089810b13490c86003922481130c84a92864b06420e5404443458a5a1bfa090c3e3001a006c34f848281130c842b3875f0aae02245ae812112f64f7cb0a8a9716b216240bb886f10a627942b393df152e155cb0a8b5902ee2d7443788530f861da42ce4121811204845ad83210ace14245ab85a916b242d44288855105a18741da834509fe1404295878d035a2d44346869f01725ac45aa461d864204845ad80890a122d5c2d48b59216a2144069814f152e05dc4f986f08b531da42ab925d237e207c3268a97090a2d54082968716a514260a78089064213342d4408982422d6c47888ed06421da4396904f1a0225ec2848b570c3a02245ac461da4ba40fcb858a96811304845ad872d11da1da4478904f1a0225ec190850916ae04340448a97076a58b4346869f16aa4f1c24a8ad722da4742044c72d11da1da4478904f1a0225ec0bb812f0c3a58b4044839b15ae33e492d82f1090a38fcb7f461d8d1a1a7ca298b54811358b478d839b01122d32284c72d11da1da4478904f2de50486a92858f0c3a1cb42848b4f11da23c40908a97076a58b442685092a4a2d3c0908a9724ba2d64190861d213a25ec85a885710fa0ed4b16868d16ae357c37a84ab05ba465c36041218c3a54942848b4f0642196c0908b4d07522b26acb8b528cb70c840bb850911e223b4a928b4f0c3a15fc5ac865b25fa2d345649133233e25ec0698fc710a2560c2ca8b50959323c447692fd07522d3232dc3210a122d640bb818b0c3a54945a788f111da2d5c7c0885101a627cc32d897b024a04340dc8e6a8dff137438587528c3b0c84a92861d0c970e545a7461d8642159c3af850916ba192c5ac85830a3e1bfc9ef8a9702ee5754429861d13cb2d5ca328b528c3b159c9ef8a9702ee2d7428f95d510a2034c4f987690aae1874a5e89e493e70e6c1d9919f169916762ce861c93cb147c2b393df152e57540bb885101a640ec3e0d0cd16991bfe2848b5d0c962d6428f83210aae25ec85a885310aa3eb4425881d215243d45ab86ff152e0d142958b51094a46ea1a2cb5d0ed2155c80b81c7297a0d145a646ff8a120c843258b5912f642d442880d302ee25ec8af839b03161bc60dc83d28c970c843b4855724ba585454b897b02ee04bc2d4864b24921f022d4c97b16ba049438b85a916ad192e0bb864d0b3b041487f8b528a130e54190c64b13ca1bfc4fe8937145616745168509064227cc5074321864227f44f2864b126e1bfc515859d145a142451786fd0ace4f7c4e187690abe155c39c83b3028240ec37894bd0022005c30e87171592288c29c917b2a2a289c06689db01820dec7284ac98dfa18547aa831d1d150c864fe89e50c9624dc37f8a2b0b3a28b42848a2f0dfa232c463876913e6283c1d990d1207617f4a5e909b0bc2177419049f3945e1bf42b8872306ce12ac8e145099196) (q (ReplayFast.packedGroup 6 0x159c3b8804d036649cc4ca8ba5175e029c0368de32d4636123b8c04d0ace06cc5d780a71bc62f043388ed929320f622b3c5671329195617794728acf159c32a865b16ae243232ac5670f2e196c5d7890f12222abc5e08b770ee2428c5e2903929e63d52307c72d282219522b3c04d0f2e2ebc2b393132e5a021c3b88ba515de12c4af745678c1e159a5abcaaf21462dda3cbc65b0f2e2abc8f68bc28f2f1e5c486c04d121a207c5e2490d975e1dc6053865b0afa2abc5dc8441091a408478087712e251e5e2b3804d175e2abc5e18bc116ee04bc95e84a325fe0dcc5dc8ba5095a3d4a32dc177155d159e2b38baf014e0f1432d80b322ae378a32dc2ef28e62f12307caaf17b22f022b3c5670ec22abc06a8bc08acf2ebc5e28f1b07661a341e882cd1782029c2518ceb11022abc3d4936a8563029c6d24185a42a0ac4917404d94522efc026890d0ace2f148088baf132a1d84290860f132a42d4429889d072e2ce442e87ab0a4215f41d894751782061425091f70ce204143ba86f50672077432d8aee8acf2654488890f175e15f43969039076a4d8c3cb962d0ace1dac3b496ef1782305c5d2849f219a2ddc8508aee921b26545df90b510ae21f42908baf155e44cc09791fb07360e5c59c94751782226624f8671045d1e5e1da91948cb70b9c03593dc8c1f45e45bb422f855e0b1c35f404d94522efc32d8b571ef62ebc883804d132a2f0c5bb813306e6060c44c404d8b0615ec486899517862ddc85a8133270a1c8c428885310aa1be437b884b21520e5c8a386e71672182c03382ef19de2bbc3dc860f045e0134685876f0f2d455e1cb8388a20f26541cb8b3905de455a7bdcbaf0af62d5c91e8b77132a2f0c5e0813306e61c8c24f93db1ef6441c57780670c160e5c6778b38830b15ec2a58995178242d424f867110a620940c2845ca47b26545e18bc1216a127c338885710fa0e5c59c9157059a0bacb0586c2a2af1cdc1e89157155d4896060840309224afa752c69501863a9260bc14906ba305c0d65223a16644749174f559eaa2e92904c17723db5a3c0b994e4a3935cbc8e4473787620f422d4c5a90e6d3aae1d88229113d1a3e3478eaaa3074f5412e928e8f370b743cd512f895656da43ad12f10e92a1e2b98a869a9714ecae58d4b230547a68a5863b0a76188ca6951c58e4256028e1c3850c2e4bd28dec3b5037146ee25390a0a0e741cca1551ab81124a3a841c6312892420caee518b9222243c2b98cc9213a0ec45e2905716ed461ea6181a2a3070ecc29d93031a2d45b62b9916901a621445434e9fa6225a3a130d3d104c23a7a8afc483001945660fa83711e2d453636187730e894506b808754a26344b427b9580a25f159c81250d18d2a124caf54c598ae63162866d3e3072e2ce284cc72306e65172836d38910a141768e29592a0af12ac7404b57945226545e1949116ad40e65149011872a2d5a803c3af2b793ff69a3875a993721743d58c9a982f180ca139089182d3fee8ca8d16913f06c429a92ab113e00d49794fed8d2a3aaa7e8c4eb0fa24c627b9d06d06d645627aac4a9017e55f4782cfd123fd30067988c009bd33c1413f82831bd13c16711827d1e093cd615082990bc652c2798cfe109bd3bf69dc926098034ee4600948b2ac53bce34991e89dd714d40d8813d02d53ba6463839111f93b9ea928b4e91af00f4afd410b8216235c49c4ec78416332a404c52110111cf6374873c9d77082c56a4e7d86220c7473e421f843e565470642058476081210fc26704ee3802102c5fd0409082e75d821f18463af479d820b1e2d3af610697349d773bfc77a822b0426363c6118ee692eb087c77f8ef50456363a10fc9751b4e087c6d04975844a25d274fd481260a099c77a4e9787c60f9423d800c84e709cc74b826704f23baa74bcef304de3ba2139c27304fe511a74ac47b1f3a3f5c23e4e93825e3e5c41c83d101a65d9a521c575148532d69a98cb49d23531c4c7401d80160074091945e9ceb1614a744e739d2239cc73a4e919e6239ce18e83111ce537fe9c586de998b3314133827904ee37fa747c011000a049a745d4891561174e24d83e908b502be01985d3015d096e12d93b71b27026c0d24849826621226bfc731208e0d72691c6530d8a4042596c3ab16992c4e398835c962342d49e4899a960f4ccc3234ae1800e4f3253ec53b2091238616680e901ba56c23eac5b324451ae68df85810a5213142c5905d010654242158ce30642579c9ad46ad8bc2190a18cc3b321a1074e39696808347068c7478e9e8347068c761820d1d29068e108821b1d2505f6acb8b7282db01ac1b78d7e80530bbc17583d3073600a41da8af313b629d4acb8aea828705b409d942e80530f4c17782eb00520ec40a1817d14ea2bdc57880bf0d2212ac6918e3a82fb0f4c01483b105d629d41758af702860bbc17580bf0d223b6c71d86a51ab659e40e9414385de0bac5794029805242b417782eb02862c5c5728b11034605f454180bf1c760344a2896792d820fe4584935d1619068e76a84a31619050e17782eb15e63b2401483d305de0bac3488edb0d521a946ad81a303a659e425681431c76021c05f8d85129601b453b41d3a15a16b48ec8ed50a623fc438984a9165a2c1a0a1c14315b9068e3528eb521e259e4a0a85591c763b6405f96672c19) (ReplayFast.packedGroup 6 0x38a204bc09703553e361d68f8ca9a70e445ca54d187222e629fcc4c527f1532e8b78b4ca993034ca7e54c797b22deaa5dc06d00d62be20bdc89309ee05eaa58c1991f312fb6348869517d94b2616b92c8a86b1a5424680c328690f560d983d4a93b0e443c58b30913f0ec41148591113d526e1c88b4e848306d48f48240a9330e445d154979fde392aa44c3911739521e457887d19d62ed2a41c391173d52061c8898c932b1ca43388994a22f0d9c88b45098e761422a37c1dd05da093a3a5c72306da1d2a270c6f50df613845e15469814e4a9a4ebc11b13ad517608b8303239d5156a13807b111d12d6a5a8f108817131420584b50a25513e3ea9460a897077412653c38ed6155cbae852f023a4f0aa24c2d91e79511e4c283e9130d50feb97921c9b2b15e46ca53239ed24a7c71052fba4224c8c775520f86da562a7e1c72306da3f0a876c4a9241d10fe21f92faa07340e48765269a4d2338aa1cc06d00de25aaa19c06d00de257a6cec4a71b394a262469686a1cb00cc8724eef82ee3bba3cdc4970f353a5e74b92888d63173c358467b8e6219eaa14c7392de93c062468f0093e70ecc81d497788aa27ca288c51112ed50761959496a0fb15e483e4a37809a28daa0ac03f0fb13b7e2578edea8131a6c34b869f001a17320a9c52302a54b7e26696949dc714e47714d359a6a58fa92cc4132c353dfe2548f7ea1831cbcb844fa99d2e4b7a285c50b2181376e1db9616841f019c1074487890e3ea26b3c49124b12cae5958ddb01ba359aa02c5810a520a8414d940381260fd291ac73b24694fe604a83f4a7db149c42590a925e2552c09452358a1a1cd491a53e58042031c4475339874a4ce2651c38319454f868da975aa7bf0cac1949562959b1c441f990548c8302fc0618acc89bb137432053d1a27a5ae2685c6951a154f0e37f85cca7231184061953ca2bf163439d956e89d3125434a84e8a10711049c843e58e7205241db955121050f8e1f183e522bd1c2e396870b0e1e1c149e153cd817e395a9e1c72d011253c27d2d70d1f494a763968533282250526cac57d175d0e7e1cf8d94922324449f251a38a761c3c08e975102d24a748d1470b8a5a1c2c3168752a77300342c69752a723121c90950478e1e411c9c853a9a112496a7b9c2b71d4d0e861d08f72a7471314b66539b80d60dfc0ae52978d2a4a5a9c8c70f023a5d4494394030ea94dd634f928ea50314b4387811d280a5d428d1d4030eb1446e061911a8b3712242cd9374a10f1c3c8d184dd217140f61b59113207a421a7f4c73120610a96398852d098a402c15245e3898a178c7f4459ba502166a99bc63b266e1d62802c3e720094e3e1f984e29eab19c47aa50338e6240ca9c6d0390b4d107e28b8487083d4e2624e951ea5431614950512ba2560cca9bfc53927854df60898a96a6cb45bc5bc5363a14a501a9a3c72f0e5651c297dc0b908fd3e1e31d8f868f6b04f42c892cf0f6a4bec0105339873a2dfa99bc72f16ef0bb45bb4b15972207d458a531f896236e2169c37f05a5441e883887ea63b061c07a53118e625912985c72926154c16977835a802f550c01d801701614bf655483e915554bee8509444a5eb5974010513f8946145c037861907d24f7489f8422a25744ac19852ef8a2640a4b1d51dda3ba1b0a73ad41d1cea22aa7dac7571f6a1d6a13ac0d320e209d2976c39b23c9475e2018487105a475a971c69f2219223628b888ca59b046cb48463185da18c2963c1bf10e94afe11f8cf38e720edc67952bda296545a956c0332c5202c26c9c6ab2716364a94bc0c32ce1498614d88d70539495e14d94dd0539341e2c795cb1a0e3632926c6d10d8a5b54901412187ca04827fdc72d02920edcaa8970f1ff61a7c00648358026002c0418834a02316fc808524783ea3c42921d09b251d43368668758a47b04140c38cb7250d47de96980d09d5f0cfc75751c980ce46928c5c067250d441e37a8a7ca19b0414ad650a18ac2069281cc5590349044e089937ca04314cc94850118b861a9a7c1c95f0c32263a7bdc441018a4afc27a92429eab127c35f491d8afe3e0a3dad2cf01920082318c67f0c621b8a2a2c5850a4e4d7c24884030f6a20b42a2891c9b4b1a542468da49e0b0e84a7b4da5a86648ba69fc6931a17030cb584cc9aa160952639c3af239111ae16e846a978b01345cd4bc3809a2f061c88b9a809b01345144bbf836a0f4a1acc73506b12ee630b957096ef18ec0ee9460967302fc50c486980fe469232dc1dd0fba0336434829a809b2ebc026865b019a06bc0538de3295a02ca488c8b1212a3c2a487c1af2bd1227e6838cc8819b196c0268baf155e227c5df81b51d6a12c45dc80a70182378c0668e3a913f227c62c8bc4913f196c5d78f0b10a2034c1cb8b390caa1f145bb465b97822ebc3388911121e196c0268bc324ba227c5e28b770e52265605384a313292f0e5df849f18e62f14348918b23022f0a639cbbf093e06bc09e857d076a06ac05c80a705ba5a2232dc65b175e15f402680a717822abc2519597017e4dac1d487a318e62ddc3e18bbf2d164bca415c721094619c43b0857b105501360268a28982f0b7469f4ba5891a3952066c08f275203325abc0052d41265616e86910756512c35f490d895a16b23cbc4a3014e1dc605f8f0526d5159e1d49596809b)))) (q (q (ReplayFast.packedGroup 6 0x1c7c39287270c16199c3368669116e104c30c895d03ba0baca3d48b7916e261429b87590dea1c3c026856d10fe00bc97352c9a2124b22b97c6f50e1e357c026572985ea1cdab93c39114513dee2448f7aae3f1a34b8756f18d2a5bc2b89c36f1e2d5c369048ab0a5eb04f4b3692f4812f04f404b919a88cb2e1c1c88a1a88c7119423180f2958f27541c88ac683770f140dd52179536485c9c0570b98b22542b84d17916f946ee4b88b2715aa46ec5995023827a02bc811816898cf226c63388a4ac0f2b041c889cea72b0e444e8522da90628b27a3c397167d3cfe348922c906b581c02646358e1a18d211ac61900e208d23c1cd8d0e5a20d492d863b2a2e1c3494885a90f064e5241ac63b106939e673c8f3f09a63d1ab83c70d26015c06262852d25dd44465b78ae722222e6a74dc4930d263a6a802c36f27a520d639c925b20ea20d494887070e1a0484a049004a74b1c3c29690b8a07700840df902ea00b4e5494746bd964e27c48b48a8885a319cc16886bc91232e844c68b6f0e5a42d40998855215240d45cd8d5f021a1bd480490bb1729108e211900502b11f8e1b891a10c3601bc44887e30469198639c813d0b1e14e4a8a8cf925de080c2af8603249507f60fe83b720760c1439c813d0b1e131429793c319f61984966924b1fd611cc9d25607827a43e290fd71f07ce487c5cb41bb837605e216fc2df2c0d5bfe2b780a92e8539967328a0e855f0abc8fd538f8a564e3a85fcb33208312a4036884b103a42a4b7f461d8c3a055485f9040adff054c7bf5303876608a498151178e46445ab7ec5572449151e0628546adeb207c00685331ced30ae34696f093d730ac1b4836d13d5475e8eb8822a5071d543ab843125054b1624291bf009920fe33892c488b320fc2a58458ade75ba4abb4d91928a364450454df86de537a4fdc9fb12660d8449a55b7804a56da2bac5170ae95bb669e8d5908aa317a33cc0a90cf127ee1b5837513f55ba60a7806b2b0159662668391021a5962b73c391172d5b568568bc2ada34f646f1482b939620ac4ea563182ca58c2950d2a11046487a418c73102820d6a2a3c4030a46162409c87230a8e20c2b66cbc314c156fe5e18a28a72b4e54adf56c58a661d6a79ece171ec6039c79e525f87222dba6b3d03317351d0620184910b0a149c09780c124be359c41887410a8d5ae630586d8ad6f0e445114b89a3ce4a2c5c456818aee5a02b5acb8922de2ffab58c529038d5abe28d810d02b15aa61c88a26ad1b1854b5b49258b025a32467c9250722233ab50cabf0722273252fca5f157144062919100ad2b128c2548bd286cb2d8c1b28b80ad2314d4955532182ee064c0c7839b26412fb65f69740ad0f2e5ca0d8b94a2ff1c8c8bf5685872228baab7c391138549fe1c88a309da70e44ab74eb78722289240dc1b124fd15d62ba881a9b073b4c75b80e91b055a062bd8baeac870e445074d6581c2039c6b24dcb81ca372a93fc53524fd50e62948581038d45de5ed849d17c93916a1c8b089b9339146fd80df1b91391606b80e51c8931a6097852123f51816634860500ae0e648bb9642acff16ccb3f54fd8bce0a5c344528da53641d4a7e4427884e4a32b3fc5bd0d1159d627e850d28212ff65fe839114d559a64d38373170d599ea2f90888137163c3c1809aaccb021ca538537007210ca02cc059086542160079084a5ef379404147858c7618e4042440d88f61e1420692f685e70994179557d847617840308c60a8cf1ba4a3340618bfa0e640318060a2ef452c726820684bf099412f50198d96406204dc56901361aaa80cc5f72af9015602a90188ea300dca45474f8e9e1d448bb95b8acbb34c462285eb0ea95966085897cacaf04f40d6501b96020e444f441a9837e06a2030c061203559162188086ac871d6c29b8086ac7f30f478d8aecac7717847f952678cbe499a600c5291801586e6f284af001a4292b0bc4191755583ea45927924ad58364a4806d1495582e0b381630a2556b616e95ac8e0b07249b140b78e0a40c204ec09d016d580e16c9602a37b575c8de5605a29606e2b01c2d513b957fe2fb85ff0eb53fd62df964286a7163c12591a506a63fd271fce3f0ea957e634f800d0d361a5c2c7940921c6426c2649706abe717dc2f0864683f34e2c32f854303f15756126860328c153f6a7e8254994f00dc6534fb99f720d6aae9c5050abe1e1a9cac76b21364e540fe83b8ab7f13f427f860925ed40e60d890388853011421491beab7b015404055b9810a021c29d9444ab6f055473855ad85b228e2acfc65f10c156760298084a2d710c48b55595852e02ca8b5c6cb22d55636363900094a31284528558b8bce0a4c698516b8bee091c8b5558385ba2992ac0c92f00da277aabfc2dd158555f623b8fbaaaef24ec037892eaadb55b45105571944255be1d28a30aadb0e74507490d8a62243281cc13d207155a64cf806f12c14bf605f80c315792abe97e8aaeaac729b43498a5caaaf29541f48a4a816f02dc1315527859a549aaa1ca3b0df628daa93c6c30c2e00a25f1cbe315f554863388abaaa3f50cc5544ff98a863fe2613cc271575458e29a9162aa172e6c37d8ba0a2c704f48b155058722029c55d42f784ca0bdaa7ec03324e953c62db96d0a9d708dc6a84cc3875e330cbb254e996c60fa45b046798cf2) (ReplayFast.packedGroup 6 0x2154838823307be08bc1c4914f16fe48bc0c282c705622dca1efd72f24b50e26b848bd0846701a409681d185e21cda096c069072204b41da83d128ea0ff447390b510aa42a40e896e1072e2b520e8c397164d04b609681470a4242d4428885520e2212c3f090a907be0e2411797091a361c849178385025201ac3a481050dea0ce40c282c303a208ca1c4c069216a215440e85732e5e1d543058639072e46eca3a839b07110f7e57b96e116fd0e2629091792c8e2dc4a3c84f3094e1082117c52111ca4854b84412d828e42d442e87ab025a2bdc16a806b02b22eda096c147216a21448388761025a48bc90e8185058e0ac457581d390ba1eac42a90a900d64544094412da16a21743d58069025a2bd416a806b176a056625093dc828f051c4ce89810e520eac8f288b1212a3c2c4c8414780d204b44cd953710a241c44ce9215030a48bc16388e8825b0ec41c894752066455c1e9406983a604b41da93e302b201a485a88552152051c5bd96e115e5074e034908682b301a44cc414787fa04b2034c2dd025a0ed403481d307be08bc17584ab2856214c1c481dd0a42215c43e885d0f5621548548fad0b2622dc38f868d02b243d48a78bc30d262dd40a393dd16e5051e1da939f11ea0f8c0ee82eb0b22019ca3c8cef234a092c21e852b0c6e051cb09840a82b307741da8f8b285e041434682eb0b222df4099869302b242ec5de80671756101c9cf8cef234a58442178637028e4fbc9f3840a87130774255942b10ae21f442e87ab05ba12ac38f868d2bba587c3b580b92bea5434733422f87be12aca15885710fa215485481d3025a15cc1c482cd07fa261457a822f15b90ff61da8cf307fa58721c4c4ab2856215c43e8855215215cc1c4898515ea2b7416e822f82b64e141178c64871312aca15885d0f56215485488531f5a16442b98739029233cc1c4913121ea2f0c16e84c525de14ac324808715d218540368d9e871312ac57a806b05ce0e2259ac26308e90f7e0e98069025a0f7c1758b3505ba077417584ab2856215c43e885d0f56215442583b50e3e22dc4c0899b0e46147c3498993229a182c1268f03265e158ca6c4b3583ba12aca15885710fa21743d582c505ba1a34b0f80b911d30ac44c843df895650ac42b887d03a604b42b9913712be266cbaf8ff683a712ac0969035009a491442b887d076a0f4416680692c5a1a349f1917f0d82182c0e98f8280d304b44738f47150e215442b887d10a63eb41cb90f5178642fc54388531f5a43d41cb88552152212c41284ab11d22c9c37392ff270a451c03486f90dee18349f583df166942fe1da873902920b748e1868d0d261e3c59b855728fe42fa8e1cceb16693d1e0968f47072240d48ab9748a36f17348c0d09b2bba197c329829aa2ff42d442b887d076a1cb4b16972f0eae0f4434687550a6e0b343058a510d81453e85a85210e464e1437a9048a13304cc84c513f8dea041419c51379302266c9ed895ea10f0e5c59e504990aa212c1b991470c164b5a096c59302594116297963097db1abc5f6437d86fa54aa804c23d2c7d38feaae96689aff18ac71f43fb8a0a35fa13dc3fb04f527ee1c889fa9fff0dcc8bf4c018b023002214c4291fc13d5602696a0994f08e465340b78e5602da56acad505e22cc20b6c33b02d9050e82681429b4b0b9c89f4d7f89f61d6a5d6c72f226d202e138880a9753053c92c4b9387564a5a2cdc56f0b352e3629690869617030c6d241ef861e07ba326c5810c9927ae1c889ea930b5b848988b7c91cf0e5c4b8477985ba3942162c4ab05890e269ee8bb4858b0b7438f412d858a04b44cc82cd0e6e2dec2909179179d0b1616e812c826304140868131067104b61628397025904c6387804c825b26645e78521025a0e2485a885d0f562154854885120e20ec459e93e3179a2bcc90a922f025201ac1639150825b14841c490b510aa42a440e972f0a4216441d881490e620d7459e812d20160bac0ee81fb17520ce4913806d094e041412a81590c1657c2096c9170ec242d442e87ab10aa42a44298fad10a241c42908af32e0201ac026907d021a357c380815909ee04c409696470ef20b1c35a866d800603aa1c4d17916f50b161cb8389216a214442a885720e221f43368985171a239c162422f8ee6061c1178e6691cf35fc1cd88e596fe31945e842c5a16a215c43e885521521f844258853104a15cc25582c515ca2c6447288e7236e4e1420286f90dee1b9c8a3815b00d218345868b0b030e4d02162c4ab2dc201ac5c98e691fee0b148e14b8d8a421a448bc922f1eaa2e324c2c3b1072e0e2433690b510ae21f44289071130a2eb46bfd3e316812eb625590b510ba1eac5e88af7229e01ac98e49858d2248bc7aa8bb48cdb2614b9787550b220ec439b9033209235fc02684fb0a6e08fc0308d5f095658bc25e958687130e244ce8691095646044cd4389872e0e244b8899d0ae6415c336438987220ec4af490330e6201341c48f8127c6215c43e899d12be12ac859860b0c321d6c29b898e930b42d442a90a92e5e15cc4c28b7f02664b545a08af703ba0ce419993f3020a1bbc85d90091759261685a885710fa1484348917919d62dca45bc0b9208a3ffa38fc6c10d7e182c33382552b220a82336c6910ec212ac543885110a6215c8388fad10fa1de48598ceb0d7e)) (q (ReplayFast.packedGroup 6 0x2df482c8b7e814b01a40d7813d066a1c7c175825b02123b2475682b7014a090c11e80af1d32172c18d826b060e2132052c2b700d20cd40d7871f1d920bac09e817102d214bc570804d204609a46f180a516390ade0348109066a1c7c0d782cd027a0bac12d8ead0bf259cc2b990f9212201347c0885d0f560adc033823d1ee61bda15bcf8110a63eb428a81691b0a041443f84d70e9a3a9c15c82b71db638ecb3c80b511e23b523a6c237047e3a6476b874d04d610645a245f9835e3b24175813d20a60624b2e8105049208f474c85f9063609ac65e884d96361f567648ebf067e3a9a38fc0690df306bc1ec46f781d603cc05284ab094e2d0a2fcc53b21f2013443f86f50eb21cac9f945c985ba2bca19ac10900d206bc09e85910df20cd417a80291966213476485f915da172219ac3350df2042403481af027a1bdc0b881691f6214bc18386491d1e07fc38f43358df2042403481af027a16442b990f9009a0cd457687d505ea00a4426cec91d4e32cc10d85f91dad1f56084857300d21be40d7813d21f2013419a86f795da019c37b4335835e04f47d88649066a0bd40148ec90b9336141188ed6866b04f40d78fb10c9205a408285150b263e0443f88530dea3eb419a83290b921c7e10e8af305ba2b747588eaf1d39172656584bd13650cd60b48117023604f40b884fd22564fcc0e785bf0b8617246ad8201066a57d448590968bf317e432446f980d204f40d781090a761ad40c4806720a61be438f86f78dee2dec8a28af28def01a40d7813d150e12ac16e885d0dee4c6a38fc2f51d923a9c6ae8e99041a00a237cc13d035e14ec35a818920a600d4082859121f2070c02685151f0221fc42e86f50f564fcc37c8b7b0bb245e458b46f9839206240339053006a14ec0d7813d0b2212ac16e80f30172361c0d292f50ac201d4a22872f0dee21343aa46f781723a7471882b71b263aa22fcc8f70bf23b8a19ac13d06691ad62c88acb214252d22e5d5471cd50d1e6ba8e110462389219ac1a528863eda162c1cf0b7607242e58713066508ce2df87d527e5070e264872b2b7214ec383872b2e4504264878069872a1c7c0348233076a345c04483350212471c1a34109866a42d442a90a900d208cc1da80890212471c99286b482130cd40348233076a345c4328b5b169a0b1409984ab216a2154854884b10a6209442887f30ae62d743918405228e3e140ad83730df21bdc0e1860d02121dcc0c388ef26822d4a27fc4ff0e66405a432c0691a4e08ca392c03d01611ad656b96e1169919a684c81f31ffd0b0603582e71cd108ce19a806904660b045af949117a10b061ca90b510a241c45ae9215030a48bc16382b116a508ce1608069046618861ca8b5e84670e5419a90b510a241c403482330e922cb49458b4c84670134092810d1abe39ac37a823305de39ec92d82d515ad0b061ca806916b60cd403482c116be42d442890710ec23cfc5ae42c5a16a214c7d690f516b90b0619a806916be0b041d88069066a22440268069066a0b040a487310b220d74b8082090a5a1314289806304524ee439f84ab216a215c43e885d0f5621448388397163a0bac47788eb0d220b74859923f0d7e0b142e787250e4e19a40ef85b1111e219405c86b50c4122465af82c10e62357c37a810d095642d442b887d10aa42a442890710d2242cc91f860b09ee1d6485d853716a120361cc87548e9305241d885910a5a1cc494c8743ae020d7219ac39506691c7e034949a8d630e445b4880d16f50d2639483ab2d2d0d1e85a885521521484406949116f90b0685a885120e20b045a6433580d225ea160d11316bd074e1ca897e82bb0e4457340698d6201a41c8815d03a626345b78ba10a4242d4099872306e64e14428885526f61bd43f9884b215204148a386e70c16019c19a82fb068e0d247d581f315ce077412782cd058207ee1588b9683a71d0c0e9806911c9074e0ae806907222e8485a885120e21ac42c98ba3242a48bc0c28691058e2e7c0df8eb903a60bb4573415d8d6201a41c88743216a215485481fb0e3e1d24387852d16de04cc290933722f22b9c5d1836f183205740388b948e930e445b78133216a2154854852122222e6c176863b03ba04348ef82548e3f01a41c88d670e8607ec03483910e62357c08686f523121d245ca41fb8e8601a41c881fb173e01a435888e707222dbc09990b510aa42a4448870f0e3e0774b4d8339172a041485d471f87222dbc2b9871e91230e4439f88912221239e1c88b6f216a21448389113174507ee3a190b510ae21f4034859307222e7c47381fb1736357c3b981bf2d7612ac16e958483f733cc39881490b2207ecb8048e780d20e443a18b9f0e6242d442b887d17461a448198b9b1abe1bd43b987550eae182c29b95610d7523962c992c6916f09749ea924a8e9347ac5cb41fba49e0c0c67981fb076e1cc40a4944127724e94387903b0476047c19c474380d2520238fd2d515cd1ac603483910c6f0e5c5984359860a0d62272d0a92dc110f62da81e9085f19fc9b8440b89425bfa1f1ce251c221d0c71643df876a0f421c4c2d51e7508ce1c89156845f3f64272414783c60ce2096c3972a6e21544258853113a147c2b985830df65d343ba874503065194358406980d204b40a383b52649051e0a3852100d204b417890b510a2) (q (ReplayFast.packedGroup 6 0xceca398637030604b2024c109009a14542b9859910aa212c0398069072e2ad45598a892e9a1bec082804915361c8c8b394b714ea4e0c5544049809a01a408480730a2a15cc2cc8ab52e9a041c088810515661bec42e87ab10aa20744258391030e0b740a0833b0956236446d814f01ea5a24033804901763ecc3c88aa90ff243f41c391b0821315cc02685150b32214c7d68073065a215c43e885d0f5601a4084848319da3f1c37a860b10fe23746c6970715660f3425582dd1d361b0491e8aad0d1a061c287813f251e3834a5f8ce6890701cc0348483156e013428a8069242d120e2b9804d0a2a16644298fad00d21cc4241907514fa1bd4557856c890701a455b8069156612ac02685150ae616640a0885d0f560b7491e85f082130134b3681091a9633b47e386f50e0e0f6443f830d020a0cc463785ca821301a40848483009a14542b9859910a241c40348ab726a64e042d88b7a890701a40849079020a2acc2f88ab6821347a4a6a4073821201347c08515090621440699579009a14547c084830b2601a40dc807328da2672261c617017e1d1427b91fa8907215485488530f8621440698177021a04bc8ff966b2d3904260348a97009a14542b9859910a63eb408484c300d254d455a41098b2601a40dc8109295a0e5c2e84109821201342c9806903720e5c2fc85d109560a3c32186370e5a17b46598ed5090621fc73586f527de03f43aa84252a3e5312321c04d0a2a15cc2cc85f90212214483880690b634d4cb1e41098b2601a40dc85b1295a4c4c6aa85d11552042453a45b18b2601a40dc85b128da18dc2f885f88c6f01a455b45f1809a21fc28a85730b32215c43e85f08bf301a455945f189560b7434887730d7d17460348a888b630134261c069090704344a842afa4763ce41578f4e828f078c03c8cc9028d07feb1a81ff1e2d0cd683a863922810cb60e781c922550b3e06987c0825b1c848388515098215cc2c186fb2e9a48bc7d787610e8a041c2f885d1102e04b4328886d0fde16c417e84c283fb0e6c8998c59133907ee034937c801f0e642fe8643203a003c5ab85b51669032603f8cee80e75c2c034c84d072202940fd8069065a23f408e852f098a0adc064813d0b222e8428f953710aa217442587ab066a2e6432581fd16de1c8c2418ae7109e019c03982cf274e2cc4a6082ed0dea49eca254483920246848b38b950dea101c8018edf271e438a0fec52f098a5c840fe4335819202941c88ba103f601a4196953710aa212c429882510a220b428f811d027a487c37a833516de459c5739513172a4a4c5cb433591fa047437b81fc83f70adc06481fb014a01a41c88ba117462e6c28f953702265d3442a8b4f020a212c40e864b0c6e542c5d085f9120223f409e8cf3066a1984241464b89422e5a2fccb6f22ce2b9c17681dd087a4592241cb9521fa2b9a0a3c11b028d0ade19680c9014a01a41c88ba1173e147c54388551096120c262852f0bf2192c5ca8407056e33ec5a7954516dd192e0528391065a2e7c16e80c917422a1c42b887d10aa212c255851f0c2a4574346970f16de1c8c8a645f9814a0e445cf8b99014a0e4416e911b172d0ade08e82b6890702941c880c917422e7c1968a871736215442584ab0a3e01a466681052d0e0ade5cf8ba1120223f409e82b72a262dbc8a48ae6865b07ec2fc41178e1a0ce2064c0a5072207ec5d18069027a1cb40648b9b2502192a064c0a503f60e445d1890111fa01a40648d8d02262d3a064c0a5072207ec5d1872d00d214ec09e8b9f09562a1c089885d10ae2d3c3d5887d022e0b741968b99080e45ec064855d0906524c5cb432d85ba12ac29d83071d36019c30590cd1f65045e1c880a5173e2e541c88069014a044c5a78a8703f62e8c39685150ae6214c7d68397166221cc57381dd2256215c43e853b022e0414196887f0eb2182c3b98778822f0e4403480a50956044c5a78a8710ba1eac16e887315ce0e5c59881dd027a4a1c19c80670dea03d40c391d0819323f409e80b9019203cc08b918a90e702941c88da5172d21967c396508e9b5b3c70641fb8eee02941c888fd03f50f861f39386858f4b2488941fb814a0f841c88ba12a6e2144838922f014a0e4490a8185058e07ea1f0c84d0e9a0f842fcc0a5293101ee29d8639152601ec03a8021018e111c90c43e180d204f4432811d25021c3cba885f9250e4e3c1f0842b218202940348391172e2e647858d41243d2196052839117363e0442e87ab10a63eb428a80690a76029409e839122f22dbc398907514fa4a645ca86f515ce129cb7582d524790326480853b027a02e406480c70042046c966959b250d13a606184e88e9b1d34426c0a50722192a3a6c39100d202948238ba3173e2e6c543851510ae21f4255917921662dbc305914a8e3f2e4c88483488def198467941fd8a5e131409e85910e725d7467981fd25dd17e608e870f23965d4219ac3b706b207741768509087a46da183c2dd018603ca15bc539027a0edc39c970f06ba33e409e951528aa05ba134c1cf2271033606682a084b7165425286192a99029603481af2e920292084c573094e326c43940a5814a042403481af027a0e441ec8ec9295a0bc412d8ead04d23b6c36486cd18363b6476b8ea704de086c56a426985720afc7538acb1c7505a61b88ec8815f) (ReplayFast.packedGroup 6 0x530437a94690ee905660a58069155604dc55a9537072e2a2442e87ab10a241c400181fd05de51cc55b82af0a5e04748348067030a0562157c069072e2a241779473156e48541cd83cf0b2606e20fec14b00d204dc55a953710a241c40018ab303fa0ac49198ab683fb164c09b806902962ad4a9b885710fa2aac1cb8a891566127c33881b92a4e0f620a5c1fd02ee04dc0a582af2a6e21441ca82ce855f120c5da414b872a07f4693814a83fb0abc09b81fd084205dc03484832a6e214406983970d7a5a0ca3a448396fa04e425080bf21b110865da971d16e507f615781fd000614bc0bb81370ae61084241953710a2214c06987c30942029c87f86130b6319c4261c89d104a4a9c84f861889072f345be849f20da50aa210c2af0ae617c2157c00303fa0ac408e852f20d2019c09b82af084254dc42e87ab0942029c92842af80060abc158c11d0a5e41a40a084c50b1e5d7439c83b30632412c1ac90290406469c8f183390e22120a0fec177026e07f430382b113361f244c042b1825e01a42c982b1098644cc42a839b215216c230ed12d1981181e0fe813705622144069860722d22602303c137056207f4303885710fa2144069913323fe2264309d16916f5181e158885101a645a45b941fd83fa01a42c981b928d9172e2da85bd23010ac62b98b1083fb07f403485930de10abe62c8bb6826f0ac400190350ba2000c15890351a2e0e6c04491c7251e1cb4034859302ee42c409b81212546172c7e395d7055e41d436586cd1982072448191148b9726447bd8992826f000c158903501124a3c3468d170736471c2b985cb1f8e182c2f88137093e325c9fe942a8be32ecc8978b728b9705dc85881371302181c24f907f233d0ac603482b10b9617c415883950bd90ac6001904700061c3c2f8852d00d20ac492d80b70eaa4fcc31686391fc2138c08f81ed078651d2158c5f100d215cc1588aab156e2a6c4a88ab30ec21ca4290849f26a64be2158c5f102ee0ac4290812f216242d48fd885710fa184c5db8899179d1866412810509c60f9cab2461380d24d4a2fcd00f1faa04240b745f18be217e462c86208c0f0e545a945f980d2172c2f8d033000517b6a658b5e8ba301a42e5c395152d16c689693251981130e5be933b1335120e2c7945f07661ce467d831920d2412c3039549082110b630d951c884331645e843898a4204bcb8d42b1933a45bc4c042af8e1633b20fdc3b31a2d076e25286151dba147c30e414b98b22d7a09bc39516b504d61b88f50825b15cc443411383ba0bac67c8868822314ec989873114fa050494c816f0c0a0d6c7ea810980221e62083d54d0b31000e02681130005028616a9246809312ac173804880e71c8ca5b404980de186412d842d0841000e001804d0a2a15cc2cc885101a6012403987c5169901ce0248003009a14542b9859910a213c46938b5e8093000c0fd804c8007013402480030a2a15cc2cc8853072e05dc7d6832d10a2034c03480730d7a042495d82ef02420e6c21e85a880e701a4039804d0a2a15cc2cc885101a6214c7d6832d009205dc1cb8003014221743d5885510960504088812d05de10f4a3992bb17a2247c1cd974d0df63ebc05f8359020a041c8fd871309ee04dc91d94c10e8a120c63b412d96823c6c346869f28a62cda050c53b0142048473b40a1a5760e6ca3a81da8007028402685150ae61664024885d0f562154425885101a604b405f87c523f62dec5be88f309ee04dc09a84ab0df63ebca5b874526d61844001412d81420124039804d0a2a15cc2cc885d0f5621544258141022204b40a582af059a0bac1588bcd122e2bccba686fb1f5e02fc08391fb09ee04dc91d83890e890ac6026814102960bac16685150ae61664429885d0f563eb425580bf26d647ec09b81350562041443f84d72a6a1c043b9891b15ea486c00142b186323c6ca1381871c5d0abe026814102960ecc1ac89f30a2a15cc2cc885d0f562154425838705622f3448b974d0df63ebc15780bf020a041c8fd94c109ee04dc579874509070b541c4c6130c3608c433642b18282052c2b985150b32214c7d6885d0f5612ac05f82dd26124dac1588389020a54d45da4389813e019ca608fb30c92381c0c384d72a6a585a1c3d4a50e261c64a31414b8a2a15cc2cc839710ba1eac42a884b167e2cf4ba684ab261202fc082806723f63ecc27b94b7166504b602685150ae616641cb817710aa212c42880d300d24aec1cd81db27c631dc5e88bcf0df6130a088c5150ae6573c2cc40a1809201cc05081770ae6013428a859910a63eb4196885710fa21440698069021233b47e3860b25760e6cb1683d12e0e1a34166814b2a662462084c59910a2034c27891ac814301346a5810901420bac051c0a3079a5762051c1410e624c441ae80a3201e29f2051c1410c0a4a1a050c10902821cc419d873f0a2a15cc2cc88530f8605dc051885d0f562144069814f072202fc27891fb2642247c4908bcf026e04d425582dd26124dac033809f01424a1c3c883290ff24d5c1c58e46821314542b98599072e214459e9007168103d61b883888093013428a85730b32215442580690212012455a974d0df604141cb8a8905de03d454d872322ce1d1453a860b29820774a2740f5809a01a455a974d11b2236c28a85730b322154425885310a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef42a9858b07b214eca5a82cd07a60e6c8ec84850aae52b4359925d226a3f1c947860f20a21914877890d2d263eeca61829f013e070c55680c311e9070e0bb8b388347004c0518fbd0aa6162c29d94b507a6476483384eb0786458c40d9039006a5674486843110321d5419781a281470d8c00981c3025a1c0416a80a28bb302fc55843638026070c8cc806728da227c8f48a2b061b270c5188a2d09565aca051c28f0146329483c9199006a1cc40a0853b25de4c14adc8ee30652332a0e1c5d916f2004c1b185d90e02240cb36828f295a14ec4838ab1027a414c0c486b5006a070c18687d4920f05dc8518c0b299e565c6014903acda14ec89a96e50e0e0c343ea8b788bb304b41b1c013295a0b54275853b06c604f435a83d3073652b42ec8a1f16f658f434888af106b21f46758a1486c702bc9a9836289d7004c84e89c3002602fc29d96e5213a44d40f78ea711e638ec48381c903ce530c068801b29e64aba1b1c7610c3a273c4e889c10ae212ac832872925f222b42758515215e22140268363234626fa30ec3af0ec202fc30e906b16f5187605f8691219622bc45887eb212a1f44b388a1b095649f2057ca1f14d227544908a6c802702bc57a80af0052004c1e7839b07620ecca568a7512060b5e5798bd915ed02be00980af295a0b5c5df83b1076628bc2ebcbd1179a2f6455a42d7802602bca56861d009a0b5c5df83b307620e6c979810520b2175c55b42d7977e0ecc16b461da15a02ba2ebc1770afe2f3c05f861703de2d7c87d804d0df654d478794c910710b5e97981051462232c5168eab1076270c02683af12c502be057895d145d02be00995e9015d07fe096817dae1a2f2a0b4ca31242a28aa083c51f0ae2041a057c013015e04b4558817728da47b45e540af9456270ca9b885120e251b4a728a308027242c0578b7d02fa07fc0578ab5027a14d492e858b29ae004c1cd94ad17a22f34173872923ca1a44a4340af83fe14d4a56858b02d2458c09e925d020a535c009839b0d6a175c5bd861705ae2dfc057861c8fc7556c02645d786e24f3a009d163103600d409e85d722464a9481785590026033ca12808482d305f40b48a9a8c3b0134aad8fe483ff07fc47489da83ff07fc0968b7903fe04b45e4837103fe05f430e839b025a2ac41da8bcb0e02461441a461d825a24544898ab1012e0b540fa85390fc62e9a0ffca0f145e0dc416a81f50fc607fc511417d921618740be8b7d0a6a162cb0a891b8aa625ca0bec61d295a246c5df839b02d205f45bd491b923618724b1d55b1771246e29a858b2c2a154ca5a9159141d187648d861d05de252c4aec12d1791252e50e8a6714d624862b8912e8c3b2484096861d171d248630e8a1c92372484096891b16f124860b48a0e923f0b54758491993a224644ea432594de0c9450e491b82ee1fd22f8c5f12a6e21443f990711236539450f491ba6ce04e41b88b47110e0d2a48cc617122f1a44911490b80520f62481c9e913da479c16e8691115e21f467589e08c6f2c5c31b8ae48feb1c8c3fa48f7825648aa47ace531c82083471e48f39d4e3a641068ec89057274441589c891e340ac9bb442f8e421beca9f91e683c316d40f0842e832304bc8968f9303211c460fa8710875b25441d6899c91df1bf497245d197922f2c4cb85d116f123ae558936517951c6638c89e691d304b457848e78a42149c533442d841210b215bcbd116fa2f345e484ab056e15cc86f8ab491cb3004a0248dd946228bc5158a0f168e270a46dc99b2412254222fc019001602c422f48d9952e2b245ad4899926e283c85389fc91231b44a02488783ea287a439c0d113a602fca47486d945e24dc5078a2d13861c8c60e486b945e24dc5188a2d13861c8460e43d587620f521faca2f126e28c41fa89fc89cb15c4a9b93db10aa13944a248699292148497596e0909b24dc50785212dc242aca9647c9945e283c3dd89fc820f12ac083471185aa1c4478847c187562f2a3dfca0f0f330eac518479183723ae23a1c997178e2de45978bc88e3329a450d860712851c464358c1b15963c847a582bf1c951c061ca8b588c3315c430c89468de3252452e9563278d1b9e3488a648b8314642e041d383a6252235ec531287919b60bb839515b247b456d4661925e25a44b59209129519462938f948c9724cc4a3892d129253941d788b11fa24992321c967129625742b389628c6f159c58644d98a361362316c06b01d9188671487731c59187605f914505aa2b2c7194619943a4b5453546138ea23bd2303d5a707561fdc94545f18906279a2e8d5a7075642bc45691e68907120c53343f58e420fd2241c9cf090629a485788ad29c9130e4ea91791381127e50d8a65165e250a241ca1b0bca273a210c61705ae3d0a191c32312590fd6a9d8ee4859f0fd479a42af8036361a0fec1410b1e1ce49778318812302442f141858e621d0a0acc2d5260d052e0fa83a91e31051e329829c826f148409787bf272504b60a585d100d2052c09b8ab50a3e2aac001953710a62154412889d072e212c544815915361c8c0c28ab305de07f44a8852f025a199c3b9916714ea051c32d412d814e12844128573098604b20feca9b2a6e2154854884b0b2604cc8a386e70c16019c677861c830b147c00180690ae6127c338914914ea0bac8a78951023a) (ReplayFast.packedGroup 6 0x4bc4774129a27e04a2050d42b2a5a12ac29089448093012400980a1005206e41d89475145606e41d885910292059c0c2804d1f02215c43e82d5145a1a446758a2482cf059c4a18a650dce299c47383850c2e48bc390933c82cf15c45178937238a28b2024c029002602840dc83b1002a252453485210ae254b442a881d215251d44a485210292164453686f1058244c405c8a6f035a1cc42b0856506ba01249778537149502860148015002606bc050816705de0acc29d873128ea4c4c680839b0c46182c19189cf138e147403784a7281a25bc864432385aa02fca4b820a861b15c451184f1261d0ace00981af138628bc0b4c3af02d1059e0098015005206bc050814102ce0f34159853b0e6259248a58a7d0cf60d748618399201e33e2159c2b3139e27444e984ab12310ace1598a650dce299c1d786171ece59047b242b3875e13c490a885114d6096e255942a82cf0b540b387310a7605046878d0d229629f433d8bad260a144c80784270c89059e1e8839b02d228ba050c015146100a600a8029002606cc0da80a1143e230446189c105aa24d43b0812f08ce0d8c03594b9142e0bbc9b384b11b42287419a8086814302843948607064502864a489d5110e0dbc1d487c50f9a42a485791192b4900a6507801500521c6405082ef0e21028616a80a1143e2dec49a86911efa20d442b40a18142181c2b89057128902862b888688053004c0d78015005214ec0b382ef0c46080410580a11381082e16a80bf1e763c447259759043651446d08f4500a61e120b3c0af0c3a03d64e789c113a215c482b402980520c944e940298906147c26185f1075e28c200ac01300520ecc39c8655045200548e381b51e36155c34681070a02169407a85110eb622547f984ad001903d651780f51459041e8e3876b0ac6157c78d87390b1e50a4a138c330c064bbc03186a70b4611f207ac5010256169407a84851fed03d644087bd225a24da00ac029002600541fe81b8802b00a46a5831913e6004c1d982290caa0b5451780f51a4e3c6c8e39009060a30cc301855f0ed6005403185cd2ec2003c0f48d891e0e3d5c1128dbc81eb352c4f9865501ea0ac4182804d070e1bec6a58d0903fa14e46c4966281eb0c644f981af0766022415995dd03fa1a34a1384fd02ce03d405f89cf020e274207ace471af231b41bd806f2ec22802014c0130052497412d82ef08be207c09080f50a661cb43ad8e77249a58e410595fb24c21a5c93c40f590e603d4507425b836a49742c782d510da14cc396926d2dee1d6cb7280a3079a3cec686820b2eb2368401b95bd0e9d028e68b9707206a0072014c013005206e41da80a303470bbc1ef40a3814640dcb168d170d1a40d416a804d003a15dc5158f8110aa42a40d196e111862decb77825b1425068e45a89452dde096c49d40a38146127ca9b857109ca21545bd81a3126900a600981af0b1e00a4177830d0a7617966768fc72dca0b543f1430d8bca1fcc18680f514351fce07a89c08bcb1c4450e430daa6e21443f985e5141d00a6009858f005233b47e38c6105aa1f8c1e6830c8fc73cec1058d0d2eb236840b180370e9d0c3682f8fc719da1cb429d90372c5a345c2af876b0bee3fcc353917b02c2232cb334029945628bc516857127b6283a009c90b005257a400940d58d2242cc88e923e80270354a56830d1032004c42688f50fc62acc47a806b0d22240c7de8ba91b0a3b6c2aa8aa91bd653347cc86a89207175c1c286171d8a590476148f592a221ae5ec8998909b267455b87e3825e01ac16a80bf23fe1f343e790a90f4e5abc3f180f283231c841c2852707a5035601495e9295a0c340968013103200a4745870110d62ac4426806b0ec205dc097936103221f3485496af009a03548198c08909b21344aa486b825a2f2a426cbd913610c3640c802900260c34a5695e9126e01ac43591d90a661cc43ad96451b090f4e30b869107a50c3618682ef109a00a4009806b11e628bc1c2891e91e74c4ca62430d909a206401495e9145601ac186484d802624da40cd46d00511f561c283791415041e30b8106805300a448544eb86e62bd2120d4c715c905b6945916f115a2a046328a70805300a4009824102da01ac3ea8ec9070a2df20b6c16d0483004c4c08241005252b4009881909d6266240cc58b1f7a14cc48d44eb89d61fb61b8899a89d72674275899a8fab162c8ec85331d9232cc6c294b5010e3a9c218821b1dad194605f83850ca11ad61b884ea87af0f5c4db916f12ad0f5e35a837107ad1ad64dc8bd912b10f5e39183d709d707d488983ab24525ab445643d79c72256a1e9d33d245d0d8e50f8b7b0ec24da44e096c3263109060148013215a01341208363021a01ac7358d8527de447a1b1c98103de3b241b8897b133614cc93696e50faa0cac4794241941e090449b402986c62bc4096802906c6004c49789d92e6e27b2014c363005233041da83d686c7004c1b183d316f10d8e275801306c518661d594cf15a50b1e1d58691058d13ae00983d3825a21321b1cec906de265a0b6c1f502d909061b78ec883872e449048aa0834742a489840a38c32299a009c90b0026028c12080a300260f4c8ec8fbd0aa6162c29d94b50346070c1e19163103640e401a8053010a0d8c2189186891707d424587ed2cdd0d8e29d92828387)) (q (ReplayFast.packedGroup 6 0x278c03384ad26863e7ca7c91bf28a250ea0acc00d0146053c00981b9026a052e0528af0826b00344ed40a3801a004c05181b50366190c49740a3801a004c0518135028b00346604135835e02944b240a3801a004c49789d913d2279c0d78571225e26ea030c5330c465d5c05b9470802b413c9268e770b86583c9b8400f8a7605049888a7d262617e2006c013002a003c0d980a3001a01ac09a906f0e621bd4030804d0af204343e38f97238220e409584f720e25d2ca208895028a2adc9769474828b2adc96e8ab280c314cc33d87310eb641bc0da858b098a160481980b72746114c4ba82ef079a01840a241358026005400780a3001a04d40a581b3156a056416a838505de3cea0acc5d71566064455b414b836619548e38f1b020e155c3468501025616942428ab50d022aca09ac013002a003c051800d026a04bc03581b3029651d41cd93610f9a1f3c85487a72d5e01348df848502b1052e0bb806b0ca2175a09ac65502ee01ac09a8651179904d603582b6801b028c009800f002a04d40d981b512a214cc398875b036605f40d981b5001a21ac4ce400d8a6619ec8e38d271e364c0c2b18ff3001a006c7cc41358026003c0d981b5002a236c009800f036606d44a88013001e06d44ce80a30026003c0da80150caa471c78d81070aae1a34280812b0b4a12144cc899b02ee3fdc92488768147004c00781b3036a00540e982ef079a028c0a585330269052e05181d3079a06cc0da814b02ce2bb40358da71b5a0e149a740a383a60f340d981b50b165b7c0a585330e5a49b4b7b80a30eb5052e0e983cd036606d40a5820b16f601ac15b8a9a841706d40d981d3079a40140a5c14b1301074e0d981b5041606d40e9898105aa1fb479d4135826a0acc1778b7b00d60f340d981b50b160adc552869105820b0c61b8dad041a52d46cb420d841a0ad46c782851b350b0e0438deb299a3e7c9bb8a9f0d52165a160c1b3036a369c7ac80871bd653347cf86a8856f04bc05f91ff0f9a1f3c85487a72d5e4b1498442b38b160dbc69594b527a504d609a81f5075a34d2105c53305aa162c79d8d0d296a0acc7639759043636847a280871bd6533401b84311c9602c47a080db1c19052e9e98371029625620e9c2d500d606cc0da82b71e7636841c28deb299a4acc551416787ae04d64a794c71315003e007813502ce0ec40a4873106ba592400a8013035e16440c2804d03a6043403586051af64fbc807880c82cf005409a80130416059a15bc36f1e75059e05281af03a601ac5bc836f1b4e2bb430381668417005409a80a5002606bc1da96df16f240144cb42018e5e14dcada4167936a2c54b898b90826b003c00981b9002a04d40b38d4b040105f6177817c840314ec0e182ef0c460c8c55841c395622f1c5ec8bca82cf04d40078013037214ec00a802902ce0f3469a81f516f1059e29d81670b1e17920bec6230645059e0b38623040205f41058aa082fb0b540be416785aa059c0becd0d03ea0aca0b3cb7b17222f64550400f802a003c0b380a51791059e00a800f014a004c0be82ef08be059c1d881490e0210f41ac82d502920ec405281af0b22074c03583852d96369c7998cf7009a021c29589151bce464c7898f0d0b9a3c74161865f1e6d059e0b38015001e029400981af0ba105f60b38015001e029400981af02fa0f340e1814903a601ac1c28da717962f1c3488f59187a3d441ae873b1e2e0ad48138f2283a702940d789968387435c0e18b91136a2cbc60541c38386181c1c2852707a62dea0e1c9b10d6a26220bec0a50e6e1d0a0b3c00f034600540528013035e0ff43a14049820a3c3a007c135002a059c177800f02fa074a007c0490026059c177813503720c646938f1b238e509c619855f00c65d840078bc90bb210b472e4167826a00540b3817d1791059e09a8049002606e400a89f30caa1c041588305009a0e1c5e482d50df634240fe8bc70a7219242104135825a0052024c167002a0f0c096804905de04d415b404985aa012209ac1c30c3204d2159cd0f0969074e6068ad117b230220b3c015002604b401482d500922de41e696df2c0101260968bc9025a2de41b88f3a80532ac41d48b78802b004c00a8049036a06cc01482ef07a20e6c0b385332652188c04388e3064624b20b3c1b3036a24dc0358a3102ce274c16a80bf1b420b047254167870a479c8c288ad27da0132014c013009206cc0da858b0052005415782d502ce074c398853320de40cc3ad867b003a0acc1e68d0d1e760184bac8ebd1b423bd46f581e706563ee2159c1670052004c00a804903a641bc29987310eb606cc0da83d1126e01ac51882b328a2404ca5383551b2e369c195820d1b1d0ace4e183af2799074e0da81b3126e074c5378a6b13a60ebc09780bf032a1f4445890ca83a701ac0d981b5070a0acc1608da682cf004c0248029002a074c0b342c1a8a2529a0e9c2d5036606d42c583cd1a1a3cec0e987310a6641bc3ad867b00c25d6475e86131b41074e3ea81d282cf004c00a80490b1600a40b387310a6641bc3ad867b2bca01841aa86ed0289059e0d981b502ce074c03582c128a2529c3ea8da6858306d40d981d30566274c50583af017e0de472742b380d606cc0da83851ca6369c0438f9f017e20aa0e9c933128e0dec325416783a627545368a0d14de) (q (ReplayFast.packedGroup 6 0x507a07fd1bf0d4e12b407ecfe1009102be2c084c50112003417583d9036606d42c583210b3a03f40c08569015e078440f96d716aa4ac422440afa37e13142c580af25724ac410386b904963f3c1299467084902be2c08529098a162c8069055275a03fc2b4854303b202ba064c013001a0bac1ec81b5009a06cc06489fd01eb25ec54b8b5d28ee3a4a064c04d072a226204ec5810a5213142c5864d201a170c3759495013a02be9fc829c809316042948049000e0b3a051c5ed152d024631595ba810739f47a68e82809316042c5940501223cd2014cd611a7a134c64f4013805200341758737002601240968029001a06e4a368d550385004e024812d002600a4398800d113e352c94d81c28053032400680af03ba004c1758107005218ec5bb8cef1e0608049138083001250ba014c00d0092004c05780c9020e028c0ee80f50c7e33bc03e802881eb04b45bc87c11796265c5d3928b026204ccb7c40c9809204b4475800d015e0124096801305d61cb41ec86351bca06e47e38ced0c561cb4489891515622e9c844909b248605dc91286a1177500a600681dd05d618fca3094af0cb5004e00682eb00261cdc024812d179200a4024812d002600341758b791796041c0648996805301240968bc9002602bc00682eb076a0f3c0d78049025a068c2bf8b79178e265c39192ff02660dcc5d391050286013437a852b1f0a0d5c5d8888b014e128c2d84013809204b400981ff1791004e00682eb28e6003417580f5009204b45e480af001a00a4175845f009204b4009843d03ba0a3ca608331285e45943769589002204ec80a852f28124e9c2ec8e611c820ab47254113a6ee0a62014c049025a2f24024812d015e00340148013823a2de43918012805300a40ee82eb2982044c7c48067178e2ac4b468ba681930eac94588ad109642a48578668815f01240968700809300341758049029605640ee80af0c76496c6aa863519de0934387870700ae013406491cd0e6e5812064d25b0dea0bac31d824d08be1b6c37086670cfa1214b0d80c911a651c49a38e4d251a42149ff40c98aee49144298fad113a15b48fe9556815f28ac057814b001a0bac51880c90e6e05a60dc8a2f2e760f3a064c00d009205640a580af1462243c0648167861a270a057ca2b02ce052c0ac800d05d602bc50789370e521e64b2341678296003408388dc815f287c53789490a3e02ba0acc049001a0bac0ac81670c76496c0b4814907624c4c44f87492c923f54ae8800924e905a65158571001a01240b3925b0dea18ec0a582eb28ea0e6c518876118ce1dd4507866725161b8c45884852e79059e515814b02b205143e481590762003417583ce82b328ac006804902b218ec0b3914b037235520b3c00d0092052c0ac925b02ce0e6c5078d55037228c49c088650a3a288a0b3d475009105660a58135826a28ba0a5c049001a0bac32a94ad28ea0f7c8de814a819318f4064414b9456270c7328a2e828700340ee8339020a4d64026811f001a077417593f3292a196a080c33902020cca057d5370e46215499890488093012400682eb015e1cdc0a14145835e0fd20a1ca2b145a12aca158851138613c45184135938605a451841218956482a07ac1b907b102be024800d07664f8a024ca2b015e01240068121141e1e6409a8a6d0e524a2cb2388b1128a425407a95c3148d04d62b89057146104860578049141e1e640908a6d242a29aa090c00d05d615c408384ab05ba3cec0908e8114dd04861b98936820f0bac37c40f580fe0622057c00d0092028e1da93e28093012405780f5009202bc5158761014612acae08b7a8147573ca154049801a0bac051872d1bca01244e789d1117e22f44e3857109560b742ca885710fa1e447e3905f0c1618ac360868d2485012600682eb020e06e475c804901a621440509582820f028c006872d1bca3f1c82f860b0c5601243e780d310fa214408388d311a22994522924305ba12a48474107ab8650ac2558a468147270c4a58e651455004e02685770025018606980498f8a283a00ac11d0285004e0ee82eb009a08cc37d94610c1601240ba400d826a041c1778015001a004c05181b50366048483780610dea013453a8e9312bd048600980a3036606d400a81070caa003433094a328ea0e6c09a8a7526c21f4c4598af7243a2bd2083c00d002600540518135020e06cc16b8a74820f06cc1d983d1020e3c6c166812b0d1a29d40bb80bf031e1f3c579887d19d62baa051c135001a23a2030d32908be01844724015801a2b7405182ef001a004c0a281b50366276ca3a845f002a257c1cd813302da4ca40438121150629e453b951f0e5250d424e931f14f504868b792cb161a2c2472288d4802b0bbc40f8121002a052c56e40158e5a14cc93680150eb5052e068895f285a13ac7294145801a04d40a581448147028c0b3801302b206cc006817d048229ca0bec159002600340b380a3036605f453f8a8322261a4416e88af10fa33ac53c417da2de18da0b6d43102fa2a0c1ca816c82fb04cc965916f0cda1f346328b188147059c0098159014600340d9817d24da29d437a83950f8e01343878ad682fb2b740d9817d079a17242758f3a82fb29d457a837325d1059e00981590366028c00689d913d226ec05f87c50f9e20cc3d3915313be278425194e12612) (ReplayFast.packedGroup 6 0x3c001804d145a3e0442b887d09560b8466886911461004e0078003001227c42c98013037251b42c980130372003c0268f8110aa42a44258003126e018c052814d145e0bc437d801d13b502969898d552dd223ca031c013001e000c0834013801e013400180131a96011c39c83b3001e000c0049473264a1e240a1878d0abe1a7c36486cf03fa3cac29c84991449011e51786fb1f02215c43e8853113a3eb42b8887f0ada00bc51688c50ce612ac17087751ca2110cab987630eca183430892e68027011c00780030025011e007804700064c4c0b38a30808f003c0018593026a003c0268f8110ae21f4429889d000615c429d8a2d0ce60b847288a310c161d8484f90b8801f003c0048110801f018c02381d1001e018c0a2800902920ec4052811f0ab206b405c89db05be289208fc11f045e52aa007c063028a243c052800f145e54dc42a884b2152276c49b8129003904c60988a3080c7003c023812d02960bc4a398063029b164c0b48a308297018c007812d0b2606e451789db293e24da0a2c0471a4e003c096814505e2052c007812d1a4e004a0a2c12d1a4e003c2c9813507620514491414b876205141e74147872627f2050c099272d01de7ad901f04e5011e00480a1014a27c400480a10292052c0239429116e1a1c05994eb1989011e0a380a10762052c11480090b261cdc34380b3029a14ac0238355046e08fc11e84db0971011e05986870292011c2ac81ad276e354419593eb0c41011e0238077276e4f7c6a84077829201dc6c3888e829b164c52884bd1c420a0c7b8414b80125ca405041478142003c69380a5028a57a20a1d3d504ba577208fcfd909bd0286004811100c6002409680a110ba1eac51689c309564faca354111825a27c2031c0630562349a031c12d001e004e2c98134801f004c3a4812d0e62004c8189033001214b494c81eb0b26003c98981b91d923a6447982252b01003e81987310a5a4a64818800903d60504989800f13b617e408891e9079a25d43fe835a802700240318013014a047c0048013014a27c400980a500c607ec3398fe902861d8451841438026227c05285710dea1dd445290950141004e03181fb025a018c004814300c60024009811f828e27da009c0630012004c0a586f5023d052e00980630a5a1cc43ac860b072628348658691115e21f416840138012004c4fc41478726282208fc3930ae2047c7d1825a828726f41c989be823f282450689ef0ce647f2031c52d0e62131438793a504d2050c2c883b102925d1cb24835d0a260c0c03181852afa0a9419c811f27c9050e0969315206a041a09dc52529bd04c61d789c282273eb43e1969d089a41f2087c17724e24d82083c571126e270c290859910a228c48038a2c81ff1da4a7140fd817e030c4e540f596ae35f40a640c986e604e4965934b0f9a5ac402640af8ace2642051c53f1f19027669987c480374b0c00d91f6809317142e5401d870a48ec8964015875650d2009c4ab0ec241cc8624011948644fc8f5400d9f5a1362004c00d05d6004c00885290b0200240ee878b237e02bc07f94050da23bf2004c00d05d6004c00480110a521e2c00a906f2e5a5d5c398875b003a559c190900f0092077c11d8fb8803b0054009801100120034b5f972d05d603f46714015802600448df878b001a0bac0048d2707aa1604262858b002a43740f084b101922d5419092b10eda06049ad40158a521604262858b0092077c00a83212bce007200ac1df002a46fa00ecf790bc60a747fc8262802b027425694b280230024009800d05d600440ee801d295a51d4b9681b5002a529421e916527e2098c9eb401d801a0bac009800900220f540ee83d907a206d41d98015003a0abc05185330122422407a833127e2041c32c93d6820f00347bc87dc81eb00341758013001200440ee83d9036a0f4400a80a3003a0f541d982af0a66024484496bf069a382c84280f526ee1f7207ac6590225028e00682eb03ba5294a429370802b0ce41998c6306a20d3c1a6803523510046026800900260034175873707b206d4092801120de14cc33d86f50e361bb400a808312f63a4c54b4015810627f2008c04d00220e5407a40118e2e049449b89fd0e06043c74640098026003417580a303ba004400a91bf0012047c02480ffa37e16040ee82eb21ba50143688f14815f077402440098b0214a40ee942f19c61bfc00487d904f633ba00ac529036a0052008c00d0146077400982eb07b20f440da81b3015e00449f783c305d61cb48d28de5244d004617583d9036606d41e881dd285e0f0c004801105d61cb497b91a4815f004c051800d03ba08cc17583d9036a51840ba93ef234a489c01a863d001a0774175865b292a52149f940a38026003417583d907a206cc05780a30786003417583d9036a5d5c2c08d7f0a6606cc2c580890e5a49b494797191bca1d6ca0b80ff19c6559c7d240ffa37e50540a380fe814702bc00985330262003417583d9036606d409281070106028c4fe4131861257dc3778756820f013400680af00260bac1e8839b07b206cc0da872d24da5c64afb810711b227f2083c1251ce60e5416e8d908193193467185b71fc22244a0f40af8026003417583d903660f441e18013001a0bac04480c90b0246fc05784ff0c9a338c3c385b70b7e170c07f96d70d96)))) (q (q (ReplayFast.packedGroup 6 0x1f3c41993c109ce548a224c58f0cba4a3a06fcbaf0942123460240db81c2036c6b640d781be035a074d5b101d2372a221c2dd133110f62c69528885b3acc6ef80d91c6d10ae2c284ec884f0e44524442583ae158c9ba40d791c256c406b8e04881b0e5c2064421a91228aa1afc7bf06be38541368f24881b0e3c51043fd9476084451e43f5865e57448e7426587ce416c2b641f783ee48b2105c26504150646132819083ff0994a7841e184ca07fa050c265014101de13280768167078405943e588be02ca024c0490165033606680b28013002405943e184ca59fa1efc26523050f761328c3887b3099463543d784ca56321eac26527c10f4ea3780b287a3530405943cfa80a02ca1e1cb7701650ed693080b28767495c05943b18c6202ca1d6c2651d290e4e73780b2870f11d4059417582ea02ca14fc29f01650e16132900086f70994698437984ca46d21b7c2651a5907ae13281ea8383070405941f184ca07c21b1c26518890d7e1328c8486bb09947ce40b584ca02d21abc26527950d4e13293b686a309949aa434f84ca3f6219ec2651fad0a5e14b80b285270a4c05941e783ce02ca145c28b01650a4614880b2852b0a54059428d851a02ca142c28501650a2614480b2850f0a1c05941dd83ba02ca0f6c26503d90bd613282f4866b19f405942ed85da02ca199c2650d110a8615080b2864b19fc05941e983d202ca14cc29901650c8e30583e0864354042d2420d904e116a0fbc20d145900b60fb802c863710ac7754319873a5d8a188c48d286a13cc66b42ad855a1d62186c5fd0d590c264af806f131d0c0e181827704f2386471384d31bb10c0e73c82831bad0bbe32f8226830306049df407b830201ea175c1810f050b860c092f4812f060404b42df8302103216bc1812ccd0b460c08704859f06049e242c38302490a160c18126c50aee0c093a8856f060491a42b583020f92159c1810e150ac60c087b4855f0604a0342ad83024292152c1810b510a7e0c09470853b0604980429b8302448a147c1812cbd09fe0c0850a84f70604b27425d830218ba12dc181108d094e0c08cd8849b06048ca424b83024b4a120c1811b1908fe0c08e7684670604844422f8302438a114c1812135089e0c085cc804306040104225a3ce1fdc7ff42118aee53fa107c227042237ba106c009072e02ca0a3c397028d082e7e9816884132aec1c889c8840f14ec3ac420199fa45cc64641ff8302242434185c70ca6490a0fec1fd1bda0a0c78441fd84fe09f471441fb8e72072c0e783b702920d7a0d1c1a303bf0e4446341a3834623f20ecc0b102d1074e14d82730165068e47681cd0392073c0d181d186360c4477b40158e5200520e1c5b3276906e60c081cd268906be0048862834700240598eff04d63c8a0c8d3f32252596c0f64181a1260604480418f874a479a0c4c2db22b9044e08987ca830b10546d54181801202cc1cb88ca82fb33140b9c29d0165047e08f8f2104de3d220b6cb9b172a0fa45cb4169853e354405941679e9e0c74742414d829a0e8c15d414d956e0e94553414590060cf2064c1590ee902ce4f88167019227c41c88b31029a46fc8338581098a14cc0b48145236a02cc044872d238e40dc1a283cd04f61d6c1a98eba828b46fcb8b870f2e0902ce0b483e713e20e44598814d0166032483381b3237e1e2c2c0857f0a660e540a28a8516422c9405381770ec245bc62e92a116362c8c33d950904f61e5458f416993e203240a690550e1e0e5458e414d93e20e440a640c993e203240b3c391166204b459d40c993e20e4459f80c9099a05360a6972a82b31bd43b991dc829b57b4598414bab4205ccaa04143892a1484af591ae826b12541d284e90a7e14f466b84f324c504a61d2876119ad032609480c9028626f4a4e813482875b2409ac13502864634064858103662a2c86e8a91102a26f20a1c0c9028604d492e8a88826b04d459841438192050c54a97250295050e0648143029a2a4406485290b02169454684b116162a3a0a6c0c9029a5c945988151870651620a6c94d029a5c94598414d872224c20a1c6150952050c48b8978828703242c08143208222b49198a950366052e598839113f1050e0a180b30d5e1a1c4fc8de11691050e2548615122d032609a8b310a52160406481432c2a0ecc2d28f1b07a2121436789f112e22cf49f5877082872d049048142828b0e544b64143826a2cc44fc87610e421e2ca5c8930819304d459885812c2a27c44b88b270752032209ac39113e104a60268b31072227d208fc26704f23cba088c1111e1209bc776411184d609fc797410782ba276a075cbe10722293a052d6851741018e49480691199011e1c88069173900761078db8802728f41d789c4801f00240594003801e000c00489f100260ec400e8047264a0ff2023c013003a003c0268003008e0ec40a487392aa207ec1fe85090c6a232c5a5401d80c61abc009890f001e013400180a5003a08245178a312e9a1bec7c0885d0f5621544258853113a21448388515098215c42c18761126e1c8491792f10eea05443a281550cee0a0c13c884501d653b4231805107b90076052800f009a3e0442a90a91096004c4878003126e276c51786fb00390296007804d1f0221743d5800900c6004c48783b100064c4c1e882cd126e288c9f594ec80c7) (ReplayFast.packedGroup 6 0x194010413f858a068a085d4bb2ad10426670877319c9039e2af855d256e11d2070cdc10ee636fa02fcbe7093a2f7201dc0130076543c06584b100be2ca429981b1024a0384286840707ee039408580e681d30e5451a40e7880e3a241ca8a35093a28ca072c12513fe2d9c5b18b6129d2596424e8e8681c3017c25892030aaa219cafa847c80bf004c01d950f019612c4b29805e807712c400481b3067a00ec93b405f824a2f1438b8b6b00be042c746405f93fe5964746403b89fa0eb2009c0cb103e017c07080e901ce032c02f8a210196017c553805f003e14d42c09403103e032c07480e50e7e12c405380bf2412004c15d8dcf28a20e548ed811d16d9004e40f84b1019600ec02f801f002603a439f8109098a14d42c581cd26864dfc67483f322f64de403a8de7160a0adc9068dc703ea2e2a074c0e100be032c258813f01d22f947f18bae827f28ec7f18a3681d300ec02f801f002603840b180cb0962207c07491bf22962afc5fc8bd707820ebc05f80a7027d03a629a8bff158a2fdc0bb8581208a5a3c3e580e90f865a2c83441638a6a032c258881f039a4d0c9948ce902c6059403a8bf7201a48341f9947f1f360adc374959881c3007c29a805f0076032c26680e1031a4d0c41e937f265233a49bc80750b662c0c1018ac517ca28ec022920d014e02fc6e2820f1ba10636070801f00be00ec06584b1103e06345f28abb146a2f9c90181770ec20ebc8a5855503262e020c6c0e100be00ec06584b1103e07340c68ac7147a2ffc5ee8177014e480c968855516da504c8c7875510ce08ca0c9d18f0e5204e43c0418d81c2133400f805f0076032c258881f031a271456295051572309c24e914b07822a741d58f5d253e384a0c6c4cd01c2007c02f803b019612c440f80bf075e063451d8a33093a0fa48a583c11caa3d74a2883f8831b0ebc05f80a703261f2c4128fad29a612741f4969f148504fe24e8e5527f6384a070c01f0a6a017c01d80cb103e03845d14109958e02fc5f3814102c604fc1e08b8b268648341d482bb1ca9038655387610e421bec26696810a3213c48f6922b1072152c0bb84f509aa28d40c683e719d228ca009c4b10d16017c065881f01c2004c073ca37157e48245fc401381c2017c065881f0026039655d8a3524122f9a009c0e10962007c29a85a70aaa2ca402f80cb103e2a9c37d851901ca28f400987210ec223dc26140e582ee029c7d392df020a0424331920d24310386594805f0149007e02f80cb0962207c0db8b290d162f1400f8bff158a2f9451d89a92d020ebc053810d021d007e07280cb00be06dc59484b10d1600ec40f80e101ce007c2d685552aa9039e0db868b178a0264a289399102653349a183f90df6039c14481fd157628d43e389a083fb0aec3af40e7935e087425c40e185da038404c9399299a0f4c38b8b6b1b0503864d99379085a03846e180e71c650386070962481cb12c402f81b7067a0eb427e85ac80bf12c402f40dbad9e07f201dc4b10076017e004833d075a103c9068286807712c401d86cd05fe007c04c85550be900ee258881f00be036c01d809928a2033469184e4807712c401d83b108f900ee287805f01b60394066800705424ddc27e803b096216b40b781b6821328cc0848bda857745dc24e8a3314be04269048bdc81cb12c440f8d2305fd036e24f84b480bf017c2f093490962073406d82bb006e57f407281091f3e57ca084cf9b02123a5a15dd3490962035a072c4b1039a14cc17f865f0581036e12380d781ae36e423380da80bf12c402f40cb81ca12c415d805f8132032c02f82c889cb17d41d8c555003f169400f85aa8593219cafa40e581ca0cf42588287a3f211fa072c81f24fe207c15d84bb09ca101c1c883c50962095c07291bf05fe1a34b3b88ab115e3eb43f582c9041227348ad8a5e81cb207c15d84bb01ca5a1206dc0db1af1039625882ff0cbe1a34272840701ca2ca428684fd05760f1440f81cd036e46fc1c883c52536580c1d88ac714aa292c05f849d1c910396272840705760f14258881f050e0bb42a18ed3077e11fc355962901c913a625882fe89cb12c42a1847c897b01b424e83e9246236e21aec69d03f10aee40f84bd165206c415d81a106ba3b4c26dc391071e136c176944889b7021c26d95771b59137eb9683c289b7021cb748dac857712c425e92030aaa504c2ac91bf165206c4299881f039a11fc7cc847d0d1a197c287850d035a0e6c1fb83910762252452a8a632c1a292caab87b7093a0aec50643b18ec21df44558fad07220e343ab82af0dea281c5008a4314050aee6d782bb010d0d7625892030aaa46fcb6e8639080e20f49a1835d0762599225ec3910962207c25e8535036204f42d3868b0ab2466c1cd96852e4e28c4261d15520b112f61e280a5072212f4aac9458897b207c93f418d8a461c843b085870af613048ad883920e2205c422818d23cd03a6b5a8ac481af035c07444b995f2127457d44b5ad9e3d6a24fc6590bb60cca24cc7092d8d03967b18dad01ca385a1fec3fd146d0bfe240847f09fa4cd217ec4b1237e0492000c7e50fde0bf417f80010b5e096202ec08f00ba0082233c46711c236e2241cc13182a15a223acd471a8a15a2233c8e11ac90bbe2fb82ee88c70acc60c42078e62081a22fcb8700d22842226c0d310a2)) (q (ReplayFast.packedGroup 6 0x2bf41748b0e8403020c0e4850309f60b3c21c843504020bc4185831d188e08c478f86d128023e4462b431d898a057c646818714510c2e62d815f1a110bc610084c5009a13ec28182cf086a10e436b824505f108c63b98c54840313ec28182cf0872178421a808308260e1410086d7063a0bc404184fb0a060b3c21c85e1086a0e1410086d7048a0f841858230863b0e141008c5b07c20c2c18e84c687c31a14149826d19e10e161668384859f020c1ab958b059e0f841008385870a057c62d43e1898a28a2167c08306ae562c00184c5059e0e145e043cd82be3134116821318a6308c62143858402057c178435f98aa061c64c4357898a00a45d78d5906ab0d1c22a834f8ee634ea1a3c77318b50c7669d8c5b12ee057c4058201050a33c2185c397063a131c185828318b50c76262838f146d0c2e263828305e330fc2698c4e859f32740c38c5a857b0af464e831d1a510af618f832719250aae36586251955020e26284cb2abe020a118c00905f1020e26484cb0616020c1d8421f854e32020ffccf104da317a0f8cd5904f234320f6cc4718860aac61d41b384da099c62341af845a07f20c8c22b03f904b602689a507222502007c2450eb50016a92897c8007000c9ec8008800706bc0078009070a000c364821e8007002400781af043e06bc0078e010012003c0d781f1070a107c1e682f108460b3c19981ed000a001c11883e10406195c0ff86d3069e562c36a843707a60d5c096941d07c6001c004819100062f240d994511df619046e982bd1b9904b699391bf084e04b41a38af084630f8410186d32b161b541ab932d231e0cac4338355019e08c421682b9072e0d7a216cdc91ad508c66f78df11bea35a41188d1a884f37ec6f98e12870b00240d7841f001e0e141e6821e870b00242118385035e003c7008e2b057a385a0f8c1af001e07c400442cf859e171c19944238012179c0d7800f03e104b609684a1094e28fa20fc009001e5b42135c4fb0a0a33c43ad826704d61b4c31d8c8f197109a62de85b304d10fce08e974e86730ce473683b087db0ca4a5e42698a5a09a210dcd2504363382032c5070a06132c03243d59c3a09b479443d38bce01040f6437986f237f41418f2c86f309bc1368e2286070444004425f8cb2179c19941f1a7ea38020dad52513fd007e0da800907aa049402683792d9e0f340d9817d0606007c2f581f12c9a001c01b80d704be16842e1871487633b9c0a3800882871a540a143ad875e0eb2089c17702264d821d6c4f110a24f242a0853f287d0e9e2b8836b10910e1e87b91ef0ba50abe9ba85630d3e3ea423d9675055d0dbe220848907460314226819524fa13d4ad4433daa6e41dc18c432d825e0e9c1e590f31002200c2a6907121525af43bd42ad8ed61122134c269055902ce17680b2860f125c18343138922151a177d36f03a504ee099813a85bf0cb40d142d1862656da02ec1cb00b90b160e682ee84bf097c004426984d2068a160d45f0345073e0e786ed044d0aeeaf88422856f16dc16842af85be0b3a14cc1cb2bf103fe07f93c281c717fc7fa40dd84d20dba06cc48d07d2036407180dd23ae3e8207cc0f907220a64157893d127624fc24e840302510abe14c81510a6603e415782d907220f1415d82b7091a1a5406183a52bd650d43d0872901e60b0450942bb872201b478296f114ae285c1f4873125320fdc0438db4855f0a6407c8391149a0b641c896f1147d0a660a8853301f20e441e284b101962ca40db833d0532233c3b0838d074a0b641d08a0309b628540d0873105fe1a641574299872203e425880cb067a0544901855528260f1414c838d071e280426f89df0216021c1624299872203e425880cb067a054459483c500da127414c8db91f960f24b51921124d63d0470d86c905fd054607c8391057612c40658151067b250449e893b07d212749918f69013e54641c34299893a3d4a0c9c21f0531054615d84b101f20f1419e81512d9a12f40c9433d8722054452942bbad520e4449b83c51946029207cc391057603e419e893f2652054452d433d878a49cc07c81b70eee3b4c19e40f9a6520e3475b927303620aec1c886af075a295c52d89cb140a0e9c07c43ad871e49cc0d8876121ba15542a9853109661ddc1c883c50b16032c7cc8edf080e4aa4a09937f0976580c96194512c421a34a1e92052c1627ac39a825d053e33a41c3c04502d10aee93984b3057606c43b08777072212ec23080fd01a2396c246814b13910aee1e283a50eee4ca415d4381891a396a19ec4b30a62101c86e85551f32588495480cb24e6068479e8f271c2e1b34364826d2a4a0e1c41e42c1a5325ba20a5c0c50d2a052a06cc41f01b215d2150cf5b0541084608e84990b0214d4798904529660cc4834965a81f31d848f388ab115e1e9c4568fad0e420c3c29a814f0b0e0e44260851905821bec8c28211085e51948ad913b020a0e041e4867501f20fb42278455022a1ecc3ff861f0be613e40958cb702dd0b261c0945884e716ec0e485c7066609ca162c37f1b4d0b0682c83c71ac50aee1c895bf1462029449b838323090ade5ea839114810a261c8828781862e620c6c18d14790876678820f84ce09bc68141fd87922b9a085c10b07225bca0c9c42717b506361c8839516d9058e4d589a3133e1d843908fec80cb) (q (ReplayFast.packedGroup 6 0x42dc6a68d5717463c7cae9415f81ba020c02781e903ba00240128329065e0724262817319e2057c14b8d571a06349468a83c9035e542c5b78d450c520cfc6558c1b021105ce06e8083009e0774004802506520a346818d251a2a0f240b98adf19c105ce28184fb18c22bb421c415f81ba020c02781dd004a0ca419781c902be05cc63080578a0613ec21c805727d232a20b9c1c9010600941978329009e077406e815f001205cc63081fd045a353a0b9c1c9010600941978329009e077406e815f04ae05cc0c18f1f040a341415f8c6c8307020c06e8025065e342402781dd0012131428284fb0eb227aca85415f8012057c0c1819119be07f20c1c50509f61d642628cf71a52348466a821715de1bec57a415f84ae05cc0048f1f02be10c40c1906319ed060e0c882a30306310a0c8d6ab24be283a0c1c3c90546336c66e8451172d057e874800902be060c1c883c92d56283a0c1cae716de5aac19f822b183d057e67a887119a50376041804f03d20774004802506520cbc20981c90a0a141c1488285052633c406e815f06b601746928d1518aa338419f8b7315ba088410c8431185d057e2fe8cab0d9a0be207dcc4d00ea347206ec083004a0cbc0278293050a33c4148841301ba017407d40dd8a0613ec21c8083004a013c0ee805727d232ca02ec34f00ea0d1a027c083004a0ca4197850309f6013c06e84392b1601741418083004a0cbc194804f01ba5b3c07d80511fba33c206ec5e101b903ee04180251a4a0ca468a8ce1067e1414283835b065e140c27d84390eb2088c6a2824304362b8a02ec083004a0cbcb67823118b5013eb678025009e0f4c02e8c5504f2311a027c50509f6020c012804f0a0610cc21c96cf036633c402084cb03ca52a411c81b903da017410f8c8880bb09dc1418d02809f5b3c0d98cf10a0613ec1b18435032207c2012c0830a06141428384fb040217ac195805d009e10e47d9802501f64d2463783d9043a33dc11d863f000634dc1ad899b241e263207dc02509f6140c02784350872017407d8c4703660a0c67881911a0503ee27d8503009e10d421c86d7048a0bd4012405184de09b462a40258106077400482010a0e013c7d9805d06560c3c0129349294233c467b8c8d19ea308469b898d12be0e441b4815f05a10096283804f1f6601740128285051a33dc6468cfd1a06311c69b8455030e24f2012c5530ac2020c0ee80090402141c0278fb300ba0cac18784130abe15746788051052608546258c4d187e120c01281552902083a028ccf7191a311c69b8187126d013e02e808304020cac187804f2b1633dc6468cfd19ea00bc02881dd051a0a5c6788c47011b061c107405184020174027958b0bd6140c28284fb07ba0d8c11c8433199e0f5c682860919120ae4678404f80ba08042f5804f06f6340c10e82832692311a027c05d01060804195830f082600240ee804f19e20a149a48cf7191a33f467a8d03188e061c013845512ee278451a881106fe1ec4738404f8826020c100805d03ba0cac18781c9097e071412c94a11bf233dc6468c1119fa33d46818c6d01f600bc1ed85d5011a1e7c3f387f11fb61e4c42d830107e20fbc028804f06821b9426884cf0896153c0c1820e84b300241878413042a312c6268c0f187e313c62a802f041e0e440c18b97089e112c03384bf27ba24743d1420f8012083a10ac009061e022c10a8c951a7234746888187004e193c12c8a2113b61f9c1bf87ae842b0024187802b00ea0d7c64c8d251a2a083e51089db06fe0da4738815f80021eb203ac80b12ed017604181c9059a017410a8cf100ea37e40af820f03ba099c218808319e20b3410781dd00120a9c1e4951a854f0b545734267859a057c10781c91bf2099c1538c7885570a9c63842678012140c282850709f606bc1538c7482bf099c14b407581060804195821519e201740af82cd098a14142838c4d187e05f40d983c9000607745cd8a2115ce04341e6822d131a0d6c62980750731085602e808302be08042f585030a0a13ec9a48c4d187e085462a8c89051a589c1ee84330472087e1eb8608842b313c01780830826132428184fb04f217540ee821508663144162844f18ae0fbc4079622842b09e400483c90862314c35b822d203627742598aff188201a40de405d8106057c2b0855f0aba140c283855309f610e421a8fb300ba4d246268c3f090608ac1e481550322315413c800903ba25820c8c6d1280101762af8561010633c42838fb302be15742a9826703ba01746268c3f090608ac0aa895e80bb020c678826703ce077400482010a0e3ecc27d8503086a10e42f581c909960a5c155819100ba467410a822b0792087c4b08155193108561338009042a335210fc22b07922c043388be28323020c678826703ba30dc13380090a06141428384fb054e064463a420185ce0b3c100934919e234240418267052e07a40ee803d0392140c27d821f087210d461a82ab19e2099c00484cb054e320402e8ce5042b085457382e915e5087e17382cf04024d246788d09039237e410f42e784020b8eb678290859f080416796cf052e1dcc68142cf84024d246788267052e0b3c3b984c6859f080404181c9052e0a2c0ee81e9059e37e467882a71905037e06f8d42859f0024262850309f610e421a82ab059e0b8c1738bf4859f) (ReplayFast.packedGroup 6 0x57442ab809f206e15ac02886f5003e0194b2a8cf300ae39cca9281b5000a2d845b1938916cd015ead680572cb2110c26c851b10861e7416e86b080cb0e6c1dc883100ca56b402b83912cb2110c087957e80cb39cc7734041810600042ab804f251d00060418001009e020c00081d30542024c947876b04c50006299872d00021d6a014cd17033e06da000d26d0bd6000429985a50106002c00f858f053a00a431582c3045201040be803d012a02c2020d26708e2026a014c02924da17ac00585330b4a020c00f872d08a607ac1da85bf05863ed493390191f3d00a6936800b0bd61c1c299805101063ef42d28001065e0104113829d0bee00a42c7806526650096012830880830a742de876b055a0b0c0cd916b058a05f401e81b704fe05ba000c08324da002c00f84c92ba640842ee8c87058a5794020821d03ba0004b1d40838a66007c3074065acc206da02ec01f0aae4a749474051803e1cb4299800900a250440f0405180120f7c08f404f80820bba026c83308dd010632f865303a500ae0da952516c62d6cacb8a988053163c0cf82ef266617841614025a866573200ccb9f15ce2e5c5b78b99050e122a005c01f0a6607340e4800b0032183c0ec401f803e0f142998ee9047e549200fc01f24ba00a400f925d1dd25bd200fc533003e00940048003226a0f7cb678cb1058208fa012c72d0a660094947878d0aae450c68383b8804b408436586cd23b206dc12081cd04e60f9200fc02b0e5a14cc04491ab0d361a5c00f80250d8a1b1ca08903f23b20a640e781b71062545a012c81f003e4bf406883b10e5a00ac299802507ee010402693491cb2375472f845501d101368d5869705de068c299804c8083068c299804103a6013614792908083007c04481a30e5a01040db929b009a05f414792bc809b537446b903e808346ac34d81a30056207c39685330b1e3ef48ec95c90aa609ec0be903f16ae537420895d72e5a03d4289401f9a2e002400183df2d9e0c0c0be801f2b9100ae396907480530ec4013c395144100963968581068a5a945aa81a30565008e2628023009a0b8c262802500462ebc00084c51fbe5bb2012c02b0a06157436a86c908f63dbc01184c501bd008e0118003004e019401185e70526009402084c9098a09ac3894025804a13140008fdf00510106011802b85ee0a4a013c02305264e840ff402580460094b678292804b008c14983d303fe08dc12282930a0614140278c88804713142658023004a008c26280011fbe009c1958028804f131401395d10045009e15e83b0804b010419481268047356426280011fbe037401182371fba33c4028802529860d1c1a78fdd005633c2012cfdd19e208dc02884c500023f7c01280270156313a013c009098a00047ef805d00ea32546888d1d004e083a03ac4551449017626280011fbe0e440c3816d1929009607380828047009403a80dd00ba022c01183468117010426284cb065e049a015c02b08aa022a011c4c500023f7c1aa812300460a140458cf080bb01d406e835105060d1a012c07501ba090ca61805d0ee6009202ec243011a530c26280011fbe0a14678805d07d60fa41a3808b81160024b7380ac811b530c26280011fbe0d3a03ac4c500023f7c06e80750486020c2f5875107ba55ec1878cf101f6313c64a8d111a3a009c04640fb801202ac22a85050a0e0d6c07d8c93030e289207dc0fb0722061c5c08c8b067e324207dc9e1146a0da450a40ab801213146268c3f189600bc0b68391041d01d62ae8553098a00047ef80dd0ac2157cb198075189e313461f848302aa3a4203ac0dd098a00047ef80ab01061bd4b1985050a0e0d6c0848075192a30a40aa8d1c80eb0a146788009098a00047ef845500ea057c0ee824501f627ec1b2415f898a057c4f08a35142a01c41b48c2482bf0e446ca810d170245d457d4109801258cc26280011fbe039c00281dd0212115449e8391134104266148cdb1a3a08644af40fb9a3a3094690841901f5039e2f5830f2bc902aeb1985050a0e0d6c2b0855f0aba154c073810902be0cfc0558283187e055424140ab898a00047ef8935130e511c0558c4e82bf0a0c62641098506312a073c283188503766ac829100ca09bc6784065852200f40e48fdd012621841a985b506f60192041c4c500023f7c1ab405785b20b745fa404fa3f21822012cc5b0506355a000cd490106009419780dd000248dc0418025065e000402b86670ac2154c027822d0456084c07381090bfa469c091c7731869013e041804f03ba00245738083004a0cbc00083c900af1dcc694400181ba020c02781dd00120094194832f098a1414283815f06b60004678828d1aae340c69283c900ae462465d822d045635143eb8c2e80af0374027800119e20a346818083004a34941e4832f1aae1414283832902be0d6c0ee8009098a43846a98057197608b41868d4480af0374027800119e20a346818083004a0ca40af85050a0e0d6c0ee832f09f61d64b158c7a800314142838083004a0ca40af835b01ba013c0ee81c91a1a000469280571e3e418a000c083004a0ca40af804f03ba0cbc18781d50736141419d80090082072426284fb0792000468c81230eb2344c1168cba82471414283835b0bfa3fbc15540018792002426284cb035e2e6c00096810ff2048c0a7838b0df6))))) (q (q (q (ReplayFast.packedGroup 6 0x3742108001014a06145108115131a01045cf92ff16de0edc39c928502a50106001898d00da288447e8001014a207c5cb8b99014e15d45e2804116de0a1c2a241158006052c0d88115103e2e5c5cc90ad014e121c5cd41158006052c2918b9f0952185483d8b9705ba2dbc33880a728361c8c5e1944d0b020d9c08a8b4e830b000c06e84210296061400183910002029483d82d9126e01b41c18187145a12a444984f709e643548939100830f207c5138c2b2e1d061600180dd0842000405283910296283c391836d2ada0b64a7b89370362289485692951451060e16c83910a4612a430a944d0ce228920b5c8070631054e03684a90c2a0b74360888110f61ef4410884b21da3dfc5e2858102a50566037810681bb000c0a580690a3a15c40ac8a21145a03742ca861510aa215c425887d0e96283cb87868d031105660018069144205ac0a580dd02b20e442b881830286283c0a4961f01723674284810683070e4406e83b70286283a0b5c003029603740ac8ee9071e0e442b88143141e587c92580b904523674059810682b30e44346869f0ae2052c513848f281e214441680c30e390376001817301ba0edc0fd816b02921cb40008391029654942108a2d094e570c174885310ba215c7d687ab10fa060c29d92812c3a056451480b9180e03cc082806718f9060e001970321d624da06ec1730002052c06e80030722108449b83a7141d037600181730722000421080dd1dd2047a0b9c003014905be0d0966d030105ae07d83b70499059e1d1932a82c3000c1dd414bad6e052a071c5030aba32bc69780e319fd057e43b908d0d85044e2c4936102261f2c3b78cc682bb000cb6c414b80062e520a1c2d90679049e37d92150a3e15c41e390428247000c0df411f848203ea02dc10d00b50456338849b07e613841f3940b0419044600182f301521d32083c003020d00ce01980370541043e00181bc8213368c18b8d7a81fb059c18f83271cfd03ee001802681ef306434d8697046503d60018aa1170e05e45c740eb800628d403480ea81cf000c21040e580060ee2071c25108f9037e1c8806917d503760178a0e819314d40b540bd869a008a05dc563249502deb0c805313ca05a2056cbdf17ca2aec5e98741134102aeb2980868147466483c820700ce04143059060804f3b9ca92802680530e5c014409f90ee226c06440918a66024204dc3d5050609bc6fd4009801236e47ae84191ec100260048da908363d7a004c4170309000e0048397000502566cc82711ae1024e99c898c811b030c0a1408b944a000c5108911146100be19d8a2d000628842c982e9095600bc0de89c3073e022c1b0836d06d60da451881b5014a24dc4ed966d0a761cb48d18a2928560e3c42b81dd10fa50bc0ac95c4805f28b4255800314420ba41ce802f0a42145428e89371452288c09e808d2e7a2012046c00314420f2cad7836113b6474c0da402f800628841ce84ab05d20cec2c988c51192564c82e885310ba215c5188fad100e1eac43e83cb2b5e58dcb99836113b6029449b81b50e5a14ec09e9281081a28a40ac81dd10fe15b4082802f18fa50bc03380f729ea045405e80bb2371022e86f85410145000e0048003144a5b3c33c4083927201a44d34081845e1e3a032ca6107222fda02ecbe50722294a015c48d0055016e053857d111a43dc1f4845880b31cc4b3e85532a1101461d7814a808305241db8739054a5c3cb0e85b526d900ae2be80a725123c04082882324d100a6aa18a35147a28ecb40947c80470c5419883b0803f2fc42468be680331cc4b62400f806e021c04084b30a620162005c5370ea6102411940058aaa1992000c5330e5a007c000800500120bd41ef800f0d66078408840058a661cb4000801f05f2003c005800500464a3c350926d0d4608cc81b839b0b1e1acc3ad824b039e5794305863f016e0fdc01491d90032144c200802b071a0c540828395147228cc51a8a3709462162015d52501ca06c401540298e5a14cc0058001003e0be4011928f000a1acc12580b70eb618fc93686a10d4608ccaf281cf001e40dc37a8485087a00640149525036a2d8c5ad8b6116ce029c41f402983a2436a00cc39b033e00a40b083150055001600f85330016000417c8023251e40440e1903705ee49b4396858f00a2094400c9039000a067c02085530b02017428995ff0e3618047dd81dd16ae05a200cc2f900320ee40db906922960504ae38ea280a314cc2d692e1096d008e39687690ed6094c3ad40058a660004002926d0016007c396858f206e4a3c0cf819b038640447bb802307f65624af282c51e3e0cc46b781688083000400f82f90e5a14cc970401984921d6a002c72d257e1d6a000d26d0016007c39685330b1e014404180010aa6155c2c09037251e0e6c00287070e1a092c02795d1065e1d6c933957d02fa00f4b67933f016207740208acf204a37ac02d83910031016ead68da100af276c035893680830ee441881b71bd60104ad680fd1c6501060ae8289290201ac6bb40058002155c947808324da010400281eb29160ecc00386aa800b14cc396804100ca00042c080830aae4a3c07190370aa6007c2c7800502fa3eec02b805a80cb57f43ad405b81ae1684595405788f2026402d40058a661cb43ad8041047618fc0008581008200f40588ae124da) (ReplayFast.packedGroup 6 0xc46f4205800624a2100c00305e507fe00182f8836f000c0db41fd800622ea0f8c003171507b600188f883d7000c5f341e980062f7a0f3c00316c507960018b8083c7000c5f441e180062d920ecc00317e1075600189a283a3000c55e41cb80062e0a0e2c00317d5070e0018bf88383000c5c241bf80062fca0dec003134106e600189a6836b000c4c141b3800626aa0d7c00311fd06a600188fa8347000c5b7419d80062e5a0c9c003131905d600188fc82a3000c51a414d800628f20a3c003125504960018ac0822b000c561410b80062a72080c003154d03f60018952817b000c1de40b580062fd2050c00317f5024e0018ba280eb000c5cf401781260b8c001840d012643747f080170962480c00482ed1802052c083806f02e6186c2d28535010e36c46dd8d73001e01d2049c0170962002437140178962480c86e80170126111c0508247048a1c9406b40a18bc2191caf985fb0901024e258920108f9009e9c5817c802f12c400b85a50a6a16ac3668009000606dc063938b0e4a05f200bc4b10b56005c86e84b12406162c009803b0332150c2f0941308f6191c28180a103b9005e00b90dd0962480c004817d048a46fc2d28535010e5b6c00180090216038200bc03d2775002600184b100121b1404982ff002e06848fa40178006009c00480170c7603f425886c505fe46fc2ed86d322ca05d412f81e3016a02f200bc00301fa005c00486c50962155423d850d2826024c2cf96c10bb6191c3ab82d7081a0cd207ec4b1002e1554a0980090d8a5b0417f85db0da603f43238101028e0bf40e096531df5040600486d309621b1417f80932df6155423d850d0b3e040461681928203002436284b11f920bfa07ec0030962002436282ff2df61b4c07e9653002602f401340fd80121b4c25886c505fe5bec8df81251f9202f60018193081a077200bc4b100121b14b6082ff0bb6169427e853510ce005c0298087244e189c1238339039e008a00bc4b100121694362853524065b048df881f0006052c333800f2ae20ff40a8960d1b59003e00181008013207c258800f2686052c8df9519002e0b3436482ff012609440048003237e0534ab896532dce2f049c49480812716b42d584fd1ed5005e00784b10dc2005c2aa80930032508c12a8c328127000c00b8557001e03f404984b10dc21a7432991bf103e179ca7e822706660efc1dd80270de6079c1fa818101ad005e0018093103e0efc00b84b10b56024c00781a12b2a035a00bc4b1001e46fc37085a509fa14d4049869d103e00640fc8003103e064c1dd8017017903f60e581c90031024e001809309621b8434e8ee9081a0a7a049c003001e4d0c25891bf2a32052c00486e1103e04540a680030ab2132425891bf0296207c2c5965303463fac0ce81a70b3e144c39a9571012603f4b73419d8a0206742d641a38ab215543ed4115801e4d0c25891bf2a32052c00485a50a6a000c40f957102035b9ca4080fd9782016e24e805a8033217c1278106801f003c07e9595003103f6b678324801f12c40808335064a46fc41e800f01fa421404382ed0dc21aac0c940fd896214d475a85a502ca155419c80232826073a007c00302020c9425891bf107a32fc40f858b0392562c01b86e10d3a0a7c264800f0a6a594c75a85a502ca04540298feb010a582c0ee872b0e6a1cf41d883c1186203f208ac0030aaa00dc23e840f022a0212007c003001e04560ee8026820312c408081152b16068c3704115820204540d1c653066504562588114820312c42f38101022b0bfc370942127ed04062f386c904c1006625891bf107a5b3c19a82950dc21a740808eb5255a0f9487295d5022a089c0118019060a4eba080c4b1237e20f4b5140ab896246fc37181010bde20f4055819f82d25b3c17692ac815712c406d801305da02aa080c4b1237e484401c8f9f2832014c0b481b9020200ea031c00300c5066e0018a3d00d22fea0c8c00329a2289a0c4c739029245ea06cc07f029503161d180c509261a4c6db81950b7249f427a854b2b51014624791f0809b01442a680c500a25d9466185490f9e13cc02640c981864f4494940ad80824374032c5572049017602e80c90159017602e80031476029c06c84b10d16019496f9273029503660018a3b014e2ff425180d90a62509425684070aaa377cb10847c81b3000c51d80a70006052c8568de300ca4a7c9ae40c980ba000c51d90ad00ca15e42358bfd24e6052c01580d92da62ffa056c00314b60e445f7405d80060172015c00300822a9c0018041015a5b6485681850002052c0bb819100562f941898b810e7248941088088815b000c40f81850082052c05681b701922e6400185351b2a00040c48065175e0c4c96c92892aea2e120c4c00303122e5a064c003103e000406441918006207c5cc40ad8006207c0c280010082052c05680c9958a2aeca828abd090e2afa056c003103e06140a580ad17be2fa405383e91d9e4a7c6f140ad800606146ca8001029602b45fb818917c902b60a58403030a05dc6ca804106261d0405692d91dde4a240c4806702560414064812c815b000c40f8001029602b45c090f10e725bf20c4c0a71e020fa44119502830f03fc04441858006288208ac25502ca0ce206ec3b702920bb40ee825506b20ad2052c0032cae06a2020c0030296)) (q (ReplayFast.packedGroup 6 0x64c05b80db01aa2f0c02080fb0b02026c08e831b07e5035605b80db049a03a40d896d4816f02dc0a580db01aa05cc000824d01d204f40d882172e2a02e407082c7020d03a61c880e8816f036c06a8173000209341c880b701d306cc4ca8012816f145c06d8001072a14cc2bf82dd049a0e4409e81b1042e03848898691115622bc05b8fad10fa33ac16f80b103cd03861c88147031a07ac0588ef103b102de05c84a905ba0e4439491130ec20b1c45783970d1e041c43e81e102e21afc0ee8667016d035612687230df603840a58041095246cc30a80d5176d0386126911705ba036c35780df049204f40d8824f07620644b3989d7095a4b3c0ff939c81bf3bc412740db808e093406b916d01cd035e1c88100819b088c71a40cb81a641c43be877b0d1a13dc2778197087e205a05dcd0b029502c609e966d1f1e420401a8180815702ac02040a5895a052a027c04119e6180c1db9311023e14e40d886f702ca013c0c484c90ac2092c05286332755013e8088e0907da403c027900b03fd02ae34f80bb03ad026629c87390282163cb87961d204a06642ab855f03123dda04ac53309523ff2047d39b224a5a62043c5390295021607d800b008101e64e08391021501de37d8bc280bf07141c88a5880bb020c07e4031872206740c981a3014e128c3388373072e5b2c0ee8bc3038e209c22d80311df1016e097852106fe328201fc407029500f630586152bbe052a01dd45702e500de298814a8053124c868885123c1009e0e883911395009608e9068801718e460c872d0a6e5b9407b870d001616f41614021a8722f1a00bd3950229004e49e83910379003e03b80cc801329741c881d8800f162c1904005800e052c0028017001212c401081690026594c00740218a62101cb1088f0801f001c0a58005002e00240078deb26ee0a8401086cd2d8100860048017000a543c003814b0a62101c2588433107a17a4055400f800e052c0028017001201f406d800e800f104c01080cb000d008600280170012067c0e940078826001c0a78005010e005c00480272d460bb415040078826001400b80090962001c0138021255a05a4b298012804301e4007c2ed0199001e20996a3010e06f4150849d00790016007869d000a207c258800709fa07e200ecbc502e60094b4086fb0e4200da003c0210296003c34e86992a1e001406581cd002e002440f84b10052143c2078479007e567c36685a50ab200ec00382ed0026008c0838c33035a00741cd805f00b608cc070405b82e6148c30d842f1789001e0a5820b1bd20a04003841b082a0fe46c5827d1ae100ee01d8004807f003c00480170d320bba014c00f0962001440f835c8043003ca878017001212c4203853129f250f44d6803f0541003e002800f02963b7cafa910c801f0014007950f0962480c065801301362f140b98009103e009439096810df65ae401b400f800a004c01d950f01960734004881f096215542ac847b08fe5b7427e850f081e02640a5800f165201740d3839b00523bacab5811b004100a62918bc5004a10bc014860b0c361b741768106804b05340d9805b176d003e2aa96dd029612c423f856b000a004ca8780cb0012207c0d881a10db21b7c30582cd001e18ec0128dad043e014e0c98bc32712093a01ec28105d9003e5e281730df62f140b980370e42003c0a64037a5823c3c1f481bd021a0542002c4b1237e005c00481690962001494f803f080e1af2011c1590295001600b800902d25b3c01b94f90296005c00481d302d212c41768b57020e01bc01e92030aaa504c10180530d9a17742748005039e5bec01140538db2007434c849d046e08cc1d8838d01d100f6083814b02e65b6c3fd4037a9f2052c00b800903a6038401382ed02b1009e00b800901b5005e00484b1002e1604022803d004e052c01b8053010a023c176810700de038400b8581004e052c258803700a60024022803d010a023c17681072bde1554a0981c9103e025436c80fb049e1a64119815114a60b2452a409580a612c400480170b02011401e8027029600dc042808f05da530cae885eb020e01bc2aa941303921b343238005046604241d8408f8402091404a408580a609541424053806e00f4258800901ae37fc0be4037802e1554258805308fa103c01b405380a600de01b8027001212c4042824704861b8a013c03d002e16040228555001212c4203853124325b7421986cd004d00f600b8581008a155401e9219283253e201ec017007a155425896cf01620a44047847f08fa1a6427e850f0962005c2aa94130aa60724004858b0dc6178411380fb056e0774583409b836254ba04ac09b06f2105420d80951b65000e00180de8053000c01442618006520a12fc00329a1020e0018082803f000c00f42598006117a074c00301d1017e001805e82c7000c0b1418d80060632104c0030411095e0019606808f000c0234255800610320b6c00302d9094e00182ea84a3000c232424f80065b9a126c00324bd092600194808483000c563423f80062e2211dc00317d908e60019694846f000c4674231800638fa117c0032a1508b6001957e8457000ca90422980065412111c00325f90886001956c843f000cab8421d8006241210dc003186108660019660842f000caf0421580063122109c003124d083e0018afe841b) (q (ReplayFast.packedGroup 6 0x1d8425991f3029500b600184610012005c06880bd072200b41d487c50f9e20cc01981eb0d2a4c2a019c0c3091a4a4c72a80318966052a016c00302ee030c1c881e503e215f422086950ec210ac8874027817a030c03c8209269a2e9200bc0e700d2000c23083910446005a00dc6952471005e087953c8013006c0fb4003803607dc00b814b003e00b4018805f0006002462c80268063002c1c88031031605dc05e803304a231640f8403383164dfc08387f503ea0ea401981728063002c9bf81070b1a14e402681f5006202f49a6810f1d4232b4a5a4033a6fe101c25786392cf6043c5768ea08063002c9bf810703ea101c257839100c603ac01880a702e618e4b3d807b15da35f46fb403180164dfc1c8819b00d2163429c80eb014e041c1b8873f05aa0eac0fa800b072208fc1ca9185022222b41d881bf109642bc262811d06862214a5a82fb247637dc78886f505220cda016c01f0016005c0a5802d084a075c9bf8555020e00cc023804d02e60e44092851f10de00c442a83b11096440c8b397111ea901361c8825900f100ce005937f020e075c223855d25c602e421281731dbe14e41c8818b02ee1fd40f682512c1204ac8bd873304ba5232016c01f00160e4402f80030396084c013811f22d2553c0b9401f800a064200bc01b002e007c01681f7000a0022016c01f0826006c1c8802b00e9007e00b800b00360e44016801f0a4614740b98205023e2f1a00fc0e70722068c2b980170826007c2cc885101a645a406b40318f7605ca016c413003e0e4405081f104821474867401f872201040cd4017802e011c3bb80bd003e01e41d5810f1d95007e07381770ae63a7a00bc39100361ddc0fb800503d21274053800b0826005c0d88217267e42b40f192fb1bb9005e1c8801b0eee07dc00281e9014e072c1d5876101a2088c01380bd02ee45a463f8dcd14321f3c15496cf16ae0b3416a87a71c86041c076828b2391004e05380c8801f12349b9400b80360984005802d072200140078041000212ccb6b8bc3002e07540098019818612340538e21267e396a00bc17307224b6c0d1400f805a001400b8397072207c40d981eb003e002405380c308820064083800f0319006631687a10f4a20b4854846909ce5692007c39103d600140048441014e15f400f800f0cce11744118827105a212c854921300324ca40a5400f83ba0bb41c8800f079e00cc0e195b325b605ca016c0470015008602080850e5a379200bc3910016005c12c808300d2048c1cb83ab251622b48548607020e006c0fb8395076204cc1c881dd05da008431d83c32b66019cb5781bf0e1e09a2010c3b10c0e041c0ee83ab251622b4854884b02e608949af815b228e00b474c40178722005c00d81f7000a072c1d581d5072a4a2c30383b1115a041c42590a9072e006404883c2803305cc05b8f852a96056a00bc391002e06d400a8012802f0e440d183ab0d2a1ca43bf88ad115e20cc00d81f70016006401080170b0214a40e381728043002c1d587290722008200cc3ab0d2a1ca43bf88af10660e4400c8017004350d4075401982e62f0c1b985c0802f4ca405d400b8036005c005800103ee00140ae8019004201e41208209004e4d34394943480430e4401081f103961a54026402187220ea48b781eb0226070a00cc00b002e006c00081f702ba00141c881b501fa06cc00981d5025a0ea40bb87611ce9002e00b801b0722002c4cc81b500ba06e40fe83a922de45a498681b301a604b442884632b86052a005c01b072200645e3820504a204948b7839522d202841d887cd04a642a4107800b0276052a00cd0b510aa42a4290801b07220e2403c8115041a45e4b7196e104820ec41298106802f05cc00d839100322dec4cc8017027245a496d80bf2c121f3401080b4803306dc1c88019000a03441118e3a803306dc1c88031017e00640da8c6901e9006601880bf02ee05cc1c8872302720ea48b487f52c121f3408381b90462212c8578527072a3e541cb914706960ec403382ed03ba182c0f98018806315fc0b9839100f2095c07e90b5270a4ec420288530dea0874082814b104a14ac114820909c612841f3969e8037006c0668bc300620934039817307224b6c05780fc80e7033400d824d0062036c039814b02e62f0c28c85790e460354444810722d21f2c3e68fad10961beca9a84d50e8a041419140d5872205cc5e185190af21c8c10e8209045208ac2518ef1004e495444591030e8a00f601e810680e703340b9801b17860934018941b041245a43e6884b00e5033612680db00620004066934d0722565c04e81ea819b08240008241222622bc43e86910d5e0e441168cea8037006c06d803102b9006e06d8581019a05cc00d83f301c1033649280e08037006c1f3814b0062036c12683910472185404092530f9a209c450845722d20822040c58109c21bf41d8401b80620394018821b01b600c406a80e1072216040668acd036e126407492c301a2006c25692a90ac6111404040e98b0254241c882231cad0336a1280d1019903861ca83b081ab036c2c0803107221abca8480d1044608ec3548e60816f0e440b9926f178900c6018824d0722024c4ca819c806302dc0a780db049a0e440208001082614c40b9839525b62cbc5e181070b0206741d88ef1006212b40c840b78722) (ReplayFast.packedGroup 6 0x7dc92580dd0111013e03c95bf0b26000c0c2802f008e008c00b804f0802140c04b80330321013e1db87390282163c2ad8513249615848cd804f20d25a9c0b94097892a000c0c28593018600bc02380792b7e3e04428882d2e3e11b203cc59300060614017804700460094a92402380ce0284011817300f201a40c280972b7e131429780af00660644a9b849510ba1eac0ab40af805a01e4034802302e6087c90a409780f201a40c2802302e6025c093802c80230774008804c812f3e0442e87ab00f201a40c28067012e064424a8156812f01e40508593011702ac00a407980ce01040268f0b094221743d580032a620612011c0a100ce164c39880232b7e4c541d8808b0082043c83c81ef0232036425395c310ba1eac03c82151faa3fa203cc079261207da045c0a1004656fc98a803d80d254940c240238142050403380170a2a0244a96885d0f5600f401181f709560ba407980b9012e0edc04581aa812f02440fb85152a5a214483888b90059022e027961e804700f42c880a101221454a96885d0f56215440e885120e21cc403c802d071a1d841d8945d012e008c250804c804700b41c8851500ce087c09a94f50efa064405c868d0046582c045804c812f1cc429d801720f2025c01a839b05621df434a8190807b02842c9810f007a41e2050c5930142011a022c045022e0ffa050c02f012100962978024813314ec8344093a332011a048c0030309022e2009191007d00be073802f00921484a96885d100e383a017c0e7011600bc00b811f028605ca045c0e70722022a042c161233500be1c8802e8107030424891d48103182c910805c80ff182c37a86c311461dd203ec053002642e203dc57b24a9006e1d5801a80433fec01040799a0e03ea03bc41307f101d621d814a80e710cc0a54063886a052a02fc4af0295017631c814a80b301f40a540558a56052a029c5370295013675b819c809354e40c94047ac86068a020d56f020100b693f8092803306a41c888c4802f077c0ba400b835e0e4446440098a4a0aea001c3910006002408040038032039c62c8573000600b40a0839100161ce400b814b0a3a166442b887d2882011c0208105178a5d3443f81730dea1dcc08f81f7040e182c3bc4041800600b40a08019001201040238017072205cc5e2816d1f5d011e07d8019000600b40a08009021e43e2020c10f2101005e0058017000600b40a085390e7245ec00c8009021e32ca01ec105220d00b6016801901cd00b61c48248804f05cc0408076803b185c01e401980120e440808019002e00142bf839100ea2f64049800102e6067405384a30ce24dac3d19255010208ba00cc017000a0e440c980750f2e0672004c0090322000c00e8047003203ec002852903ee05247df85810b22178c01381732a12052c26e8615005a3dd2013c581004e2e32019c1890081008e28194da803b011c002801d03ee000c07d802702960b7400c80230722014a016c671049d009e0a48058803b000c02380fb0032008c0a48027005600140fb8397003a052c298934329f254247cf96c108524ef42a883928057052439c81fb008214c4203934329f206242ad85df0992092c9254027803203ec00180270206011c0118149058200ac39c8041076e33cc2988407035a329c2ad80c71f9a096c6ed402b800a07dc00e814b1f3e5b040c086a51b0201f47f8401d82e60e4430a801c804f000c02380fb0032008c5e18105006a380c927800503ee05cc1c8883b0125008e0a485350362517482690fb034a046c0c095cb027d0066023800501f6164400185610046052c00c85350362413487d92ab020a046c03380270e62572c058805505c1009e0fb839102e62f0ca1b819c8033011c002802303ee052c00c8105004e2f0c12780a70ce20e1a013c047004605fc2ac800501f6000c0a48fbf0a5207dc0a58f79171a05cc26e86151c4a029c1274019808e008c002801903ed008e2b285592962509200cc04705ba03ec1c8814b0082064c04980192e2e2f0c9c4819c803300140fb8691072205cc0a993b30296541c5e140178012097a00ac04110ea0264091400980120054023810e802b4e440048046802718fc0a5400f80920bba004c24f0012003c0b9846100060e441ca83b1002a052c06180a700262c2c24381630386084487d4015849e005425984610031005677881f6801f093c001800f1de202b4130400f801205cc1278391001e052c0158ef303ed003e127848d08c203441c882231cb612cc12783911de201d2005c3910125002612780030186029c06f81f72e5a041c16a9313091a008c0a580ef227a420a001c3910016000c23085850012005c061800f00560004b6b84b302e6594c068838103ca08245d781390f8a1c8c0bb87f5098214643e6810709f201fc95a400f8016000c2308009002e0e4401381b1042e4cfc2bf801503ca07c4585800f02e620bc833802d038100560058017004e06c409e8003072200540f5876106921c7c45781071066342cb39814a802b002400b800b0a6a009c0d8857f0006118410b933f027a0e440538015215a070c019802d105d00ce24680c30b164a4ca7d814b080212cc8b88c5102e6144c37d88291c3d00b624680a708822094a81845d07ce199c1f4814b09661d7a013c00308c2002400b80d1005a01e41208209004e)))) (q (q (ReplayFast.packedGroup 6 0x38da000c0070036024400282e9000200b43b083a1008e000c39888b9115e21f404a4003809a001404882e9000200b400d800d0ec20e8402385330946592c0c8803f01f6000c1bf8107002601f403a8073274a1d7402c80448007001404882e9000200b400d800d0ec20e8402387310a66000c2c5832d1a3e45f4020400d800a02441748001005a0134034804d090a001404882e9000200b4299801b1e0a011c39887610ce215ec45c9071013d001e0488001005a05cc00294570035000e0028001005a006c00381730006515c0c24007803601ac083806d002600dc00395bf000a000401680030d220b740c2821f207a011c39887610eb215dc45c92050dea22ac0aa800c800f0014000802d0036053c001818500da015ca2b903d02e6011c00993a501f50016048800703ee00140c891bf0062100c026848d000204a4016400783ee0004016801b029e03e40484001800600040b9801b029e06140038041036e05e2003c18505b2006c0008173000e56fc26285810a52007402380ad0066003a00ec1c70289001e0c2800102e60b6400d83830df60e3c00381850036149c02382211f85001e00081730df6006c1be83b121ce041400380ad0056003e0fb803d0321001e266800102e6005c00d8067240e011c1db800703ba539c679823d001d001e00d800102e602b40fb817b006e1ce40a4810725ca185c27a879b0322029401f80068037012401180e7002e00740fb801b005a00140c8800102e6000c0c282d90186013400f8025006222a40839083106e1eac07880a901660a9410c94f500ce20bc7d6915b2a4a213cadf4025aca6516a00ec04d00720244024802301ce006c016800102e60094023801d009a19c400f82e90d8605ac44140258092008c073801b005a00040b9801d009a14d40138671003e010c01a907b0d1a000c16e80410d76061405f887711020e8c1c680d30f52038c1d8819529ea33ec27a8067007e107401295be80871ce40248141003e008c073800102e6005c29a855f0112156c200803f083a457c07f95be806b01240a0802301ce006c016800102e600740268535004e19c400f95dd0736000c16e81850d86038c1c68879110233ec1d88fad1042100401f915b220256fc033884e804f012401180e7009a006c016800102e6005c01a8041007a0644052801d283656fc0218027008e05047df818729dd009e33880490046039c0b98523003e1c8c7e08185014e009c03d91608087012401180e7007a0644052804d003600b40008173006a506cadf84c50ce20074020801f0a6a1a3423986bb19f621dc0018060807b3bc402640358046039c026801b005a00d405280399de2064201ac0490046039c000817320f6000c02381850e460db40c1401b8036008c073804d006a00c405281f70322000c0318184803f008c07384a3091a007c0fb4035806a011c01c80410086008c0738041006a011c00287612b46064201cc0350eee012401180e70362026c2ac80848037012401180e7003600f40d8868b2b7e01341f4849d1d9a00e403b4043813a07da01ec0350046039c01e8191000a07dc020809d008d00f601a8047008204e43bb8cb50806490402640398072010c775401b8092008c0738035008e1ddc0b083ab0036064400281f7013a1a440208f672cf2085a00dcea5003500d602680490046039c01e81730e62014402780490046039c01e817300a200d42a580910e62050429a858b03ee128c0318671032201bc3459079195e56fc08285131dc200fa037c0490046039c0fb8671094606c460b804080a300d42a6854100921ddc048803d02e6121402881f705d219c48a5807f14f9018e174964a806b024401180e7007a05cc3bb803500a207dc174806300d30294b25819080c7012404887770046039c01e8173006a01440fb82e9090a0e4439885350ec219c403181b1008204c413a815e80c707dc024802301ce19c483c810500c656fc28b80a30dea2102031c92501f501461c887310092008c07380052b1e5c6401881910362041c0208131010500d6024802301ce00f40b98731006a07dc027d71920de452c8df81070dea0174adf806f010100d6024802301ce00f40b9857b0122050400b853505d2128c338964b0322013c0d8829b1036458c9c6803502de03ea027c04901220ba401180e7072200f40b987610eee1cc42c38535008204c4065809e807b0244024802301ce00f402081b1009e554c083404f8092008c07381b10eee0e4410f969101b24d440fb80050ec201341888190807b012401180e70e420e8c01e8107009e036402880050ec201340c895110ef50146024804f074600f408380d926a207da027c0490046039c1d187210a6a41a4082804f03ee576c1748191003a3f141bb83b1004a56fc28c84f11fca4d446398839090a00fc2a084d707ce018a027c02301ce00140269435032100f6390910b10021d844534023809200f40208593021e013c016802300060eb40c28173005e024a01ec04f005a01a410f803d242a05ca01ec0690b2606140178047004602640828a7d0dea21fcadf80250079013e2c98003030a00bc0238023009e0104087919902f205ca027c003030a164c03c95bf1f02215440e884b10a220b42b8802f008e008c12a804f0a76021c0b984a70df643f4083808b0322030c0288d3f0d1a) (ReplayFast.packedGroup 5 0x140018001012200bc023801b01ce148400581730c764e94a9695bf10a63eb412a80108017000404880050006006c0738521070615c4a968855109642a400586f5001a019c4048105071e0f42006c01b0002039c290952d10a241c4048814f03760104002802f008e095406e818f0059002e1c1923b21a9001e290952d10aa42a4425838322421bec7d784f7205a1d1a002c01b0002039c0488107000a00b4290952d10ba201c1694005803602441bf800300e20004017804701ce148400b80050b3204dc3dc8855008205cc3f08149076e008458981f703e60b9411a40058002039c2b7804c8007000c0fb8001012200bc02380e70036053c002800b0082052400681910926001c39c8013001e014c0b9838302463b02009c00303ee0004073800d0322124c349801b23c221444168401262d003e2c88513024632ba006c091001601041c8800d043e000c0008091005e0054023400d807e002c0208005000607dc04882db0002039c00d800d001e014c02a81732b7e0e0c7b6400f8002024401780470292164400d851300661cc401d802c801b12ac071400b800a000c0fb809105b6000401780470036039c290812f018a0e8c0c888970796016c01f838306ea041c0b983b100a6004c85c93a500e61bd413295be800b024400080e7003612148f0885101a600140b38040800b12140038001003602440178047029e001405c800c800f0004073801b23c2215c43e885d100e2144838800303ee02440058019005a001c026400d82920edc09181aa800f0b6c34883a50efa0b4c3b394572bc61b0435f87270b9e19bc84540058002039c00d848523c2215c43e885d0f56214483887e9000607dc04882db005e011c0058019029e00140c8812302420134003802d1da6578c39386910d821afc2e7866b0efa1d9c16587df0095001e0a483b72d7611dc0d540058002024401780470292039c00d848523c22144416800303ee14840a7846100521a4c016846d0e720edc27a808f0246041c81781ab1fce033a001c001012200bc02380e70036053c001805f009a048c0c880c3011a0dbc2cd802d1cc60102001c00101ce006c00281910006023401640038006014c02e92908007006c00080e7000a064400180b9012200bc023814f02e606ec020970f0d1a166c026400580020244017804701ce005c00d814f000a0abc055817303760102002c003005a013405c8091003600040738521029e15bc2cc885d100e0b4c083812305b2128420582ed1d65000e048801b0002039c2908003032200fc240868d0d3e00b4769804d0ade166442890712b55000e00d814f0002039c09180c3092a)) (q (ReplayFast.packedGroup 2 0x22e401682db01f600143868707001a21743d580d3005e011c00b801b1cd20c1c0b380b903220104125961e800b006c0008091005e011c00180e7001607dc2528ed110aa207485480fb001a0024adf80050ae2214c7d69197217a1364082825507a1002629693a50e1e182c004400d800601b400d400b81f6) (q (ReplayFast.packedGroup 1 0x2c0fb8ed110aa212c40e90a90ae200140b98383218e18540dd800721a61c8402095bf03b6019401640058122002c0fb800101ce000c768885120e2) (ReplayFast.packedGroup 0 0x6c0a7800101ce024401780470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32677 : (runProg 6 (evenMask 217) (s32677,get4 s32677 0) p32677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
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
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h62 h64 h72 h78 h87 h92 h93 h102 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32677 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z984 u87 87),(R Z5118 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1784,(R Z5792 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3831,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1114,Z5205,Z1114,Z1114⟩,⟨Z2047,Z6162,Z2047,Z2047⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7255 u92 92),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4516 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1279 u29 29),Z5378,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2230 107),Z6476,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2963 62),Z7474,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4991 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1431,(R Z5664 u102 102),Z1431,Z1431⟩,⟨(R u109 Z2356 109),(R Z6773 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1001,Z1001⟩,⟨Z1862,Z5982,Z1862,Z1862⟩,⟨Z2652,(R (R Z7026 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z249 8),Z3876,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1147 u94 94),Z5253,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u8 Z2064 8),(R Z6236 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2827,(R Z7312 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4551 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,(R Z5435 u102 102),Z1321,Z1321⟩,⟨(R u43 Z2249 43),(R Z6550 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3005 43),(R (R Z7577 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z758,(R Z5013 u102 102),Z758,Z758⟩,⟨Z1579,(R (R Z5714 u29 29) u93 93),Z1579,Z1579⟩,⟨Z2476,(R (R Z6828 u64 64) u128 128),Z2476,Z2476⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5158 u78 78),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z6038 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,(R (R Z7094 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z309 8),(R Z4142 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u23 Z1165 23),Z5272,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6330,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R (R Z7356 u16 16) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4915 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1364,(R (R Z5463 u29 29) u93 93),Z1364,Z1364⟩,⟨(R u45 Z2301 45),Z6664,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3061,(R (R Z7677 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1623 u87 87),(R (R Z5739 u29 29) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2513 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1093 u93 93),(R Z5180 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1996,(R (R Z6100 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4224 u102 102),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1217 8),Z5358,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2204,Z6386,Z2204,Z2204⟩,⟨(R Z2891 u128 128),(R Z7401 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z592,Z4942,Z592,Z592⟩,⟨Z1414,Z5608,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7803,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z922,(R (R Z5080 u78 78) u102 102),Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5763 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6928 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z5123 u78 78),Z989,Z989⟩,⟨(R u107 Z1818 107),Z5863,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6978,Z2626,Z2626⟩⟩,⟨⟨(R Z193 u72 72),Z3858,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1125,(R (R Z5211 u29 29) u93 93),Z1125,Z1125⟩,⟨Z2051,Z6174,Z2051,Z2051⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7282 u64 64) u128 128),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z470,(R (R Z4526 u29 29) u93 93),Z470,Z470⟩,⟨(R Z1302 u93 93),Z5389,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2236 107),Z6486,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2982,(R (R Z7485 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R Z693 u16 16),Z4997,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1435,Z5669,Z1435,Z1435⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6781,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1005,Z1005⟩,⟨Z1875,Z6002,Z1875,Z1875⟩,⟨Z2662,(R (R Z7033 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z263 8),Z3881,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u23 Z1152 23),(R (R Z5259 u29 29) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u8 Z2068 8),(R (R Z6254 u16 16) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2837 u87 87),(R Z7320 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z511 u78 78),Z4570,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,Z5445,Z1341,Z1341⟩,⟨(R u107 Z2269 107),(R Z6562 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),Z7619,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z774,Z5018,Z774,Z774⟩,⟨(R u23 Z1589 23),(R (R Z5721 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2484 u128 128),Z6856,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,(R Z5162 u78 78),Z1034,Z1034⟩,⟨(R Z1939 u102 102),Z6056,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2679,Z7112,Z2679,Z2679⟩⟩,⟨⟨Z344,(R (R (R Z4147 u29 29) u78 78) u93 93),Z344,Z344⟩,⟨(R u23 Z1172 23),(R Z5288 u102 102),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6346 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),(R Z4920 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1384,(R Z5487 u102 102),Z1384,Z1384⟩,⟨(R u45 Z2309 45),Z6678,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3075 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5065 u78 78) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1636 30),(R (R Z5744 u29 29) u93 93),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2518 113),Z6888,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3799,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1098,(R Z5186 u78 78),Z1098,Z1098⟩,⟨Z2018,Z6116,Z2018,Z2018⟩,⟨(R u62 Z2736 62),(R Z7186 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4325 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u8 Z1221 8),(R (R Z5364 u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2213 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),Z7411,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u92 92),Z4949,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1418,Z5613,Z1418,Z1418⟩,⟨(R u109 Z2328 109),Z6717,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),(R (R Z7822 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z927,(R Z5084 u78 78),Z927,Z927⟩,⟨Z1742,Z5768,Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z6941,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R Z5128 u78 78),Z993,Z993⟩,⟨Z1833,Z5907,Z1833,Z1833⟩,⟨Z2639,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,Z5218,Z1133,Z1133⟩,⟨(R u8 Z2056 8),Z6190,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u23 Z2796 23),(R Z7296 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z477,(R (R Z4532 u29 29) u93 93),Z477,Z477⟩,⟨(R u30 Z1308 30),Z5407,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2240 107),Z6506,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2992,(R (R Z7511 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5004 u29 29) u93 93) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5701,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6794,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1009,Z1009⟩,⟨Z1882,Z6018,Z1882,Z1882⟩,⟨Z2667,(R Z7054 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3885,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1157 23),(R (R Z5263 u29 29) u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2083,(R Z6284 u16 16),Z2083,Z2083⟩,⟨Z2841,(R (R Z7333 u16 16) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z521 43),(R Z4906 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5454 u29 29) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2273 107),Z6620,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3035 107),(R Z7633 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z810,Z5047,Z810,Z810⟩,⟨Z1604,(R (R (R Z5727 u29 29) u93 93) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2505 49),Z6864,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1039 u92 92),(R (R Z5168 u78 78) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨(R u49 Z2693 49),(R Z7135 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4170 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u23 Z1205 23),Z5304,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2173,Z6356,Z2173,Z2173⟩,⟨Z2878,(R Z7384 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z568,(R (R Z4926 u29 29) u93 93),Z568,Z568⟩,⟨Z1399,(R (R Z5599 u29 29) u93 93),Z1399,Z1399⟩,⟨(R u109 Z2313 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3092,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z883,(R Z5069 u78 78),Z883,Z883⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5751 u29 29) u93 93),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2525 49),Z6896,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z1105,Z5195,Z1105,Z1105⟩,⟨Z2025,Z6126,Z2025,Z2025⟩,⟨(R u62 Z2748 62),(R (R Z7201 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4428 u29 29) u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1245,(R (R Z5368 u29 29) u93 93),Z1245,Z1245⟩,⟨(R u43 Z2221 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),Z7429,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4955 u29 29) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1422,(R (R Z5654 u29 29) u93 93),Z1422,Z1422⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6724,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R (R Z7839 u64 64) u128 128),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨Z934,(R (R (R Z5091 u29 29) u78 78) u93 93),Z934,Z934⟩,⟨Z1755,Z5773,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6951,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,(R Z5132 u78 78),Z997,Z997⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨Z2647,Z7018,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),Z5237,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2060,Z6218,Z2060,Z2060⟩,⟨Z2816,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z489,(R (R Z4540 u29 29) u93 93),Z489,Z489⟩,⟨(R u30 Z1314 30),Z5416,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2245 43),Z6526,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2996,(R (R Z7545 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z752,(R (R Z5008 u29 29) u93 93),Z752,Z752⟩,⟨(R u30 (R Z1540 u29 29) 30),(R (R Z5710 u29 29) u93 93),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6811,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R Z5153 u78 78),Z1018,Z1018⟩,⟨Z1887,(R (R Z6028 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2671,(R Z7065 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z300,(R (R Z4080 u29 29) u93 93),Z300,Z300⟩,⟨(R u23 Z1161 23),Z5268,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6302,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2856,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z531 43),(R Z4911 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5458 u29 29) u93 93),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2277 107),Z6638,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3044 107),(R Z7650 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5055,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5732 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1067 u29 29),(R Z5173 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1965,Z6092,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4209 u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5349,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2178,Z6372,Z2178,Z2178⟩,⟨(R Z2887 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4934,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5603 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7767 u64 64) u92 92) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z907,(R Z5076 u78 78),Z907,Z907⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5757,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2532 49),Z6913,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩⟩,⟨⟨⟨Z181,Z3827,Z181,Z181⟩,⟨(R u30 Z1110 30),(R Z5200 u102 102),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2041,Z6150,Z2041,Z2041⟩,⟨(R u62 Z2754 62),Z7234,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z411 1),Z4474,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5373,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2225 43),(R Z6456 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2957 62),(R Z7447 u92 92),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4965,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1427,(R (R Z5658 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z960,(R Z5101 u78 78),Z960,Z960⟩,⟨(R Z1779 u102 102),Z5778,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),Z6959,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),(R (R Z5119 u78 78) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5831 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z6975,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3832,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u30 Z1115 30),Z5207,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2048,(R (R Z6166 u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2782 u126 126),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4518 u29 29) u93 93),Z455,Z455⟩,⟨Z1283,Z5379,Z1283,Z1283⟩,⟨(R u107 Z2232 107),Z6478,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2965 62),(R (R Z7478 u64 64) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u30 Z677 30),Z4992,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1432,Z5665,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1002,Z1002⟩,⟨Z1863,Z5984,Z1863,Z1863⟩,⟨Z2659,Z7027,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z258 8),Z3877,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u23 Z1149 23),Z5255,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u8 Z2065 8),(R Z6240 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2830,(R Z7315 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4552 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1324 30),Z5436,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2250 43),(R Z6552 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,Z5014,Z767,Z767⟩,⟨(R u23 Z1580 23),(R (R Z5716 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2479,(R (R Z6838 u64 64) u128 128),Z2479,Z2479⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R Z5159 u78 78),Z1027,Z1027⟩,⟨(R u45 Z1898 45),Z6046,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2676,Z7099,Z2676,Z2676⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4144 u78 78),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 Z1166 23),Z5273,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6332,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2866 u64 64),(R (R Z7357 u16 16) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4916 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1381,Z5477,Z1381,Z1381⟩,⟨(R u45 Z2303 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3067,Z7680,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5740 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R Z6885 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5182 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2002,Z6102,Z2002,Z2002⟩,⟨(R u113 Z2726 113),(R Z7173 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4272 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1218 8),Z5360,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2205,Z6392,Z2205,Z2205⟩,⟨(R Z2892 u128 128),Z7405,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z596,(R Z4944 u102 102),Z596,Z596⟩,⟨Z1415,(R Z5609 u102 102),Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7807 u64 64) u128 128),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z923,(R Z5081 u78 78),Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5764 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z5124 u78 78),Z990,Z990⟩,⟨(R u107 Z1819 107),Z5865,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z6980,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,Z5213,Z1127,Z1127⟩,⟨Z2052,Z6178,Z2052,Z2052⟩,⟨(R (R Z2786 u102 102) u126 126),Z7285,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z471,(R (R Z4528 u29 29) u93 93),Z471,Z471⟩,⟨(R Z1305 u93 93),(R Z5393 u102 102),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2237 107),(R (R Z6489 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,(R (R Z7488 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨Z1436,Z5671,Z1436,Z1436⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6786,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1006,Z1006⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨Z2663,(R (R Z7035 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨(R u23 Z1154 23),(R (R (R Z5260 u29 29) u93 93) u102 102),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u8 Z2069 8),(R (R Z6256 u16 16) u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2838 u87 87),(R Z7329 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨Z1342,(R Z5446 u102 102),Z1342,Z1342⟩,⟨(R u107 Z2270 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),(R (R Z7622 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z775,Z5020,Z775,Z775⟩,⟨(R u23 Z1590 23),(R (R Z5722 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2485 u128 128),Z6858,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u92 92),(R Z5164 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1949,Z6058,Z1949,Z1949⟩,⟨Z2680,(R (R Z7117 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u23 Z1173 23),Z5294,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6348 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4921,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨(R u45 Z2310 45),Z6680,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3077 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5746 u29 29) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6889,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3800,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u30 Z1100 30),(R Z5187 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2020,Z6120,Z2020,Z2020⟩,⟨Z2737,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4425 u29 29) u93 93),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1238,(R (R (R Z5365 u29 29) u93 93) u102 102),Z1238,Z1238⟩,⟨(R u43 Z2214 43),Z6404,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),Z7419,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z613,Z4951,Z613,Z613⟩,⟨Z1419,Z5614,Z1419,Z1419⟩,⟨Z2329,Z6718,Z2329,Z2329⟩,⟨(R u109 Z3145 109),(R (R Z7829 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z931,(R Z5085 u78 78),Z931,Z931⟩,⟨Z1746,Z5769,Z1746,Z1746⟩,⟨(R u113 Z2557 113),Z6942,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z994,(R Z5129 u78 78),Z994,Z994⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨Z2643,Z7010,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,Z5219,Z1134,Z1134⟩,⟨Z2057,(R Z6194 u92 92),Z2057,Z2057⟩,⟨(R u23 Z2797 23),(R (R Z7297 u16 16) u92 92),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z478,(R (R Z4534 u29 29) u93 93),Z478,Z478⟩,⟨Z1310,Z5408,Z1310,Z1310⟩,⟨(R u107 Z2241 107),Z6514,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u126 126),(R Z7523 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5005 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5706,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨Z2435,(R Z6796 u92 92),Z2435,Z2435⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1010,(R Z5148 u78 78),Z1010,Z1010⟩,⟨Z1884,Z6020,Z1884,Z1884⟩,⟨Z2668,(R Z7056 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3886,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1158 23),(R (R Z5264 u29 29) u93 93),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2092,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2092,Z2092⟩,⟨Z2844,(R Z7337 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),(R Z4908 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5455 u29 29) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2274 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3037 107),(R Z7644 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z813,Z5048,Z813,Z813⟩,⟨Z1605,(R (R (R Z5728 u29 29) u93 93) u102 102),Z1605,Z1605⟩,⟨(R u113 Z2506 113),Z6865,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u92 92),(R (R Z5169 u78 78) u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1959,Z6082,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4172 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u23 Z1206 23),Z5306,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2175,Z6358,Z2175,Z2175⟩,⟨Z2879,(R Z7386 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z573,Z4927,Z573,Z573⟩,⟨Z1403,(R (R (R Z5600 u29 29) u93 93) u102 102),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6690,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z904,(R Z5070 u78 78),Z904,Z904⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5753 u102 102),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2526 49),Z6898,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩⟩,⟨⟨⟨Z175,Z3817,Z175,Z175⟩,⟨(R u30 Z1106 30),Z5196,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2028,(R Z6130 u92 92),Z2028,Z2028⟩,⟨(R u62 Z2749 62),Z7227,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4469 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5369 u29 29) u93 93),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2222 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,Z7430,Z2942,Z2942⟩⟩,⟨⟨(R Z617 u92 92),Z4960,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1423,(R (R (R Z5655 u29 29) u93 93) u102 102),Z1423,Z1423⟩,⟨(R u45 Z2333 45),Z6726,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R (R Z7842 u64 64) u128 128),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z936,(R (R Z5094 u78 78) u102 102),Z936,Z936⟩,⟨Z1771,Z5774,Z1771,Z1771⟩,⟨(R u49 Z2578 49),Z6953,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3653,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,(R Z5133 u78 78),Z998,Z998⟩,⟨Z1856,(R Z5968 u16 16),Z1856,Z1856⟩,⟨Z2648,(R (R Z7021 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1143 u94 94),(R (R Z5247 u29 29) u93 93),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2061,Z6222,Z2061,Z2061⟩,⟨Z2818,(R Z7307 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z499,(R (R Z4541 u29 29) u93 93),Z499,Z499⟩,⟨(R u30 Z1318 30),Z5431,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2246 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2997 u126 126),Z7552,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z753,(R (R Z5009 u29 29) u93 93),Z753,Z753⟩,⟨Z1572,(R (R Z5711 u29 29) u93 93),Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6817 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R Z5154 u78 78),Z1019,Z1019⟩,⟨Z1888,Z6030,Z1888,Z1888⟩,⟨Z2672,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4082,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u23 Z1162 23),(R Z5269 u102 102),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2100 u72 72),Z6304,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2861 u64 64),(R (R Z7343 u16 16) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4912 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,(R (R Z5459 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2278 107),Z6646,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z826 u78 78),(R Z5057 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5733 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2510 113),Z6874,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5175 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1966,Z6094,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4211 u29 29) u93 93),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u23 Z1210 23),Z5351,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2201,Z6374,Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4936,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5604 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z908,(R (R (R Z5077 u29 29) u78 78) u93 93),Z908,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5758,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6920 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩⟩,⟨⟨⟨Z182,Z3828,Z182,Z182⟩,⟨Z1111,Z5201,Z1111,Z1111⟩,⟨Z2043,Z6154,Z2043,Z2043⟩,⟨Z2757,(R (R Z7237 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4513 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R Z5374 u102 102),Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z6464,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2958 62),(R Z7448 u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4980 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1428,(R (R Z5659 u29 29) u93 93),Z1428,Z1428⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6763 u64 64) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R Z3234 u64 64)⟩,⟨⟨Z970,(R Z5115 u78 78),Z970,Z970⟩,⟨(R Z1780 u102 102),Z5782,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2604 113),Z6965,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5120 u78 78),Z986,Z986⟩,⟨Z1807,Z5838,Z1807,Z1807⟩,⟨(R u113 Z2616 113),Z6976,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3835,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1122,Z5209,Z1122,Z1122⟩,⟨Z2049,(R (R Z6168 u64 64) u128 128),Z2049,Z2049⟩,⟨(R Z2783 u102 102),Z7270,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z459,(R (R Z4520 u29 29) u93 93),Z459,Z459⟩,⟨Z1284,Z5381,Z1284,Z1284⟩,⟨(R u107 Z2233 107),Z6482,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2975,Z7479,Z2975,Z2975⟩⟩,⟨⟨(R u30 Z679 30),Z4993,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1433,Z5666,Z1433,Z1433⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),Z1003,Z1003⟩,⟨Z1869,(R Z5990 u92 92),Z1869,Z1869⟩,⟨Z2660,(R (R Z7030 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z261 8),Z3878,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u23 Z1150 23),Z5257,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2066,(R Z6246 u16 16),Z2066,Z2066⟩,⟨(R Z2835 u87 87),(R Z7317 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4558 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1325 30),Z5442,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2251 43),(R Z6554 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),Z7609,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z772,Z5015,Z772,Z772⟩,⟨(R u23 Z1581 23),(R (R Z5719 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2482 u128 128),(R Z6843 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R Z5160 u78 78),Z1028,Z1028⟩,⟨(R u109 Z1930 109),Z6048,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,Z7101,Z2677,Z2677⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1167 23),Z5274,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6334,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R (R Z7359 u16 16) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),(R Z4917 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1382,Z5478,Z1382,Z1382⟩,⟨(R u45 Z2306 45),Z6674,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3073 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R (R Z5742 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z6886,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1095,(R Z5183 u78 78),Z1095,Z1095⟩,⟨Z2015,(R Z6106 u16 16),Z2015,Z2015⟩,⟨Z2731,(R Z7177 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z366 8),Z4309,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1219,Z5362,Z1219,Z1219⟩,⟨Z2206,Z6394,Z2206,Z2206⟩,⟨(R u49 Z2911 49),Z7406,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z602,Z4947,Z602,Z602⟩,⟨Z1416,Z5610,Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z6713,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7811 u64 64) u128 128),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z924,(R Z5082 u78 78),Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5765 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z6933,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R Z5126 u78 78),Z991,Z991⟩,⟨(R u107 Z1827 107),Z5867,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,(R (R Z6981 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R Z5214 u102 102),Z1128,Z1128⟩,⟨(R u8 Z2053 8),Z6186,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2787,(R (R Z7292 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4529 u29 29) u93 93),Z472,Z472⟩,⟨(R Z1306 u93 93),(R Z5396 u102 102),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2238 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2987,(R Z7502 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z736,(R (R Z5002 u29 29) u93 93),Z736,Z736⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5684 u102 102),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1007,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1007,Z1007⟩,⟨Z1879,Z6012,Z1879,Z1879⟩,⟨Z2665,(R (R Z7036 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z272,Z3883,Z272,Z272⟩,⟨(R u23 Z1155 23),(R (R Z5261 u29 29) u93 93),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2080,(R Z6262 u16 16),Z2080,Z2080⟩,⟨(R Z2839 u87 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4904 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1343,Z5451,Z1343,Z1343⟩,⟨(R u107 Z2271 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),Z7623,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z776,Z5042,Z776,Z776⟩,⟨Z1591,(R (R Z5724 u29 29) u93 93),Z1591,Z1591⟩,⟨(R Z2486 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u92 92),(R (R Z5165 u78 78) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1950,(R Z6062 u92 92),Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z7120,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4150 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,Z5295,Z1201,Z1201⟩,⟨Z2155,Z6352,Z2155,Z2155⟩,⟨Z2873,(R Z7377 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z559,Z4922,Z559,Z559⟩,⟨Z1397,(R (R Z5587 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u45 Z2311 45),Z6682,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R Z5747 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6893,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3810,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u30 Z1103 30),(R Z5189 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2021,Z6122,Z2021,Z2021⟩,⟨(R u62 Z2745 62),(R Z7192 u92 92),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4426 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1240,(R (R Z5366 u29 29) u93 93),Z1240,Z1240⟩,⟨(R u43 Z2216 43),Z6420,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z614 u92 92),Z4953,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1420,Z5616,Z1420,Z1420⟩,⟨(R u45 Z2330 45),Z6719,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7832 u64 64) u128 128),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z932,(R Z5087 u78 78),Z932,Z932⟩,⟨Z1749,Z5770,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,(R (R Z5130 u78 78) u102 102),Z995,Z995⟩,⟨Z1849,Z5956,Z1849,Z1849⟩,⟨Z2645,Z7013,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z5221,Z1137,Z1137⟩,⟨(R u8 Z2058 8),Z6206,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u23 Z2807 23),(R Z7302 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z480,(R (R Z4536 u29 29) u93 93),Z480,Z480⟩,⟨(R u30 Z1312 30),Z5411,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2243 43),Z6518,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2994 u126 126),(R Z7526 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5006 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (R Z5708 u29 29) u93 93),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R Z2456 u64 64),Z6801,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1014,(R (R Z5149 u78 78) u102 102),Z1014,Z1014⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨Z2669,(R Z7060 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4052 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1159 23),(R (R Z5265 u29 29) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2096 u102 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2847,(R Z7340 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z525 43),(R Z4909 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5456 u29 29) u93 93) u102 102),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2275 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3041 107),(R Z7647 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z822,Z5050,Z822,Z822⟩,⟨Z1608,(R (R (R Z5729 u29 29) u93 93) u102 102),Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u92 92),(R (R Z5171 u78 78) u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1962,Z6086,Z1962,Z1962⟩,⟨(R u113 Z2712 113),Z7146,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4194,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R (R Z5316 u29 29) u93 93),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2176,(R Z6362 u92 92),Z2176,Z2176⟩,⟨Z2882,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z579,Z4932,Z579,Z579⟩,⟨(R Z1407 u92 92),(R (R Z5601 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z6692,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7761 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z905,(R Z5072 u78 78),Z905,Z905⟩,⟨(R (R Z1675 u94 94) u128 128),Z5754,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2528 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨Z1107,(R (R Z5197 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2029,(R Z6132 u92 92),Z2029,Z2029⟩,⟨(R u62 Z2751 62),(R Z7228 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4470 u29 29) u93 93),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5370 u29 29) u93 93),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2223 43),Z6450,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R (R Z7433 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4961,Z618,Z618⟩,⟨Z1425,(R (R Z5656 u29 29) u93 93),Z1425,Z1425⟩,⟨(R u45 Z2334 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7845 u64 64) u128 128),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u23 Z941 23),(R Z5096 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1772,Z5775,Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z6954,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5135 u78 78),Z999,Z999⟩,⟨Z1858,Z5972,Z1858,Z1858⟩,⟨Z2650,Z7023,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u94 94),Z5248,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u8 Z2062 8),Z6226,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2819,(R Z7308 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z501,(R (R Z4544 u29 29) u93 93),Z501,Z501⟩,⟨(R u30 Z1319 30),(R (R Z5432 u29 29) u93 93),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2247 43),(R Z6542 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2998 u126 126),(R Z7568 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z755,(R (R Z5011 u29 29) u93 93),Z755,Z755⟩,⟨(R u23 Z1577 23),(R (R Z5712 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6819 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z5156 u78 78),Z1021,Z1021⟩,⟨Z1889,Z6032,Z1889,Z1889⟩,⟨Z2673,(R (R Z7081 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4122 u78 78),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u23 Z1163 23),Z5270,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6310 u92 92),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2862 u64 64),(R Z7351 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4913 u78 78) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1361,(R (R Z5460 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u45 Z2299 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R (R Z7666 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5058 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1621 u93 93),(R (R Z5735 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2511 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5177 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1967,(R (R Z6097 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4212 u29 29) u93 93),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R Z5352 u29 29) u93 93),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2202,Z6378,Z2202,Z2202⟩,⟨Z2889,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z590 u16 16),Z4940,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1411 u92 92),(R (R Z5605 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7797,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z920,(R Z5078 u78 78),Z920,Z920⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5760,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6925 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩⟩,⟨⟨⟨Z183,Z3829,Z183,Z183⟩,⟨(R u30 Z1112 30),Z5203,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2044,Z6158,Z2044,Z2044⟩,⟨Z2764,(R (R Z7247 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4514 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1275 u29 29),Z5376,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2228 107),Z6466,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2959 62),(R Z7451 u92 92),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4981,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1429,(R (R Z5660 u29 29) u93 93),Z1429,Z1429⟩,⟨(R u45 Z2338 45),(R Z6767 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z971,(R (R (R Z5116 u29 29) u78 78) u93 93),Z971,Z971⟩,⟨Z1781,Z5783,Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z6966,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),(R Z5121 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),Z5854,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z6977,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3854,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1124,Z5210,Z1124,Z1124⟩,⟨Z2050,(R Z6170 u16 16),Z2050,Z2050⟩,⟨(R (R Z2784 u102 102) u126 126),Z7272,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z466,(R (R (R Z4524 u29 29) u93 93) u102 102),Z466,Z466⟩,⟨(R Z1301 u93 93),Z5387,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2234 107),Z6484,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2976,(R (R Z7482 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u30 Z688 30),(R Z4994 u102 102),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1434,Z5667,Z1434,Z1434⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6779,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1004,Z1004⟩,⟨Z1873,(R Z5992 u92 92),Z1873,Z1873⟩,⟨Z2661,Z7032,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z262 8),Z3880,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u23 Z1151 23),(R (R Z5258 u29 29) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u8 Z2067 8),(R Z6248 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2836 u87 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z510 u78 78),Z4562,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1326 30),(R (R Z5443 u29 29) u93 93),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2252 43),(R Z6558 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),(R (R Z7611 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z773,Z5016,Z773,Z773⟩,⟨Z1582,(R (R Z5720 u29 29) u93 93),Z1582,Z1582⟩,⟨Z2483,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2483,Z2483⟩,Z3395⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z1031,(R Z5161 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1931 109),Z6054,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,(R Z7108 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z341,(R (R (R Z4146 u29 29) u78 78) u93 93),Z341,Z341⟩,⟨(R u23 Z1168 23),Z5276,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6338,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R (R Z7360 u16 16) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),(R Z4918 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1383,Z5480,Z1383,Z1383⟩,⟨(R u45 Z2308 45),Z6676,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3074 u64 64),Z7683,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1626 30),(R (R Z5743 u29 29) u93 93),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2517 113),Z6887,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u30 Z1097 30),(R Z5184 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2017,Z6110,Z2017,Z2017⟩,⟨Z2734,(R (R Z7178 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z369 8),Z4311,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1220 8),(R (R Z5363 u29 29) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2212 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2916,(R (R Z7410 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z609,Z4948,Z609,Z609⟩,⟨Z1417,Z5611,Z1417,Z1417⟩,⟨(R u109 Z2327 109),(R Z6715 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R (R Z7816 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z926,(R Z5083 u78 78),Z926,Z926⟩,⟨Z1731,(R Z5767 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6934,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R (R (R Z5127 u29 29) u78 78) u93 93),Z992,Z992⟩,⟨(R u107 Z1828 107),Z5879,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2637,(R (R Z6991 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,Z5215,Z1131,Z1131⟩,⟨Z2054,Z6188,Z2054,Z2054⟩,⟨Z2795,(R Z7293 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z475,(R (R Z4530 u29 29) u93 93),Z475,Z475⟩,⟨Z1307,Z5404,Z1307,Z1307⟩,⟨(R u107 Z2239 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2988,Z7507,Z2988,Z2988⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5003 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z5699,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1008,Z1008⟩,⟨Z1880,Z6014,Z1880,Z1880⟩,⟨Z2666,(R (R Z7052 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3884,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1156 23),(R (R Z5262 u29 29) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2081,(R Z6270 u16 16),Z2081,Z2081⟩,⟨Z2840,(R Z7332 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z519 43),(R Z4905 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1353,Z5453,Z1353,Z1353⟩,⟨(R u107 Z2272 107),Z6606,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3033 107),(R (R Z7629 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z809,Z5044,Z809,Z809⟩,⟨(R u23 Z1592 23),(R (R (R Z5726 u29 29) u93 93) u102 102),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2499 49),Z6863,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1038,(R (R Z5167 u78 78) u102 102),Z1038,Z1038⟩,⟨Z1955,Z6074,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7129 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4158 u78 78) u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5299,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2170,Z6354,Z2170,Z2170⟩,⟨Z2876,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z565,Z4925,Z565,Z565⟩,⟨Z1398,(R (R Z5598 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u45 Z2312 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3080,(R Z7746 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5749 u29 29) u93 93),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2523 49),Z6895,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3811,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u30 Z1104 30),(R Z5191 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2022,Z6124,Z2022,Z2022⟩,⟨Z2746,Z7200,Z2746,Z2746⟩⟩,⟨⟨(R u8 Z376 8),(R (R Z4427 u29 29) u93 93),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1242,(R (R Z5367 u29 29) u93 93),Z1242,Z1242⟩,⟨(R u43 Z2217 43),Z6440,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),(R Z7424 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z615 u92 92),Z4954,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1421,(R (R Z5653 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u45 Z2331 45),(R Z6721 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R (R Z7836 u64 64) u128 128),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨Z933,(R Z5089 u78 78),Z933,Z933⟩,⟨Z1754,Z5771,Z1754,Z1754⟩,⟨Z2574,(R Z6949 u92 92),Z2574,Z2574⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R Z5131 u78 78),Z996,Z996⟩,⟨Z1850,Z5958,Z1850,Z1850⟩,⟨Z2646,(R (R Z7015 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R (R Z5236 u29 29) u93 93),Z1140,Z1140⟩,⟨(R u8 Z2059 8),Z6214,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,(R Z7305 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z488,(R (R Z4537 u29 29) u93 93),Z488,Z488⟩,⟨(R u30 Z1313 30),Z5414,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2244 43),Z6522,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2995 u126 126),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z750,(R (R Z5007 u29 29) u93 93),Z750,Z750⟩,⟨(R u62 (R u30 Z1539 30) 62),(R (R (R Z5709 u29 29) u93 93) u102 102),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R Z2457 u16 16),(R (R Z6805 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,(R Z5151 u78 78),Z1016,Z1016⟩,⟨Z1886,(R (R Z6026 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2670,(R Z7062 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4073,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1160 23),(R (R Z5267 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6296,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2853,(R Z7341 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1358 u94 94),(R (R Z5457 u29 29) u93 93),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2276 107),Z6630,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3042 107),(R Z7649 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5053,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1617,(R (R (R Z5731 u29 29) u93 93) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z6869,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R Z5172 u78 78),Z1042,Z1042⟩,⟨Z1964,Z6090,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4196,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u23 Z1208 23),(R (R Z5341 u29 29) u93 93),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2177,(R Z6364 u92 92),Z2177,Z2177⟩,⟨Z2885,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z586 u16 16),Z4933,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5602 u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z6694,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z906,(R Z5075 u78 78),Z906,Z906⟩,⟨(R (R Z1676 u92 92) u128 128),Z5755,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2529 49),Z6905,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3493⟩⟩,⟨⟨⟨Z177,Z3826,Z177,Z177⟩,⟨(R u30 Z1109 30),Z5199,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2032,Z6140,Z2032,Z2032⟩,⟨(R u62 Z2752 62),Z7233,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z406,(R (R Z4472 u29 29) u93 93),Z406,Z406⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5372 u29 29) u93 93),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2224 43),(R Z6454 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2947 62),(R (R Z7443 u64 64) u128 128),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u45 Z622 45),Z4963,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1426,(R (R Z5657 u29 29) u93 93),Z1426,Z1426⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6732 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3211,(R (R Z7848 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u23 Z954 23),(R Z5098 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1778 u102 102),Z5776,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,(R Z5137 u78 78),Z1000,Z1000⟩,⟨Z1859,Z5974,Z1859,Z1859⟩,⟨Z2651,Z7025,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1146 u94 94),(R Z5250 u102 102),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2063,(R (R Z6230 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2821,(R (R Z7310 u16 16) u92 92),Z2821,Z2821⟩⟩,⟨⟨Z505,(R (R Z4549 u29 29) u93 93),Z505,Z505⟩,⟨(R u30 Z1320 30),Z5434,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2248 43),(R Z6546 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,Z7574,Z2999,Z2999⟩⟩,⟨⟨Z756,Z5012,Z756,Z756⟩,⟨Z1578,(R (R Z5713 u29 29) u93 93),Z1578,Z1578⟩,⟨Z2474,Z6824,Z2474,Z2474⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R (R Z5157 u78 78) u102 102),Z1022,Z1022⟩,⟨Z1890,Z6034,Z1890,Z1890⟩,⟨Z2674,Z7087,Z2674,Z2674⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4124 u78 78),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1164 23),Z5271,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2102,(R Z6312 u92 92),Z2102,Z2102⟩,⟨(R Z2864 u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4914 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1362,(R (R Z5461 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u45 Z2300 45),Z6658,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,Z7669,Z3052,Z3052⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5060 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5738 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R Z5179 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,(R (R Z6098 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4214,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1213 8),Z5353,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2203,Z6382,Z2203,Z2203⟩,⟨(R Z2890 u128 128),Z7399,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4941 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,(R (R Z5607 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7798,Z3105,Z3105⟩⟩,⟨⟨Z921,(R Z5079 u78 78),Z921,Z921⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5761 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6926 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,⟨(R u30 Z1113 30),Z5204,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2046,Z6160,Z2046,Z2046⟩,⟨Z2773,(R Z7249 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4515 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1276 u29 29),Z5377,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2229 107),Z6470,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2962,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u109 Z659 109),Z4990,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1430,(R (R Z5662 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6769 u16 16) u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z983 u87 87),(R Z5117 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1782 u102 102),Z5787,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2612 113),Z6967,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32677 ok32677)
