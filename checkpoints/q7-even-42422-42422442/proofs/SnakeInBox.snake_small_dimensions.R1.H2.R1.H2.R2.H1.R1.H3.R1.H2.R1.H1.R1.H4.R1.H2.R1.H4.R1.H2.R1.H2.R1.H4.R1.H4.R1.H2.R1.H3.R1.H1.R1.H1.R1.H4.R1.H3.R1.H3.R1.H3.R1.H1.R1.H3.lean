import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754092523339828) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 765688906225369100) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 1044926379994841126) (lf 5302198343) (lf 5302198343)) (lf 2056427)) (node (node (lf 79791760605869320014209028) (lf 116009215361044) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 936845489046421518) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 1044949474571255888) (lf 131405532717255) (lf 131405532717255)) (lf 3375425)) (node (node (lf 5301854223) (lf 950373883738456132) (lf 5301854223) (lf 5301854223)) (node (lf 133603213598867) (lf 103365100175396) (lf 133603213598867) (lf 133603213598867)) (lf 696397) (lf 10939760704)) (node (node (lf 99516071190661) (lf 936845488643768328) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001528627387) (lf 1071971071261786192) (lf 138001528627387) (lf 138001528627387)) (lf 15638257833) (lf 918826688060915740))) (node (node (node (lf 1335435) (lf 102261024358458) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 801717703244398604) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 1044931881982558250) (lf 110514274869385) (lf 110514274869385)) (lf 3318163)) (node (node (lf 110512261243017) (lf 116012436684880) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 8781695092272004923406) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 8707718984583891894322) (lf 6510223437) (lf 6510223437)) (lf 3457359)) (node (node (lf 44531361898505) (lf 6124958618387998687240) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 1062940782262845478) (lf 64324987297813) (lf 64324987297813)) (lf 1876131) (lf 927820693310537744)) (node (node (lf 10330428896601853558792) (lf 1071960074534895624) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685099188) (lf 9002776810074652622884) (lf 12685099188) (lf 12685099188)) (lf 15772246187) (lf 100062001020956))) (node (node (node (lf 9463472261) (lf 927851480844189768) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 8781587004781436207116) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 1044938479052324906) (lf 15772278987) (lf 15772278987)) (lf 3178773)) (node (node (lf 11476787339) (lf 116011094589482) (lf 11476787339) (lf 11476787339)) (node (lf 2886000655) (lf 738671706507608084) (lf 2886000655) (lf 2886000655)) (node (lf 1728707) (lf 1099008059235991608) (lf 1728707) (lf 1728707)) (lf 3285391)) (node (node (lf 97316510998665) (lf 882793497022201864) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 107763951992900) (lf 1499191) (lf 1499191)) (lf 7315693605) (lf 83571205439512)) (node (node (lf 156132597465100) (lf 7010402336126691033100) (lf 156132597465100) (lf 156132597465100)) (node (lf 12819325111) (lf 9002812838871671652388) (lf 12819325111) (lf 12819325111)) (lf 909391) (lf 112156629106716))) (node (node (node (lf 11208302727) (lf 1044951121154342920) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915957384) (lf 6567779558648170446862) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 129754184122424) (lf 130305886822541) (lf 130305886822541)) (lf 3309863)) (node (node (lf 95117487743115) (lf 950367285460631602) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 103364025581588) (lf 32439284441139) (lf 32439284441139)) (node (lf 1720518) (lf 1071984267280367720) (lf 1720518) (lf 1720518)) (lf 3416479)) (node (node (lf 10403094675) (lf 747672308692598792) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 114359947362360) (lf 35737953542185) (lf 35737953542185)) (lf 7047274535) (lf 83571205734424)) (node (node (lf 10805821584) (lf 1062937482385784844) (lf 10805821584) (lf 10805821584)) (node (lf 97926681079912863791333380) (lf 9003074047650059616292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1126034063570387122) (lf 7527172388865490616350)))) (node (node (node (node (lf 155655) (lf 98962489475124) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 8707628891700623392780) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 855787294433984550) (lf 15503843527) (lf 15503843527)) (lf 208915598835820)) (node (node (lf 92919001325703) (lf 116008409301012) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351139264859291684) (lf 9002812826777043746830) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1071971074416656582) (lf 1071984266475061352) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3506497)) (node (node (lf 113809185431687) (lf 720652915320127496) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061900174174208146) (lf 1044925284241702948) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 630813) (lf 79169132396560)) (node (node (lf 810731505810817156) (lf 7674647250169005228040) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276715) (lf 1099008062188847212) (lf 105015911276715) (lf 105015911276715)) (lf 15638012073) (lf 837764092583575580))) (node (node (node (lf 7158066364012550996100) (lf 927851479636181056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 855760899175546892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 7010564482205951082538) (lf 128107132035269) (lf 128107132035269)) (lf 3178761)) (node (node (lf 7379454317793297612932) (lf 134154579869812) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 765699907515662356) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 9003083062545895768114) (lf 53331750363153) (lf 53331750363153)) (lf 3318163)) (node (node (lf 1225023080250834952) (lf 8559928836122088685576) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 99517816152213) (lf 93469226237994) (lf 99517816152213) (lf 99517816152213)) (lf 1990891) (lf 927820694518611984)) (node (node (lf 88520954912905) (lf 7674728314962298044424) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 1044931881579905060) (lf 1564735) (lf 1564735)) (lf 8389500973) (lf 102262903357468))) (node (node (node (lf 10000375941) (lf 112158508318796) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 738678309348737038) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 9002866885365735079978) (lf 59928820162629) (lf 59928820162629)) (lf 3391773)) (node (node (lf 7453250302387237781643) (lf 1044951123436044330) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 846767999343181844) (lf 4228177935) (lf 4228177935)) (node (lf 64327135043605) (lf 1062953978281427006) (lf 64327135043605) (lf 64327135043605)) (lf 3457393)) (node (node (lf 114910844559501) (lf 1098966279136378888) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 130853696176238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709733) (lf 756688304577249304)) (node (node (lf 1288063580368977934) (lf 720657313635139596) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028280) (lf 1044925280483213348) (lf 175926223028280) (lf 175926223028280)) (lf 7449976937) (lf 113258019799068))) (node (node (node (lf 13356032135) (lf 116009215295500) (lf 13356032135) (lf 13356032135)) (node (lf 3020251147) (lf 846767998940528654) (lf 3020251147) (lf 3020251147)) (node (lf 1062962225558880396) (lf 107764757430340) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3359023)) (node (node (lf 112709673787525) (lf 14161510456) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319406406334308386) (lf 855787293226024980) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5973286937) (lf 7674728344649111994430) (lf 5973286937) (lf 5973286937)) (lf 102265520603164)) (node (node (lf 1220629) (lf 8781397851398063046664) (lf 1220629) (lf 1220629)) (node (lf 94298575369917379513745432) (lf 104466222415934) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 16040927463) (lf 83571205996568)) (node (node (lf 319523) (lf 738667308461096972) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 846770199574429734) (lf 125907840344261) (lf 125907840344261)) (lf 13724904574675183108148) (lf 819747495453573160)))) (node (node (node (node (lf 1138821) (lf 918834384642506806) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 96766418944012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 1062952877293404198) (lf 1646665) (lf 1646665)) (lf 16846282943)) (node (node (lf 92918464454789) (lf 1062965520469164052) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292621) (lf 882808890587643918) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 1062947375842525234) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3195205)) (node (node (lf 711647915559436422) (lf 630578718380752904) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579221) (lf 765703206855852070) (lf 31339638579221) (lf 31339638579221)) (lf 942181) (lf 954842291477118992)) (node (node (lf 954862087250813060) (lf 1044909887320424456) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001260109995) (lf 846768000416923684) (lf 138001260109995) (lf 138001260109995)) (lf 16040960235) (lf 98960341893148))) (node (node (node (lf 2483101701) (lf 112156629106752) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 1098955282677432332) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747652) (lf 882798990016839722) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3326217)) (node (node (lf 1006739467) (lf 116011094540324) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 103364831641620) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858316945) (lf 129754989428792) (lf 114912858316945) (lf 114912858316945)) (lf 3490145)) (node (node (lf 114908697059469) (lf 7674512142180183867400) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 936842191719497770) (lf 134702859460773) (lf 134702859460773)) (lf 8929278100447367282850) (lf 819738698689249304)) (node (node (lf 10738671752) (lf 8781587002582412951560) (lf 10738671752) (lf 10738671752)) (node (lf 4362592311) (lf 801730897383931940) (lf 4362592311) (lf 4362592311)) (lf 130307900154029) (lf 116553870213148))) (node (node (node (lf 13221666949) (lf 116009215262728) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 87970460139534) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 8781713122063677227050) (lf 114912724082885) (lf 114912724082885)) (lf 3178789)) (node (node (lf 42334217707533) (lf 14161412152) (lf 42334217707533) (lf 42334217707533)) (node (lf 1360147564766511118) (lf 801737500627714068) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 134154714497172) (lf 1044942878306795588) (lf 134154714497172) (lf 134154714497172)) (lf 3195253)) (node (node (lf 114910844690577) (lf 738665109437841416) (lf 114910844690577) (lf 114910844690577)) (node (lf 12282380454) (lf 882803394237464626) (lf 12282380454) (lf 12282380454)) (lf 16443613413) (lf 810731504132325400)) (node (node (lf 87971601793166) (lf 765699906978791436) (lf 87971601793166) (lf 87971601793166)) (node (lf 175926223028280) (lf 855787294299766820) (lf 175926223028280) (lf 175926223028280)) (lf 202317522370664) (lf 756691605259616286))) (node (node (node (lf 40133852274697) (lf 116007872430092) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167038635) (lf 846770197963816974) (lf 129205167038635) (lf 129205167038635)) (node (lf 1504262754050629702) (lf 130854501613678) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 3195187)) (node (node (lf 918813498284261508) (lf 134154579509304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 1098981673104474132) (lf 100617462112403) (lf 100617462112403)) (node (lf 2056395) (lf 8781713156148537688168) (lf 2056395) (lf 2056395)) (lf 13087014940)) (node (node (lf 46732801155093) (lf 7674611221371986198536) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 129754989854828) (lf 1531963) (lf 1531963)) (lf 16040911015) (lf 918821190502694940)) (node (node (lf 1368227) (lf 792724803277864972) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1044931881714122790) (lf 117111747289221) (lf 117111747289221)) (lf 16443662517) (lf 7822320299542938452008)))) (node (node (node (node (lf 1138823) (lf 100063880151094) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1044931879969292300) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 8781713119864653971494) (lf 57729796874249) (lf 57729796874249)) (lf 3195139)) (node (node (lf 110512261111941) (lf 14161412256) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125925) (lf 1071960074937548814) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523123217) (lf 1044938479589195826) (lf 44535523123217) (lf 44535523123217)) (lf 3342661)) (node (node (lf 927828394254614662) (lf 8559919828922833928200) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 103365234393126) (lf 64324987412501) (lf 64324987412501)) (lf 1892581) (lf 711647910256951312)) (node (node (lf 1253401) (lf 882808890184990728) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 792727003911766052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846282987) (lf 837769590141796380))) (node (node (node (lf 4630618117) (lf 116554675683392) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 1044938477039058956) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249731208) (lf 1098971775351849002) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3293453)) (node (node (lf 10403029131) (lf 116011094556710) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 1062937482922655764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791199888) (lf 1098982770468175928) (lf 114912791199888) (lf 114912791199888)) (lf 3211625)) (node (node (lf 97317584773263) (lf 96767761776648) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098981675319574692) (lf 97868347342898) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7047258181) (lf 918817891967795224)) (node (node (lf 12550660251) (lf 6124958620587021942796) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 7674647265562168016932) (lf 34638576148511) (lf 34638576148511)) (lf 1067481769849749676) (lf 954873077803057180))) (node (node (node (lf 1006706695) (lf 116010289004552) (lf 1006706695) (lf 1006706695)) (node (lf 792726454291169416) (lf 1062937482520002574) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 12617908280) (lf 112713566560397) (lf 112713566560397)) (lf 3309861)) (node (node (lf 81000834017446539126980612) (lf 129756533489772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879678096) (lf 801722101290909716) (lf 11879678096) (lf 11879678096)) (node (lf 729111) (lf 1062963873886077008) (lf 729111) (lf 729111)) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 8560027915313891016712) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772813353) (lf 1098976176351641650) (lf 31339772813353) (lf 31339772813353)) (lf 16443547813) (lf 819738701508034584)) (node (node (lf 104464276209806) (lf 103364831576076) (lf 104464276209806) (lf 104464276209806)) (node (lf 1630403) (lf 1062952877159186468) (lf 1630403) (lf 1630403)) (lf 7852679219) (lf 918821190502973470))) (node (node (node (lf 79791760533807327459983364) (lf 1062965519932293132) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053936882281627786) (lf 8781415869095107444750) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858300559) (lf 1062953977476120638) (lf 114912858300559) (lf 114912858300559)) (lf 3211577)) (node (node (lf 918828891648401540) (lf 127557510332520) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133602810945683) (lf 765702107344224292) (lf 133602810945683) (lf 133602810945683)) (lf 794709) (lf 954870335466537012)) (node (node (lf 83418980840616371656237060) (lf 96766150508552) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 172627486793770) (lf 936856485370658884) (lf 172627486793770) (lf 172627486793770)) (lf 7047258185) (lf 86869740339228)) (node (node (lf 88253503491431971867082756) (lf 8707610877302113878028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 9002812839971183280166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1103514964915290292) (lf 94564442964012))))) (node (node (node (node (node (lf 90117) (lf 7527091336166825705524) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 846770197829599244) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 1062940778772758566) (lf 13893181639) (lf 13893181639)) (lf 2056379)) (node (node (lf 84122371432583) (lf 950349691261059092) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 1044931880103510030) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 1062963873080770640) (lf 113813078204559) (lf 113813078204559)) (lf 3408193)) (node (node (lf 87420906365067) (lf 1062965523690389572) (lf 87420906365067) (lf 87420906365067)) (node (lf 6863008549520194945170) (lf 855774099891798052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1024085) (lf 684626312492679184)) (node (node (lf 117108257235077) (lf 1044931879700856840) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399648939) (lf 1098992669026058320) (lf 103916399648939) (lf 103916399648939)) (lf 15638241481) (lf 954855485616750620))) (node (node (node (lf 1597579) (lf 954865382027067450) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 7010564465713276665868) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 1062946280492073002) (lf 128107132035271) (lf 128107132035271)) (lf 3326211)) (node (node (lf 6198790635083801870468) (lf 127557510103144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 8781713106670514438158) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 9002866889763781591090) (lf 53331750395921) (lf 53331750395921)) (lf 3490127)) (node (node (lf 44531361882121) (lf 6272532570977943535624) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996995749) (lf 1098969579281874982) (lf 103915996995749) (lf 103915996995749)) (lf 1925351) (lf 79171280175120)) (node (node (lf 10330573028832560988180) (lf 7231979435594699227144) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685099180) (lf 801737501701455908) (lf 12685099180) (lf 12685099180)) (lf 9224444023324234301610) (lf 100063880069148))) (node (node (node (lf 10000343173) (lf 109959485063240) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 8707908114877520871436) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 1062952877561839658) (lf 13893197963) (lf 13893197963)) (lf 3277077)) (node (node (lf 13624270987) (lf 950363986388828202) (lf 13624270987) (lf 13624270987)) (node (lf 7449436199) (lf 846766899831537684) (lf 7449436199) (lf 7449436199)) (node (lf 1990867) (lf 882809993186279486) (lf 1990867) (lf 1990867)) (lf 3375473)) (node (node (lf 114908697043081) (lf 936836692550746120) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930803) (lf 114361021759568) (lf 34638441930803) (lf 34638441930803)) (lf 7852564549) (lf 6862900447727854010392)) (node (node (lf 1302559) (lf 8559928838321111941132) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 103365099323428) (lf 12819325087) (lf 12819325087)) (lf 16040943823) (lf 112158508154908))) (node (node (node (lf 13355786375) (lf 1071972718918615048) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915941000) (lf 846766899428884494) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062963875027697860) (lf 130853695766584) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3162411)) (node (node (lf 112709673787531) (lf 1044951123972915250) (lf 112709673787531) (lf 112709673787531)) (node (lf 30240126951443) (lf 936830091722686484) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510288981) (lf 1099005865044639848) (lf 6510288981) (lf 6510288981)) (lf 3383707)) (node (node (lf 12013707411) (lf 846767998537875464) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 127554087092280) (lf 35737953542169) (lf 35737953542169)) (lf 7449927719) (lf 7527172385566955733016)) (node (node (lf 88521290481808) (lf 1098966279404814348) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 9003083054849314373668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2007157) (lf 918821191845249054)))) (node (node (node (node (lf 155659) (lf 954862083492184116) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 8781415867995595816972) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165191) (lf 882808892198256678) (lf 13893165191) (lf 13893165191)) (lf 2056431)) (node (node (lf 110511187370119) (lf 116011094409236) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351139264859242508) (lf 855761998687174670) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 936862535504150670) (lf 1071986465498316908) (lf 936862535504150670) (lf 936862535504150670)) (lf 3522881)) (node (node (lf 113810124972175) (lf 6124949611188743929864) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273685835922) (lf 1062939682751217700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1024029) (lf 900799095143366672)) (node (node (lf 954846693886673028) (lf 9002812823478508863496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 792724804888477732) (lf 105015911211163) (lf 105015911211163)) (lf 1049465172316979368) (lf 94564442800156))) (node (node (node (lf 1089541) (lf 954873077803057216) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 882782497342423052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 9002812842170206535722) (lf 114912455598217) (lf 114912455598217)) (lf 3211529)) (node (node (lf 7379454317793767399558) (lf 950352990869733412) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 96767761874964) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 104466221613112) (lf 5436416017) (lf 5436416017)) (lf 3375457)) (node (node (lf 79724190736521) (lf 8707502788712033533960) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 103365502828586) (lf 134702322573477) (lf 134702322573477)) (lf 1925283) (lf 954842294161932304)) (node (node (lf 87971199090824) (lf 8560172030501967134728) (lf 87971199090824) (lf 87971199090824)) (node (lf 35738356244535) (lf 1062946280089419812) (lf 35738356244535) (lf 35738356244535)) (lf 7315497005) (lf 109955995140124))) (node (node (node (lf 11074117765) (lf 113258019946574) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 747685508603494414) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 8781587021274110623786) (lf 44535388872717) (lf 44535388872717)) (lf 3359007)) (node (node (lf 1155085) (lf 1062965521945559082) (lf 1155085) (lf 1155085)) (node (lf 7449600039) (lf 8707610881700160389140) (lf 7449600039) (lf 7449600039)) (node (lf 134704470204565) (lf 1071961177536184382) (lf 134704470204565) (lf 134704470204565)) (lf 3482023)) (node (node (lf 97317584773257) (lf 6125057697579801018376) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015642841255) (lf 134152231059572) (lf 105015642841255) (lf 105015642841255)) (lf 16443580645) (lf 7822176175558769311768)) (node (node (lf 88521357615247) (lf 846758103201513484) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028280) (lf 1062939679261130788) (lf 175926223028280) (lf 175926223028280)) (lf 7449976913) (lf 116554675683356))) (node (node (node (lf 891803995215036551) (lf 950352989259120652) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 7181017131) (lf 8560036925811680657422) (lf 7181017131) (lf 7181017131)) (node (lf 1062963875027648652) (lf 114361827197008) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3506479)) (node (node (lf 112711552868493) (lf 116011630624824) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031301390908245950482) (lf 936852086518841364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728715) (lf 8560172060188781084734) (lf 1728715) (lf 1728715)) (lf 10939269148)) (node (node (lf 46732801122323) (lf 792727002032717832) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511056563710617616424) (lf 107764757299268) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 15638257863) (lf 756691601501437980)) (node (node (lf 352291) (lf 846766899294666764) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 96768163774502) (lf 112713432342661) (lf 112713432342661)) (lf 112434676543674628493180980) (lf 837761893963087912)))) (node (node (node (node (lf 1204357) (lf 927841584031465526) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 103365905317900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 8781587019075087368230) (lf 57729796874309) (lf 57729796874309)) (lf 16779165886)) (node (node (lf 110510650499205) (lf 116009483894820) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577771) (lf 936852086116188174) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 1098976173398360114) (lf 1712209) (lf 1712209)) (lf 3227973)) (node (node (lf 927820697673220230) (lf 846753704886501384) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864371) (lf 96768164626470) (lf 64325255864371) (lf 64325255864371)) (lf 827459) (lf 79171279880208)) (node (node (lf 2080579607) (lf 1062924286098341896) (lf 2080579607) (lf 2080579607)) (node (lf 7010609527555859234970) (lf 8560036937906308562980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16846266603) (lf 927840484519739420))) (node (node (node (lf 4630585349) (lf 112158508154944) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 855787292689154060) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 936842186350592042) (lf 936859236700815496) (lf 936859236700815496)) (lf 3178765)) (node (node (lf 2885787659) (lf 1071972720797663268) (lf 2885787659) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 882793497827508244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858284177) (lf 130854501072952) (lf 114912858284177) (lf 114912858284177)) (lf 3514795)) (node (node (lf 88520417992841) (lf 738678308946083848) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702859460757) (lf 1044928582776586282) (lf 134702859460757) (lf 134702859460757)) (lf 1876069) (lf 837753097467166744)) (node (node (lf 87971199090824) (lf 9002947931467330224136) (lf 87971199090824) (lf 87971199090824)) (node (lf 35738356211743) (lf 846774597486788644) (lf 35738356211743) (lf 35738356211743)) (lf 130307497500845) (lf 6442975260))) (node (node (node (lf 13221798021) (lf 950349690455752712) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 103364831592462) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 97868346490930) (lf 130306155323595) (lf 130306155323595)) (lf 3195173)) (node (node (lf 42334217805837) (lf 14161510576) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390276241) (lf 96766955814932) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098995421161226388) (lf 1062957276816310340) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277173)) (node (node (lf 6493974569610265067656) (lf 846766899026231304) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12752183462) (lf 936846589766008882) (lf 12752183462) (lf 12752183462)) (lf 15906676933) (lf 819738699360550936)) (node (node (lf 104464343359642) (lf 96767761809420) (lf 104464343359642) (lf 104464343359642)) (node (lf 21475369016) (lf 882808892064038948) (lf 21475369016) (lf 21475369016)) (lf 202317522370640) (lf 6862999530218191224862))) (node (node (node (lf 40134926016521) (lf 116011094343692) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204227498123) (lf 7674611224670521081870) (lf 129204227498123) (lf 129204227498123)) (node (lf 1504246261309030414) (lf 134153036497012) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 3227955)) (node (node (lf 7527046280383705464964) (lf 116011228954686) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133602945179827) (lf 9002947938064399990804) (lf 133602945179827) (lf 133602945179827)) (lf 1663131) (lf 10939760668)) (node (node (lf 46732801187861) (lf 8560054936911655288840) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 130854501482606) (lf 34638576115755) (lf 34638576115755)) (lf 15503777959) (lf 927828389891653660)) (node (node (lf 1400995) (lf 747674507715854348) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 1062946280223637542) (lf 125907840311429) (lf 125907840311429)) (lf 16443547861) (lf 7822338313941447966760)))) (node (node (node (node (lf 1204359) (lf 7527172402059630149686) (lf 1204359) (lf 1204359)) (node (lf 3691323431) (lf 1062946278478807052) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877768) (lf 96768432209962) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 3219847)) (node (node (lf 92919001391241) (lf 14161510560) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884139) (lf 8560172033800502018062) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223439) (lf 1062952878098710578) (lf 6510223439) (lf 6510223439)) (lf 3424585)) (node (node (lf 1187857) (lf 8707493781512778776584) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 882796797167697958) (lf 31339638464533) (lf 31339638464533)) (lf 1925349) (lf 756683906530738192)) (node (node (lf 31337759301653) (lf 936852085713534984) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224218816401005428890) (lf 6567806592340562624548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16040943819) (lf 100059853537308))) (node (node (node (lf 2483200005) (lf 8322285632) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1062952875548573708) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 855787294702420010) (lf 13893214411) (lf 13893214411)) (lf 3326221)) (node (node (lf 11476770955) (lf 116010289283114) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1098966279941685268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791167120) (lf 1062957271447273528) (lf 114912791167120) (lf 114912791167120)) (lf 3309929)) (node (node (lf 114909770817679) (lf 801728703729385480) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098981675319574676) (lf 11812470840) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7047258149) (lf 927825091356753944)) (node (node (lf 12550627475) (lf 6272532573176966791180) (lf 12550627475) (lf 12550627475)) (node (lf 4228341791) (lf 8560090981101837107236) (lf 4228341791) (lf 4228341791)) (lf 130307833036972) (lf 109957605818396))) (node (node (node (lf 2617319431) (lf 950357387037261832) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915957412) (lf 1071944681774759950) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323589) (lf 104465416306744) (lf 130306155323589) (lf 130306155323589)) (lf 3326245)) (node (node (lf 81000834017453136398098442) (lf 130856045117550) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879645328) (lf 846774596413046804) (lf 11879645328) (lf 11879645328)) (node (lf 581655) (lf 1071971073140834384) (lf 581655) (lf 581655)) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 8781388844198808289288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772813337) (lf 12617777208) (lf 31339772813337) (lf 31339772813337)) (lf 15369543845) (lf 918817891968090136)) (node (node (lf 88521357598865) (lf 882793497290637324) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663171) (lf 1071960076413943844) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 954849988058808350))) (node (node (node (lf 79791760605864921497911300) (lf 1098994316951322636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 9002776797980024717326) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967751) (lf 936856486444400708) (lf 131405666967751) (lf 131405666967751)) (lf 3277113)) (node (node (lf 1171471) (lf 129756533588076) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 96768030408740) (lf 102816619585683) (lf 102816619585683)) (lf 794701) (lf 98966986031156)) (node (node (lf 99516071190675) (lf 103365905285128) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559987) (lf 1044942876427747396) (lf 105016045559987) (lf 105016045559987)) (lf 7047028777) (lf 819747494782369820)) (node (node (lf 88255274378863047984037892) (lf 8781397853597086302220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 103365233541158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007273) (lf 94566322012204))))) (node (node (node (node (node (lf 155653) (lf 7600878312461798129716) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 7674611223571009454092) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 1071947978161717286) (lf 15503794375) (lf 15503794375)) (lf 16846315707)) (node (node (lf 92918464454791) (lf 950350790772703252) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 1062946278613024782) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 1071971072335528016) (lf 131405532717199) (lf 131405532717199)) (lf 3440961)) (node (node (lf 113809185431691) (lf 1062965524495695952) (lf 113809185431691) (lf 113809185431691)) (node (lf 8929061901273753084066) (lf 882795697656070180) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 696349) (lf 711647907975233552)) (node (node (lf 117110136316053) (lf 1062946278210371592) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399648923) (lf 1062977066146562152) (lf 103916399648923) (lf 103916399648923)) (lf 15638241449) (lf 92365419511836))) (node (node (node (lf 1335443) (lf 102262903668794) (lf 1335443) (lf 1335443)) (node (lf 819747502366670982) (lf 9002812825677532119052) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614601) (lf 1071953479746830378) (lf 114912455614601) (lf 114912455614601)) (lf 3350935)) (node (node (lf 7379382255801213173892) (lf 129756533358700) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 738678309751390228) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448785) (lf 9002947954557074407474) (lf 5436448785) (lf 5436448785)) (lf 3539279)) (node (node (lf 1225023080250851340) (lf 792711608869699592) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103915996995733) (lf 96768433061930) (lf 103915996995733) (lf 103915996995733)) (lf 1990887) (lf 7600977371862391160848)) (node (node (lf 10330573028832560988168) (lf 7674701293364533772296) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916332548268) (lf 96768029556772) (lf 103916332548268) (lf 103916332548268)) (lf 1941613) (lf 102258876825628))) (node (node (node (lf 11074084997) (lf 927853679867445324) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 8781695091172493295628) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 1071960076816597034) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293461)) (node (node (lf 11476885643) (lf 950367284923760682) (lf 11476885643) (lf 11476885643)) (node (lf 4228210703) (lf 7674584206371291693076) (lf 4228210703) (lf 4228210703)) (node (lf 1728659) (lf 936853188714823742) (lf 1728659) (lf 1728659)) (lf 3408241)) (node (node (lf 97317584773261) (lf 1044923083607834632) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339772796967) (lf 127555161292904) (lf 31339772796967) (lf 31339772796967)) (lf 7852564517) (lf 6641584554839210524696)) (node (node (lf 157234323775510) (lf 8707502790911056789516) (lf 157234323775510) (lf 157234323775510)) (node (lf 12819292319) (lf 855774093315080228) (lf 12819292319) (lf 12819292319)) (lf 16040911055) (lf 954876376337989660))) (node (node (node (lf 11208351879) (lf 1098994316682887176) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 8781388847497343172622) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 134152230699064) (lf 936861435992506508) (lf 936861435992506508)) (lf 3244331)) (node (node (lf 112711552835723) (lf 1062965522482430002) (lf 112711552835723) (lf 112711552835723)) (node (lf 63225610018867) (lf 1062930883168108564) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510288969) (lf 1071986466303623276) (lf 6510288969) (lf 6510288969)) (lf 79169333723152)) (node (node (lf 12013756563) (lf 7674593206973476683784) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 129753110380600) (lf 31339638497305) (lf 31339638497305)) (lf 7986798631) (lf 7822320290746845429784)) (node (node (lf 10805772432) (lf 792723703766220812) (lf 10805772432) (lf 10805772432)) (node (lf 97926681115943859833552900) (lf 792727004045983782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727329169461) (lf 927828391100006430)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964368785460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9002776796880513089548) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503777927) (lf 936852087726800934) (lf 15503777927) (lf 15503777927)) (lf 2056383)) (node (node (lf 110512261111943) (lf 950367283447365652) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 936826793187803150) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656526) (lf 103366038847538) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3547567)) (node (node (lf 113810124955787) (lf 6272523563778688778248) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 1071946882005975076) (lf 1482805) (lf 1482805)) (lf 193520556769360) (lf 918813493921284112)) (node (node (lf 954862087250813074) (lf 103363220275208) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001528610987) (lf 6567788577942053109796) (lf 138001528610987) (lf 138001528610987)) (lf 7315742763) (lf 94566321848348))) (node (node (node (lf 872488965) (lf 109957605818432) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 1044912086343680012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 103365501976618) (lf 128106595131529) (lf 128106595131529)) (lf 3227913)) (node (node (lf 7379454317793767399556) (lf 950357388916310052) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884133) (lf 801728704534691860) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223377) (lf 114361826410552) (lf 6510223377) (lf 6510223377)) (lf 3440993)) (node (node (lf 88520417992845) (lf 8781289765007005958152) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322573461) (lf 855777398426681386) (lf 134702322573461) (lf 134702322573461)) (lf 1990851) (lf 79173159485456)) (node (node (lf 10738671764) (lf 8560226073697495678984) (lf 10738671764) (lf 10738671764)) (node (lf 4362592315) (lf 1071953479344177188) (lf 4362592315) (lf 4362592315)) (lf 68726792233005) (lf 112155286831132))) (node (node (node (lf 13221601413) (lf 116556554829908) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 765699907113009166) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 8707908131370195288106) (lf 59928820162573) (lf 59928820162573)) (lf 3473695)) (node (node (lf 42332338626571) (lf 1071972721200316458) (lf 42332338626571) (lf 42332338626571)) (node (lf 7449403407) (lf 765693304271880212) (lf 7449403407) (lf 7449403407)) (node (lf 134154714497220) (lf 1098982775300456510) (lf 134154714497220) (lf 134154714497220)) (lf 3506545)) (node (node (lf 114909770817673) (lf 792723703497785352) (lf 114909770817673) (lf 114909770817673)) (node (lf 104465887019174) (lf 97867272749106) (lf 104465887019174) (lf 104465887019174)) (lf 15638241477) (lf 6862963498122637312024)) (node (node (lf 105014166282395) (lf 738678309214519308) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028280) (lf 1071946878650089508) (lf 175926223028280) (lf 175926223028280)) (lf 7449944145) (lf 116556554731548))) (node (node (node (lf 1122313) (lf 116010289037324) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 6567806580245934718990) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 127555966730344) (lf 1695823) (lf 1695823)) (lf 3522863)) (node (node (lf 112711552835717) (lf 127557509644344) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031319405306755432466) (lf 1044938477575929876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2056403) (lf 8560226103384309628990) (lf 2056403) (lf 2056403)) (lf 113260637044764)) (node (node (lf 29139004497941) (lf 765686707202113544) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511025036863824265240) (lf 114361827065936) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15638257831) (lf 819741997224149020)) (node (node (lf 417827) (lf 7231862344203410636812) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 103365905530918) (lf 117111478853765) (lf 117111478853765)) (lf 13724936101521842143284) (lf 92365419708456)))) (node (node (node (node (lf 1335429) (lf 954863182198341686) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 882802293383659532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 8707908129171172032550) (lf 44535120437257) (lf 44535120437257)) (lf 3162371)) (node (node (lf 92919001325701) (lf 116009618112550) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460059301) (lf 1044938477173276686) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465229) (lf 855787295239290930) (lf 5436465229) (lf 5436465229)) (lf 3260741)) (node (node (lf 927828394321764490) (lf 7231754255613330292744) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 29140480991253) (lf 801732003874881574) (lf 29140480991253) (lf 29140480991253)) (lf 942183) (lf 79173158928400)) (node (node (lf 3691192343) (lf 1071931485487300616) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 8781397866791225835556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906726091) (lf 98962489376796))) (node (node (node (lf 1409392645) (lf 113256140750912) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 882808890453426188) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044945627757707400) (lf 1044928579018096682) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3195149)) (node (node (lf 2885804043) (lf 1098994318561935396) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 936836693356052500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724066449) (lf 134153036005432) (lf 114912724066449) (lf 114912724066449)) (lf 3539297)) (node (node (lf 97316511015049) (lf 747685508200841224) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322458773) (lf 1062942981286101034) (lf 134702322458773) (lf 134702322458773)) (lf 7315726437) (lf 83567178907672)) (node (node (lf 10671579283) (lf 8781695088973470040072) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 7010564478907416199204) (lf 4362592287) (lf 4362592287)) (lf 130307833233612) (lf 8322023452))) (node (node (node (lf 7231862348606289805445) (lf 950350789967396872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 882793497424855054) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 103366039830578) (lf 114912724082829) (lf 114912724082829)) (lf 3227941)) (node (node (lf 80999653353768227677749252) (lf 116012436815952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318323159184) (lf 103365905383444) (lf 97318323159184) (lf 97318323159184)) (node (lf 729159) (lf 1071964476071067716) (lf 729159) (lf 729159)) (lf 3309941)) (node (node (lf 7674566190327676371080) (lf 7231862342004387381256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 104465887019174) (lf 1044932980823097394) (lf 104465887019174) (lf 104465887019174)) (lf 15906676901) (lf 7379517368183718068248)) (node (node (lf 855771900802187406) (lf 801728703997820940) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 565315) (lf 936852087592583204) (lf 565315) (lf 565315)) (lf 202317522337872) (lf 7600869293167915466782))) (node (node (node (lf 40134926082057) (lf 950367282910494732) (lf 40134926082057) (lf 40134926082057)) (node (lf 837764100167843978) (lf 8560054940210190172174) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1504262754050629646) (lf 936853187909517374) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 3359031)) (node (node (lf 918828891648401546) (lf 116011631607876) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816485367955) (lf 9003074038853966594068) (lf 102816485367955) (lf 102816485367955)) (lf 2056347) (lf 819747502097350696)) (node (node (lf 83418980840614172431630340) (lf 8707628889501600137224) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1414164371814629418) (lf 134153036365940) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1071984270166769830) (lf 954849988058529820)) (node (node (lf 1466531) (lf 846767998806310924) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 1071953479478394918) (lf 125908377182341) (lf 125908377182341)) (lf 16443547829) (lf 92367299018792)))) (node (node (node (node (lf 1335431) (lf 954863183003811894) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1071953477733564428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 103365905563690) (lf 114912455614661) (lf 114912455614661)) (lf 3285391)) (node (node (lf 110511187435657) (lf 116011228725310) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 8781587005880947834894) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465169) (lf 1071960077353467954) (lf 5436465169) (lf 5436465169)) (lf 3457353)) (node (node (lf 9346855575561) (lf 8781280757807751200776) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 936839992696242214) (lf 64325255864357) (lf 64325255864357)) (lf 1990885) (lf 756683908678221840)) (node (node (lf 31337759285257) (lf 1044938476770623496) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 765702100364902436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943787) (lf 918834384642424860))) (node (node (node (lf 4630683653) (lf 7600977402648716738632) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 1071960074803331084) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 882808892466692138) (lf 15772262603) (lf 15772262603)) (lf 3457297)) (node (node (lf 13624254603) (lf 950357389318963242) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 792723704303091732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912656949392) (lf 1098992666072973368) (lf 114912656949392) (lf 114912656949392)) (lf 3342697)) (node (node (lf 114910844559503) (lf 87970057486344) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857884217955877012) (lf 12617908384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852630117) (lf 954846689523630104)) (node (node (lf 12550627467) (lf 792711609138135052) (lf 12550627467) (lf 12550627467)) (node (lf 4228309023) (lf 8707664933691781955620) (lf 4228309023) (lf 4228309023)) (lf 130307430383788) (lf 109959484866588))) (node (node (node (lf 2617368583) (lf 116007603994632) (lf 2617368583) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 1098966279539032078) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724033677) (lf 114361021104184) (lf 114912724033677) (lf 114912724033677)) (lf 3162407)) (node (node (lf 81000834017453136196747268) (lf 116010422566962) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318323159184) (lf 8707664924895688933396) (lf 97318323159184) (lf 97318323159184)) (node (lf 1540295949652901910) (lf 1098992670905106512) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3219847)) (node (node (lf 1204243) (lf 6272640657369000624136) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 104464342564920) (lf 35737953558569) (lf 35737953558569)) (lf 9003074085041038983332) (lf 954846689523925016)) (node (node (lf 88521290481808) (lf 936836692819181580) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 1098981674178215972) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 86867861569566))) (node (node (node (lf 79791760605869319544422404) (lf 950352989393338382) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 103365905334286) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858267791) (lf 1044942877501489220) (lf 114912858267791) (lf 114912858267791)) (lf 3359035)) (node (node (lf 2080514063) (lf 130856045215854) (lf 2080514063) (lf 2080514063)) (node (lf 133603213631667) (lf 801730904363253796) (lf 133603213631667) (lf 133603213631667)) (lf 1024097) (lf 113260637044800)) (node (node (lf 117108257235091) (lf 855780695350951944) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 1062957274937262148) (lf 105016045559979) (lf 105016045559979)) (lf 13282128667113555558440) (lf 837761893560287260)) (node (node (lf 88255274414891845003001860) (lf 792727002301153292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 855775192826708006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1999080) (lf 94566322274348))))) (node (node (node (node (node (lf 90119) (lf 7600896326860307644468) (lf 90119) (lf 90119)) (node (lf 99517145063557) (lf 8560054939110678544396) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 1098969576328593446) (lf 13490512007) (lf 13490512007)) (lf 16846250171)) (node (node (lf 110510650499207) (lf 950352989795991572) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 1071953477867782158) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 1062977067220303976) (lf 131405532684431) (lf 131405532684431)) (lf 3473729)) (node (node (lf 87420906365063) (lf 1099008065611399276) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 936838893184614436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1024077) (lf 756683904920027152)) (node (node (lf 117110136283269) (lf 1071953477465128968) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001394393267) (lf 1099005863165591656) (lf 138001394393267) (lf 138001394393267)) (lf 128108474212521) (lf 92367298560028))) (node (node (node (lf 1597587) (lf 918844280247222336) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 103363488710668) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147913) (lf 801734195918815274) (lf 128106595147913) (lf 128106595147913)) (lf 3514795)) (node (node (lf 7379454313395251101828) (lf 130856044986478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812916909) (lf 747685509006147604) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510223433) (lf 9003074055346641010738) (lf 6510223433) (lf 6510223433)) (lf 3473751)) (node (node (lf 1225023080250851336) (lf 7674485120582419595272) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702859460787) (lf 801734202898137130) (lf 134702859460787) (lf 134702859460787)) (lf 1892515) (lf 918813495263854608)) (node (node (lf 10330573028832560971784) (lf 8560145008904202862600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685050028) (lf 103365905514532) (lf 12685050028) (lf 12685050028)) (lf 8389501005) (lf 102261024309276))) (node (node (node (lf 13221568645) (lf 954875277631717452) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 8781713105571002810380) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 1098981674580869162) (lf 1679437) (lf 1679437)) (lf 3424537)) (node (node (lf 13624500363) (lf 950373881993625642) (lf 13624500363) (lf 13624500363)) (node (lf 7449436175) (lf 9002749779680795328532) (lf 7449436175) (lf 7449436175)) (node (lf 1744981) (lf 1044939579771912254) (lf 1744981) (lf 1744981)) (lf 3441009)) (node (node (lf 114909770817677) (lf 1062937482117349384) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638441930791) (lf 129754184548460) (lf 34638441930791) (lf 34638441930791)) (lf 6778560549) (lf 6715371531134182948888)) (node (node (lf 157234323775502) (lf 8781289767206029213708) (lf 157234323775502) (lf 157234323775502)) (node (lf 105015844192414) (lf 936838887815708708) (lf 105015844192414) (lf 105015844192414)) (lf 131407344877774) (lf 113256140750876))) (node (node (node (lf 13355835527) (lf 950340894631034892) (lf 13355835527) (lf 13355835527)) (node (lf 3959791659) (lf 792724803412082702) (lf 3959791659) (lf 3959791659)) (node (lf 1062963875027697804) (lf 104466222547006) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3391789)) (node (node (lf 95117487743109) (lf 1098994319501459506) (lf 95117487743109) (lf 95117487743109)) (node (lf 92484965266054652776169490) (lf 1098959680723943444) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510288921) (lf 1099008064067895404) (lf 6510288921) (lf 6510288921)) (lf 79169334018064)) (node (node (lf 945853788618653843) (lf 8560036922513145774088) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35737953443865) (lf 134151156957240) (lf 35737953443865) (lf 35737953443865)) (lf 6912794663) (lf 954846690329395224)) (node (node (lf 303139) (lf 6567779557548658819084) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 765703199876530214) (lf 117111747322053) (lf 117111747322053)) (lf 13724936101522781798452) (lf 86869740879902)))) (node (node (node (node (lf 1106053) (lf 837769592691966006) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 801737500090843148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1044938478783889446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958079)) (node (node (lf 84122371432581) (lf 1044951121959649300) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511147) (lf 855787292823371790) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416623758) (lf 855781789896474674) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3178821)) (node (node (lf 113810124955783) (lf 792710509358055432) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579237) (lf 1098968479770247204) (lf 31339638579237) (lf 31339638579237)) (lf 843877) (lf 927820693310242832)) (node (node (lf 954862087049461892) (lf 936823494652919816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816351084699) (lf 747687701855387684) (lf 102816351084699) (lf 102816351084699)) (lf 7449960491) (lf 819754091852234780))) (node (node (node (lf 1409359877) (lf 109959484866624) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1062926485121597452) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 855777391849963562) (lf 128107132035209) (lf 128107132035209)) (lf 3293449)) (node (node (lf 1138699) (lf 116009483042852) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 87970862792724) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858317001) (lf 127555966140472) (lf 114912858317001) (lf 114912858317001)) (lf 3473761)) (node (node (lf 97316511015053) (lf 720657313366704136) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996881045) (lf 882798996190953514) (lf 103915996881045) (lf 103915996881045)) (lf 1990819) (lf 810731499300290584)) (node (node (lf 10268868744) (lf 8707800026287440527368) (lf 10268868744) (lf 10268868744)) (node (lf 35738356244511) (lf 1098975077108449316) (lf 35738356244511) (lf 35738356244511)) (lf 110016824868412175078228012) (lf 113254932676636))) (node (node (node (lf 11074183301) (lf 950340894362599432) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 96767761825806) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 8781695107665167712298) (lf 59928551661581) (lf 59928551661581)) (lf 3490079)) (node (node (lf 42333143965709) (lf 1098994318964588586) (lf 42333143965709) (lf 42333143965709)) (node (lf 1360147563424301070) (lf 846770198366470164) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 117112082825364) (lf 936856487249707076) (lf 117112082825364) (lf 117112082825364)) (lf 3178869)) (node (node (lf 114910844559497) (lf 6567779555349635563528) (lf 114910844559497) (lf 114910844559497)) (node (lf 12752183474) (lf 103366039699506) (lf 12752183474) (lf 12752183474)) (lf 15638241445) (lf 7379508360984463310872)) (node (node (lf 105014166282383) (lf 747685508469276684) (lf 105014166282383) (lf 105014166282383)) (node (lf 21475369022) (lf 1098968476816965668) (lf 21475369022) (lf 21475369022)) (lf 7315726417) (lf 8322285596))) (node (node (node (lf 22541666230281) (lf 950357387305697292) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431499) (lf 765690005736996878) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806735) (lf 129754989985900) (lf 61028331806735) (lf 61028331806735)) (lf 3162419)) (node (node (lf 774698310208405636) (lf 129756532932664) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 1062952876085444628) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728667) (lf 9003074061943710777406) (lf 1728667) (lf 1728667)) (lf 10939531292)) (node (node (lf 46731190542357) (lf 846770197561163784) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511056563710483300376) (lf 127555966599272) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 16040911047) (lf 900806791724777500)) (node (node (lf 1351843) (lf 9002749775282748817420) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 936845490657034278) (lf 125908377247941) (lf 125908377247941)) (lf 16443662549) (lf 92367298756648)))) (node (node (node (node (lf 1597573) (lf 100062001102902) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 936845488912203788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8781695105466144456742) (lf 57729259970569) (lf 57729259970569)) (lf 3187075)) (node (node (lf 110511187370117) (lf 116009886548010) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 1062952875682791438) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 936852088532107314) (lf 5436465225) (lf 5436465225)) (lf 3293509)) (node (node (lf 927828394321764486) (lf 7674476113383164837896) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987412517) (lf 91270202982438) (lf 64324987412517) (lf 64324987412517)) (lf 106994141370981130044981282) (lf 6198817656675055681552)) (node (node (lf 3691241495) (lf 855787292420718600) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 9002758795676143108132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906726059) (lf 98964368424988))) (node (node (node (lf 2483134469) (lf 113258019799104) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 936852085981970444) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249747592) (lf 1062942977796014122) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3244301)) (node (node (lf 9597722763) (lf 950352991003951142) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1044923084413141012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912791199944) (lf 1062953972912341048) (lf 114912791199944) (lf 114912791199944)) (lf 3309923)) (node (node (lf 114908697059465) (lf 765699906710355976) (lf 114908697059465) (lf 114908697059465)) (node (lf 846776247694688404) (lf 1098971778305130538) (lf 846776247694688404) (lf 846776247694688404)) (lf 7852597349) (lf 900803493189877784)) (node (node (lf 10671579275) (lf 8781713103371979554824) (lf 10671579275) (lf 10671579275)) (node (lf 4228341815) (lf 7231925407792333471780) (lf 4228341815) (lf 4228341815)) (lf 130307833233580) (lf 927851479636181020))) (node (node (node (lf 1105927) (lf 950352988990685192) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 1044923084010487822) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 1098976177425383474) (lf 130305886871749) (lf 130305886871749)) (lf 3260709)) (node (node (lf 81000833945388945089052676) (lf 127557510234216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879678120) (lf 1098975076034707476) (lf 11879678120) (lf 11879678120)) (node (lf 974937) (lf 1044949475376562256) (lf 974937) (lf 974937)) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 7674584199774221926408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737953558581) (lf 1062947379332612146) (lf 35737953558581) (lf 35737953558581)) (lf 16443547845) (lf 7527091320773662916632)) (node (node (lf 104464343359630) (lf 87970325921804) (lf 104464343359630) (lf 104464343359630)) (node (lf 1614019) (lf 1044938478649671716) (lf 1614019) (lf 1614019)) (lf 202317388120144) (lf 819741997895434270))) (node (node (node (lf 79790579942186610048679940) (lf 950373879980359692) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 8707628892800135020558) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322920481182758518798) (lf 1044939578966605886) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3178809)) (node (node (lf 918828891447050372) (lf 116012436914256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213615283) (lf 747687708834709540) (lf 133603213615283) (lf 133603213615283)) (lf 137453047988378) (lf 92369916264488)) (node (node (lf 83418980840616371454885892) (lf 8781415865796572561416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 172627486793778) (lf 936853186835775550) (lf 172627486793778) (lf 172627486793778)) (lf 1908841) (lf 86867861291036)) (node (node (lf 1351717) (lf 8560036924712169029644) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 801731996895559718) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443416757) (lf 7527082324569524437036)))) (node (node (node (node (lf 1204363) (lf 100063880413238) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 1098975075497836556) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 936845490925469738) (lf 128106595147973) (lf 128106595147973)) (lf 3293443)) (node (node (lf 110512261177481) (lf 116011631378500) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511141) (lf 8707908115977032499214) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448841) (lf 1098981675117740082) (lf 5436448841) (lf 5436448841)) (lf 3359055)) (node (node (lf 44531361898509) (lf 720654014831771656) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 1044926383753330726) (lf 64325255864341) (lf 64325255864341)) (lf 1876163) (lf 900799095143661584)) (node (node (lf 48932092846101) (lf 1062952875280138248) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399665325) (lf 846770199440212004) (lf 103916399665325) (lf 103916399665325)) (lf 16846250155) (lf 927841584031383580))) (node (node (node (lf 4630814725) (lf 918844281589432392) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 9002866868873060663308) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 936852087995236394) (lf 13758980235) (lf 13758980235)) (lf 3522833)) (node (node (lf 10403045515) (lf 116009885696042) (lf 10403045515) (lf 10403045515)) (node (lf 4228210727) (lf 6567779561946705330196) (lf 4228210727) (lf 4228210727)) (node (lf 1745107) (lf 1062977062656868408) (lf 1745107) (lf 1745107)) (lf 3342701)) (node (node (lf 88520417976457) (lf 103364831543304) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675319459988) (lf 104465417109566) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7315693637) (lf 83569326391320)) (node (node (lf 837756402512576650) (lf 846754804666581004) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309471) (lf 8781451909986754379812) (lf 105015911309471) (lf 105015911309471)) (lf 1957999) (lf 954875276826345500))) (node (node (node (lf 9597689991) (lf 116011094310920) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 792723703900438542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 127555160834104) (lf 130306155323533) (lf 130306155323533)) (lf 3211559)) (node (node (lf 81000834017453136398098436) (lf 116011094655026) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 9002812830075578630164) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 1062977068025610344) (lf 1728711) (lf 1728711)) (lf 3391869)) (node (node (lf 3422724115) (lf 792724803009429512) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 107762877497400) (lf 35737953558553) (lf 35737953558553)) (lf 7449944167) (lf 83569326686232)) (node (node (lf 10805821592) (lf 1044923083876270092) (lf 10805821592) (lf 10805821592)) (node (lf 46734412161093) (lf 9002947946860493013028) (lf 46734412161093) (lf 46734412161093)) (lf 16846315699) (lf 86869740617758))) (node (node (node (lf 79791760605869320014209030) (lf 1071972719321268238) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 882802293517877262) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 1071964475265761348) (lf 131405666967695) (lf 131405666967695)) (lf 3350935)) (node (node (lf 5301739535) (lf 134154580099188) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 90170691354660) (lf 133602945163411) (lf 133602945163411)) (lf 794653) (lf 10939531328)) (node (node (lf 117110136283283) (lf 882802293115224072) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 1098986071956291652) (lf 105016045559963) (lf 105016045559963)) (lf 15638257865) (lf 92363272028188)) (node (node (lf 88255274414894044026257412) (lf 6567806579146423091212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 936839987327336486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056435) (lf 6863008549512073887796))))))
set_option maxRecDepth 524288 in
private def p25621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d46c84d2d9b26249a695c2c7124d07760ee89651a5601946968d8b1335364e2b6824d1a7934b64c781f5041a255c117823f1a5a08a26c5cd8b12e20a9448b80b3041a255c01b82a7135e16342a0827f131e07d40f381fb0ca2194c36d86dd0cc619e413683711b2626941db83ad1b2a365c1d289b3063a0daa6cbc98f061a0daa6cac98f041a255c0b1893106360daa6c9c2a7135e07744b28d2b00ca07d41a58225045a09342b889ad0b9226c2695cd8b12e2249c16282c71ad226920eecd8b12e2361c69581dd128536460b1832d0749077609c81dc9b1f073c1e34d8d8b1217f26c5c28f1335362606082789b0f0afc4d24d8587aa113c1f24d83888e03626aecd5d02211a5e35486968d9f08344ab82810d9d36060b18049031135fe05d82749afb10442be4d7b880e00a26bcc0b301b935de1ea84c907c535d60fa85230a5208b400d830a9ae707d400c801f045a14941854d7180a2132c0c74d6f80d208aa6b6c57309c134360288d0c9ad716442db4d698c1e26c26b3c1bd037600a26b2c065045918d636e86348c2b1854006420d841a26026b1c1bb072d35860f4834505d1186630c800c9abf15542db4d5d839e250a6adc59f09ed0ffe1eb846107fd35661ea854309920f926abc1ef009e0cbc10b4d5588ae13da337c6db0cdd354e27884668c43188436a4d5187ae0ffa6a7c06909c135362b4858a9a8f1a54369c6c10da518762ec86950c3a1b4c2f44d4583de012c155820e9a7b01941144d2d8ada26b235fc1ef1a5916f60f785bc8c4b189435f4d378db619724d4c1ef00a6156c10a45af8a7a0f5401c844f07ca17942d7498987b2019c243856f081d1b3e69789708c8b16d430dc5930b2a13da111c5310052088c1a9461783de15642ee821700260c1a106c1ef1a6e263c69e89310c2e0c34188831f041a26244cd89b3048a15644b2821700260e941bd86448c2f34f44988d3703de186c1228d31135208346aa8d45134a1b3c109800f045208942b68341069626b44c4853902be266c19889b30992176430b82ea9a8b186c6aa8245041a35446a646cf9a7a24c42ac89b31a6e186c1228d310a9e10e46a385330a3234fc4b88d55041a26a401e83d503de089c114805700ca249c05a8d4f1a8a26941a5898902be176400685e90d9e18526a7c3411a7a24c42ac89b31a6e186c1228d310a9e10e46a385331aaa08346a689a50696353a69fc24503de354c10985190a3634fa6aac245041a34dc0f781eb03da25c44c48d530426146428d822705de09da6a9c00f002208a429182789aa309141068d3703de0dc46a2897104ee09d428d8011042535161b98d44841b34dc69889a903de0844106820e8d9f1b6c3674d4d931e35341a18d459a8a26226a6cd3d1a6e186c1228d31135235346a28931136613242a18d4f9312176469486178cde185c36785e89a9b186c1228d3703de15641088331133535062cb82788c8b19144d24d2982be0b9a322c2bf1a5225c230dcd3712ca186c322897103de2694694c2cb059234a2322c61b134a0afc4b2461b8c3626cc322899b135e156469b81ef0662085c008804b00a6245c4d4846b089e1fdc142897106fa09d233bc66f0db619da322c9650c3626cc2ac8d371a81186e4b28d37131e186c4c4864506820d1c4d28d231335352e33886329a4707bc1918d229a930f5c029855b07f5351e26384c91352343e1eb80530ab60ff2322c9650c36262469e89311a6e07bc32284c91a1d19164b28d370c3626240f786451a1f26a4029855b1a8a085a322cd3d126200f46a38253135a34dc11781e90c8a185c32e8d0e8c8b0f5429b868f0d9e0f9432285ec9a8f34dc16b4645888e169c2dd89ae8c4318843224d458646266a338c6db0cc5186e0f48d3d126234dc4c7815f0bb20d14175866f0c2e1b3c30d8d311352150c26485e88c3734dc4c7834503d2176469e893102be0bac338861b0cbe08bc12989ad1a1f343c02e89431a87249c09c82d89a8316dc2c8859713620b0c4b84d3f8452006413c4d3d9a7a0cbc4cd4d3d809e34dc0f782171a77153c69cc5590bf934de14f899a9a6b10fc23341dd839e077231cc6a90c7134ce31b86938dae1a4a1d2c5dd0611083602789310096245c015801107aa07bc28d85330aaa156410689af1366113c26483e50d1e185c331827912e207ac2c680b3050a09b41b883a5133534c60f780530ab6084a32ac6d70ca934be1c1899a9a5b15642ee83090026085a695c2c1124d34a649389b11a4f0304692c59d04f1348e1bd85bd86060c14009851d042d16ee2dd851b0b79045e371864a822b045400c811695db2f5c1908aec92fb25ac4af82bf12f9348606384f69a3f25f449282c512d53476060859704f91a76365869c9a3702ec14880ee9a33107c2704d178b3a171a68acc5f0b9e3182689c6070c0a14c2688cd0103b206dc0144d0f8ac20872686c3d70996155c1ff45998b36166427b4d0b836e0322351c1ef03e2097a313c6270d4534260c281ae9a0f100c21d84af0915341630185df0611340e4af89790472260a1cac59d04f90e4e1ca84f5072534060da81d899ff170c0894cfd8372074a67dc3b319ed33e62e685cb19bd33de0cb81c499eb139c28640bd817202f427b49ed82c60c1a4aac1e703f524564aa8037006224524aac9ed005a2552679c04901e1) (q (ReplayFast.packedGroup 6 0x33de2ad8d5087730ee467b4e258ad2171a711c04d07f538861e2834e9c3f13c42344e1d878a184a70dc5890b0a0fea70cc01b0311385e02480ee9c2b10f429842f385e6133a709c39109ed384600f81889c1f180c27b4485818234921edc599090a0f6a706c4030915382e21f84649c13011c1fc4e078aa216da702c43d09ed380e04f85891be9380631386cc9bff05840e84dfd878a074a6c2c43b091134ae29d89548a2f187c28b40f981f2083419c4d298a9a0fea4d7c13301223442371c21f06a51b86029855b042d1b76177834c8db7367402883fa88a7114c27b46d78b8211da368c58908711b2e02f806309151b0603184e087df0fbc6ce46bd8bde34aa35bc5910b711876189861c83f7151c0fd46a983e626ba353c53f1b0907b60f68d2885d707b417542e983da0ba2176c1ed05d90b9e0f682e684db07ac13643e187aa0f821f1c3d507c50f961ea83e483ff079c0ff41fd83ce07f20fcc1e703f118b636b862c8c331b7430c46998dba1b42348c6dd0d21194e36e86528c7b1b2c31e46678dc2199a33ec6e30cf919a637186688cff19fc35e467b8cfe1a62317c6a90c5d190e360867a8c471b0432146158db6185228bc6b70a2d137635384dc801b188c0064dfb8ac208760f4821c9b3707d46cd4d59807a35620eec1f103b936260f98d889a7b07c469e496583e6259268ec1f31a390e960fa83a48d7f0cac35f46178656185a682c5711a2d17860fa8d04872b07cc1ca421783de085a10ac1ef04290fde1eb83f687fb0f5c1fe44cf898617820b3c4c502cd08460f78210842707bc109420f83de083a115c1f1045508b60f8822c84eb07cc13a422983e208a2113c1f1044d08960f88224888b12fc26743db87b611121fcc3d707f10fee1eb83fa881f0f64207427d83e609f213bc1f304ed09ee0f9827a84f307cc13c4957841a255a184c1f506110c2e0fa830a860f07d4183430383ea0c0a182c1f5060927b60fa89ec9bf30efc6e74d9383e2364a69fc28d1a7d37de20284e09beb100c25984369be710ec2334df18082028a6f7c40309c137b618f8321178537ae0d681b102fa37126f4c42709c1379e1df834e9bcb16942354de387820d3a363c09d035d1a6e2ea86c70d3537862a7858a9bbf040c08380289bbb064c0e24dbb83de36ea6edc4b108c51b6636c869a8c8f191c36c86850799370e1ae8dc28ce71b5c3394931926213826ecc06d0361375e26284e09b4f100c2598da69bab03a40144be597ca0f4a6e9c40108351b1e36c86c69a830d741e8468d86721a3419d461f801a1aa430f4d2583e63492346c04f042518fe346863e8d3f1b8c34f41a783e635020d0c1a709b206825f2c1a31b6e1a12266c4bf099925c625f89708d931b2c3644a6797ca299c1638bf4830f061c6d44dd183b607440d881ad02063742681cbf10486340a6e8c17b1b8919b6346866c89a312fc2684d2781fa26ce4d983ce8dbf1b7c34141878c060f040dc8d271b9d05fe0c3817f0051373e0dc81d89b9b10ec27b4d6989e611a2358cd690d61372e23f81149b930f046b24dc7813a06c26e2c08f010600a233ac6e30ce91a2e346868a8d431b2c35041a580e206926e1c3b10799349e69383989b830b841bb4dbf878633f2268c18509a1341e0858d069b7b15b42c54dbb8a9e08426dccb5b16ea0c745804db78db2191a325c6810dc6192c0e24db5935a07126c3cd870c9536ce23f85c69b6318042ff85309b5f01240c4801f01ed36b626185ff0bc1134e25f84d299f733ec327c64f1ad335a41e74dab858e31c26d4c6030786184a6d3c10b09153696656831b17a9368e25f84d0899b0f9c2664da1832e34b24d9c6891366071a6cfc5490b6d367625f84cc8d671acc3584d9b82c60c0a6ccc5770bf9365e1d683ce815b101c27040ab8156003c0564d9581fa07226c8c5f10bea14c21a4c35b0691361e37186aa9aff06dc08181d09adf0f343588d698d661a226b2c2ef069d35761df8cfc9a87100c21b46df8dc21b7a696c3af038934ae25f85f30b3214c24d9c6b30c9d1926370864893630ecc67d89ad879a192c3718680931f06dc0e941fb807e07ea4b8c3e7099d259605d8d248cbb01ec32e86db0c5124c60f885731add245e294852b02ca0c22367c04901ed19e633786508cc7079c173800503fd163e09780ee83bb15b46b240f9930226cc07c898f0cf103e6106895703ba245c01b80f91366079c498837107121b3c4b881f90166194436d866304da163c6b44927818a13da0eec1f503ba26cc4d68d7f12e234b44d88d2b016e249c1608965069635ca697c12f05b134b630789b29a5707d40ee89ad1afe25c469581dd025e34b400780ee9a5b26cc0978d5c935b26cc4c7c37b133503e64d9898f041a255c118823f12ca361c4d640f581ea004407c49b3936625c44d281dd12860b146a149b39a5e24c24d7c59704ed24c64cd81dd07450dbe1b783b106d919e64c7820d1262255a0eec98f041a255c0f3827f03ba06644cd828f054e0a944b889af122e15042c68037016634b44d6823f03f6194432986db0dba198c33c826d06e236444d283b7075a0da4498c31b063a24c46c589b29b23266c15389af1a5a26b42e48d689a5b266c0ee8d2d06f60e8419281ae9b0f07d41a5856d049a089a696c99b051e25c40fa89a51b0e25941628d2c9b17) (ReplayFast.packedGroup 6 0x154c1fb4fa5814206ba6bdc68507a50f661ec8d7a9f4718d43154fa185a6055a7cfc09f086d3e765e18c8d062a2b827cdc22d081215c42484f7f8a323dfa7ccc25903ba098a7cbc0b71f253e561288f7a9f27017c0884f9180a633da7c7c04f04293e36100833e9f17058c18440c7818e09f27c4c1ef03e60aca111c1f505f6088a7c3cf850aa613dc30385b49a5310a46944f858aa616542da4f838aaa08527c0c5970b693dfe29185b49efb165c13e4f799ef22d927bdc55905423c927bccab9033a251a7afc25b1ebe098a7bbc407086d3dd62aa82169ee702ec0794e31820a38c27b8c26f07313dbe11082609edb156410a4f6b881612427b4c4031e8d39ae2a98e6a8887100c2214f6784963d9603080a69ec715447648e7b0b693d863018d2107313d7e030822c86f3099c1bc46df8d921a1a304c3cb0dbe18227aec00f002204424d6c0fd076a26b40e44f5b81c2039c0144f5982fa06aa0b3c2f502cd3d5e0fa81f106a13d56261830906a11ca66348c7309922b5224ac437086615346a84081894a128424a872880ff01fc00080809ea70cfc19b85dd061538362598e0c9ea3345462e4d95832a3652693c3b51a4d16e62cb85b89d97126c7654ebb80863aea770c31f1dc1393e1e08e4e9e6f155c79b4df1849637c256fc04515bd3d3e060827483f7079c0fd4f4d85261aa2353c0390d4d3d2e29485250b8e177c3094e6f866a39ba7a4c2f71b593a5e247848d08163a5a7a3c4bf09c1120624085c687b713dc06183da9e8b06e40e8407180e2049a7a1c1db036235fc6e24f419962339c18e8bd895cf026c2c54ac7957e2b9c1878ac69e7f09441094eb59d6a30fa1c5c38b09ed25364a68983175208cc5f8468d84a61a3279ec2531e4d3cee26083d909c116e614985b8993b3274659830f17b53ce61cf82010671110e082844309153cde26583fc9c4f16047134f358b52174a1ffc04d0aa60ffa799c45b1a913cc600780110231392e2b682450a9e392a797c329072d3cb60fa81f307350a7605d829c9e57168c2984df1828237c275cc04b1d713ca605d82749e4f153c792c04b04253c8e2b682269e43153c12a8f1f808a084a78ec6590c5e01da78dc07b1e3318bc32c4f178a4616e2115c57104553c5621780a68cf30b9c33c81fe9e2715c41134f1180ca0892787c06104513c3603082249e170184784c56d04513c1e02c807a9e0b047402c80769dcb19547724f03882212da780cd0504b93bfe2a285d90bcd3bf673b80d485d31764328866f05d13bee20883fb1df3146c13e4ef78496018477ac57104513bce02d821c9de3046c08a4eef80be0462078c11b01e13bb62d885309dd703041ca44738a1a13542394ee9895a1432268c5f709a13b9e2b88d3c9dcb00dc0fc4ee38182019408c4ee186362f7276fc33909960cda06bc03907c234cc06b4edd8062255276dc06900ca122a76cc597052636226d9c5910ae236ca76bc03712a93b562158d489da701ec768c67b0c613b3e2ee83069d5301040958ea89d9b0c6c1888ba2907b128441e4ecb892a125c41f483d8936129c41e4ec98b2216d2763c42d0a9a011c1fe4ea582c202fc0144ea389ca1432600c0651d492f065098ba7050e31ba5c9c27704fa02ec15e49918b0a17f24b3c27d056525664b38bc9172608dc4ac4967932208c411e8966932326441198c0092bf3a8c357494d929a090411a895e929b2f044a64ec5928a2c7c1198b089d87010c0544eb597aa0a0451b49eb9d863ad4501828313d53ad61428eb49d8728ec5ec828118853b06097814909153afe007801b03153af66648c3b050a28ca75dc1a901453ae62aa82129d6f15641084eb5850e2e7a759c04b041d3ac62ce827699270a0c55c4bc184762e2a56fc251041d2b6600f818e957f2b6456f8bc1063e2afa56fc31d06362b7a56ccc9315b20c845d84eaf8aaa0842756c049031d0436087810d00513aae0268ea9816e03c2753c51b0b8d3a9611685710c253a8e36485d29d3f367474f8da29d43368c6ce81631d3f01440c44e9d880611fc21b4e9b9ada08b274cc1d91a2213cc205848a9d2f110c0144e9589e607626efce891bbe075a749c091010a00a2748c0b702253a3e28e83049d1b06e40ea4e8b881604242454e89836a074a743ce4907c13a160da81669d0718bc35d4e81836a13da73fc47f097139f607e81249cf718043094e7984ea39ca73bc6550c6d39d61598d1d057939ce5d38c1d0502284a738c28318dd39be0278e6d8ab2085a735c0511aa139a621184e09ccf15ac27041a3832a068a14ec29d034d399613885309cb702840d84d9582da396a0c8c1971b2906360c880130319398e17e82ef0bf1003633d800c9cc3012c0774e5f818200a272ec47f0975357e2cb8d5e9cb70d6c0d14e59817609e26f8c0611be1395e07e81269b2b0ef46ca4e558b42031c13c43bb8776071a167c2650b7e0b3a729c04b042d39462c885309c9f0bbc726c603072d392e109800f0451392633d865a9c8f17142e185309c8b103c2704e4395622c0418d8b5a9c8310fc2344e3f816e03ba71ec6030c2538ee20184888ff735fc6f547f98ff213f43fd4e39813606ba71bc089035d38d627984669c67155c1fe4e31821200a2717c3fd0aa6119a716c09b036138ae17e84ce9c53046c0f04e278b0a14c236bc4010dad))) (q (ReplayFast.packedGroup 6 0x91429f89df139e275c20b805b033a01f43158691219716ac1f050afa15e2762864cb3705062e22863c89705062292862cb7d05062cba649cc931551430e599828317093f967f28b70a183131c2f446a795522c9c59484c90c3a1a9a85fc947050a24da79fc0451e7d42f6016844b203d42ee1c28916a173158477950b796560a0458050b58a5217e2741c57d1d0601f2299c27f1aae0cbc299855504fe3dc4016804f041e08bc12290b3050a2e145be90b11642158402d857d0d721aec348862f07c2034403d50b3966a2ccc5978b112042105c2b08662a1632e1420b8b7ca15f2dc41428b2aa15b42a42ddc27f0b7542ae13f80f4814b104405250a984fe2d1c07a89d2a14f0cc47364b47968e0a145924e499c9207ea852c0650225428e6fe84f51c391a966e781e08cdb19b43524fdd9fba0f42850c403096610ca709c38f1c25427e0b4909d8bee368a84dc17f1b4542660dc81db03a5425e0ed8f44a12b399c2c5509389e612d41f580e908c93aae22e8eaa9f1f15647c750918652366a80fc539203d002e0dc860307860e62003c00b000e0d1417585150439312e6208c0f05822a52609cc4b0582304a48ac0331229423e7898612985f15242da436d86260db22efd00113da177c27b4bfd8972133425d4a8b951630bc1608bfca11b0c3c653508b83ea07cc1ce508989860c22061c0c30225421e4e9811d1271421633d863100f134ce69980dc81af105c06b4b99850a2e627e5c5191f953f0e2a28fc29fef13842cc8ff69acb0efc6b25083a10633e667c8cd70b923362841ccdb19c2173c6724f43828a04bc0e84e71974e39c460e4dff83623d0c09a8dfea10306dc0e84fed847a08dc5c84cb5996a2b826f6cded06260c745d94ded97860c5c6464cb59bda32d27b8c2531b7526c60148d671ee119e61ab89b08cef076c6df46738a62344c2f882f7099d0db61b6867720a519960178537082e13241f186639fda15f2136c6630cca09b4001800b0cf1198e32a86730cc541fe14f8adea0fb0e0c184507b8a820a1c76b50798a3215b42fc85fca0ef09347845075831e06ba0e2c3b50389381670285308e5701a411447118e22142c395507381ca03b401450718c263b9c1aa506f9fa2180c1cc86e31acd3cae26084c309d613b4795506d95622dd418f8b5a9a8f150c6a345f38be6184a835c54d07f941a6224841507c1419e21483f69a8f13246bb8d470bd941965248b03058a2be2831c14901e90dce5b4837316554186059905f8b1a09b25a4cb49149e0b34589505d939217ac4ea505b854e0b7282cc0190022029a82bc0190022028a82ac15f02e9414e2ec82eaa0a31514190803b03f940fe019903f00f5413e29d81fca09b0d1481b504b846207f2754ceab1d5210ca824c61309ea07620d1c35f0345069627481a48c4306d40e845eb82be13242ec81750c4217aa7f7c1751fde0f92823c4410921411600d801f022541060089040a08705840df47bf89fe1efa820c0c1201540fe78c81faa07b14242858848a07724c40355039935208542a78434a06f34dc3378ef30a2a0baa81ac539082e01fc768ced107c13e0e7c182b9041d40ce02290318a9e0852817c4c5097e063a816c5dd060940ae3078b489f1f0cd47c7502980b200b408e807a9e5f030413e44db8022044a26cc4d909b6106a64fc32f1e5d300660081d884f7167c13d4bdd993e2f741878cb4a04f02c406c502580c2091c0544ac195820c645e750239ada3912366c59f04ed135636186cd0d3e1acc28684d508e119860b081888c3312fc26185f8819b0f5432f86610d22186431783e1019a01ea810c02d0a6a113c80fc41707c1407614c8f749ff3046c7fc84ab105933ee1d98cfa9ba337440da8f429b13165c6c44f8580c2092c1144d7386ae0f222f9c5830afe36c21f7c5f307dd168622b8f84818f1684063434b86960e246b98d7504f9406e35e84cca03310f42d150178b1210d280ac32b202717742fc5011849a0b6a751c4a91d45403e2bf8405086140362ac85f8a0170ae47c182b2a013389c131500786f60d4a802c5510bf1181e30286072007389c2fe422385fa088a800c4c509860c1a7ffc54f049236f27b5c43b1ed520a625388289ffb064c0e444438966110a7d8c1931f613fee21f80c89ff3129c256871e9fef15bc2e34ff5811606ba7f9c4b11fe310ec2464fef8c461a527dac43b1f6a12427f6c6910d7101c607e80708d4310ec2578e3a8c9b19343508474877703f41dd4829893620a27f5c0510865009600a802503113fa625384a1104d3f9e2a98d509fcb0a0c5954fe3806215040fe4fe182c63f7e027818e9e6f014479b4fdd8d121acc7514fd7822e129c7eb4fdb894e14327ecc55b07f93f5e3558ea282cf05ec0b34fd5832e0ecc0e44fd383ea07c41aa4b778c1e2dda7e8c1f503e60e4a7d9c4b51f653f3e2a985511b393f36024818a9f97148c2db452b8a5616da60dc9a908d12846508828518353f262e082d09f8f019c2704fc580be00a27e1c03103f9059e0dd81669f83053c16d4e2f9c5e11927dfc43b0962119a7dec53b03fd3eee22787389bcb032c6f24fb980ca04420e2c64f03893ede1da810113653ed626f84f69f6703ac0ad4e018baa380423b4fb1876a36d27d7ce3d1f5b11ec27041c7876a071a7d5c98909c13ea61e08e3c9f4f) (q (ReplayFast.packedGroup 6 0x247c8538b4b0cca15f455586b9065e1b3a079c9d1164a08bc29f8533050a09fc6978245139e292c2be804b016e04bc35c80f30d222e12697c2ed13a214cc142827f139a34bc52449d1845e14fc299828505da09fc16089d10d721aec348862f07c2111c6a3893500b201ec08d8d77048a03d44e64d7781ea273a6a3c22f05da2bec58990ad048e046c783893893a308bc4e84935966624d412289329667092c1288af6949b09fc57d89d3149e01145264b25845e14cc14282ed04fe0b0416182bf164a247c5998251139a050416c4b33a0562cfa48fc27f126624e4484891f164f012c2c74b2593a21ae434885ab203d274629f857c926f14fc29982ed0b4a09fc58090af167a012c49b822f04a2094c122893f16de2c6401984170ac20b0452980b7025e03cc2238663203d24de2d282ed160242bc0258b3d04fe083c7938f7b16de24dc5588b75061a09fc4e88b11807a16a46a34937967a3dec5ba827f00963c9c5b7820f061a0ca45a7893713a3104420b8343127d24de2ec8b3d04fe179c49f86a782820b722f3c53f0066432c34a86d30b52179a299cb290d4e2cbc29f853308220bb457c85a504fe27445888b3716562c9c1078211009e01142a78aa9126e06c4599831f048606743a24b1184fe27842ac8b270426012c85749d1965608bc3538b2f0a7e14cc20882ed15f2169413f8b27164a27847b8907f048a2cdc599893716221584859857d0cca274435c8aa900961b3a598c03d1aed2c9e598832f007a2aa2353c2ed15f209fc2ad86a7126e3cfc59246a796520bb457c827f1a621a9c588824516491a9e1768af900a609fc2ad8217061a34c411785330822016c3538aa9005e067403e862916ae2c9c1918b2a96af057c82646a785da2be413f855b1e8514ce1768af904fe1a9c49b8b2516ae08bc1228b11165214cc597855b1da63d0e6ab8b2a9da7014c13f855b042e3b4c6d183fc9da70c34029855b07fa131c79b832b15522c9c017819d02be415482686408a672c941768af916ae094c5998245162215843538535045e16945958937082e00cc1ee827f1662278459b8ed3009e14cc2be89d10d721b3e34886ce96630cbc1988aa9166e2cc46bb4b57964a0bb457c85a504fe34c4597853f16ae2ccc2a78f711e4e084c85789d1009e0cc42278aa9166e2cc46ac4b5785da2be413f8b57009e083c1978b2a96af1a9c49b82ed15f209fc6988b2f082e00cc29f8b250b4a2aa45ab90af13a240845988eb71da62cda77fc05b0ac208ec10e4ed3955224dc59481b3033a0c7c3a74b3186622cdc2648b3096af34c4597853f00963dec1078b37099235dc5958b3186462c9c30e8b288d9f00cc20b83e3203e131c223818f003e1b3a353c6a7164929360958e3e8d4f0bb457c827f1e422ccc29a80450b4a2b7c79f82510ab2156c59b8b2f068642bc4e88323065e1a9a1a1c1411da50bb61418b25050e27441768937028201042d2827f068600fc86280f501de11745988a4d0b9e430a5a3c34506d9293612b842d20b10d0e1418b25050e27441768937028201042d290c704fe03bc1a18b3304ae37a482c43438b4a3f941a18283149a2aa419990c9064a2c9c18681f7166a150411f81fd0cae1b4c2d48efe949b0d0c18681f7166a0a0c1768937050e274459285410b4a3f9413f816916ae194432c8d370d2e2d1c861823f149a104414182ed126e15042d285ab0b9e0f84598842b218929365268f42965b00640774a4d84962c440a0804101de02e405b8a4d00ba37ec1a08345068e2c9c596837b03a20f1a7a1c14100823b4e82c80ee968f15041418b25050e2744176893703ee2cd41a1830d16ae196434b81410b4a095c0d6804104fe02ac82b8411085a03cc5a38b85888e0f825abd04b162206b46f843438b4a3f9413f83a685db0a0c14389d1164a15042d281f704fe01b401882ed168e2cd411e834316ae2aa40248ed3166210545c280f501de10fc2314ed380920524077801f1cdb06c40c4434383ee2cd411e85a505da2d1c0188283050e2744592854104fe0c347f186590d2e41a41a18b309b7b09346de4c93888e03d25c2c11b025e05245268b3100b23b4c8344b7d8822117471142ed8b4a0a0c8588b7d05da324c0ce8b288687052416c42ed84fe16947f28283050e27448588b7d009a00c40368b250a8207dc86881fd0ca2195c3698b3505da2cdc19990ce85db19bc0cc8e6d064a2c9c2ec8b85098e062c00f815d02c203bc82982ed1e860d041a18371078e2cb2736c199031a06242638163164e2e162ec85e896fb0a0c14389d1009a00c40368b250a82169413f8e6d15522e1486881fd0cb218bc5be8076a1a30c3486790c9063a2ca2867c4cb217f06c40c64e6d85060a1c4e88b250a8239b41868b569cdb0134018827f1cda07f2858c23d165139b632c862f16fa01dc5c2c11b009a03d471f845d149a04845984b7d80b229342c7c0b70b1d2d5e0fb8b35033a0c6c0b4806d03661d462d48750968f43145824b3595fe0a0c59449e184fe3adc73785591cda394c117802b00a601144f08b47217e3dc412290cf166a2ae45be90b1170a3de459081eb01660f542b0805b00fa18a469b86151de6057c1a0861716ad433e1428aa9165e2ccc5948b11082e40840ce805b219b19ec318807c93c308bc13f89c913a627844ed89091ee2) (ReplayFast.packedGroup 6 0x24260e884f31b4d1ff621b843907d60f623c6c23118bd1d4627984628693065417083488dab014469446d38ffa13fc3c646cf9aca0e9c0c343db87b638f2353cd4f20451a562628e808d1b093c7854641980e2e3c18b8bf68c3b2c7c11f8af68bdb0cc475b45e78d1a0ce22c7c309069d14f605b8cf28a6700cc80f43dd813607821c0c64703490db67f6896285db12d423342d797da29f41608c1c82eb0c4c82940f588ba34a2006c2ed0a660a1407a89cd001a2c1457d827f007a2c1c0ba812f05ae29221a1c54d1c450b5e1608af705ae173c58442d7849a0b5a16ac62900ed05d61768533050a03d44e6800d160a013457d8b01112609fc2c780ef017a0e8c1c0906481eb0034299828504fe03d40ba8b4113b62d7c02590a716fe0f745bc814906862acc29e832316a2057c16a82dd045e09441b6819d12810b561a28b1b048a0b5229ecb5f04fe012c8538b7f02920d0c559831f20fe25040d9819d0ea10d0e02590a7065e0d0a1eec27f16820a144ed8f3d0b9e2dea0bac0f50a660a14176827f0ab6014c6988d57042e429c117830d06460f744e98b3b16962aac59c853d0bb2057c2f38b430b9e2d1412a824912722c4c0ce802f16ae016c314864100fa05d420884c71fb1179e029827f0ab6085c1868d31045e11746a48cf71daa42b420884c71272046c2f4819d00fe18bc36a43dd80a609fc2ad8217064634c411790a71aae0a1479f82450bce17b401e890913ae278c4e489d507ba273a2f6cb6116a62e0c4ab8ab507ba2c722f3c27f1a620914129855b1e7e014c10b8323045e429c6ab85cf156e2e1c5aa894516c62c7c1eec19d02be2d1a07ac00d0b4a09fc8578b6b167a34c41298b6f007a173c5b6403d8292117407a400d87ba00f4299828505da09fc2f38afb139a2cd4584800d154a06742f68af7049a364c524861d160e052416e461d80b200cc29f841520d2048484245ed954a067414289cd15f600cc29f805b046e17ac5838415219a41a22f5c149016b09fc16c400d807a0bb42f38b090a660f7449b827f074e0c941998b0f061a09fc57d8285139a01242c78a4900b2003457e85d9016a0b7412682c115ed02d602480330a7e046c0a48b07082a41a434a867b0da618c403c81992182062a006c0330a7e0f540f5801f02ba03bc097814914922c1c05a8059001a41a22f3c3dd006600f449b853f0a660a1413f85e7168a277c5b1804b214e2e1c2f58d57065e14746a2822f048a2c7c2f68b5506260d146ec818d1b5e0624263844702ba0f9481b868e8bdb27b48038f8a8bd709fc02590a7170e2d8c0198ab7033a0c7c2f58b5506460e9a2f5c4c90a7e17aa2f3c3dd006624dc29f8533050a09fc2a78d570bda274c4eb89c91ee2067418683310646278c4ea84c920ba057c2f345ed84fe153c6ab80330a7e012c7938e53214e094c186832316762aac5a58b39033a13242f5c15f0bd6179e2d68fee87bb00f449b8533050a09fc1ee85e71272242479e89448bcf09fc7908045168a277c5b190a720fe05045c3832f06462adc48f8b5487bb0bb449982ed007a2c2413f853315f60a144e680f384ae1a9a01ec93707ba14cc14282ed04fe03cc2088417082600f42f38afb139a24cc367804901de38fc82c8a49058224d22f3c04f1cde0cbc2f389d312722d0c0a183428bcf0cbc737804f20fe2424367834381de007c055cd9d031d00f60798417082214cc14282ed007a2a9449789c9155609440a08942807b0bb4299803d01e6104c20b8285139a09fc57d86cf05b100f60798413082e24dc29f8533050a169413f803d13c202ac264834313a624e45a18b3b02860c7c85484471ab21a5436985a90bd90d0e83f89091a8a264472940ab969641fc4a4403d81e6105c20889370a660a1413f8331007a2d2c4a480ab13c500f60798417082214cc142827f007a24f459d89d7015709440228342807b132449b8323061a00f40798413082e104429f8533050a179c49d890913ba2754128814f0c3a02ac1f281990b5a417249dc6cf123e24ec1288943835a02aa48fc4c9007a14fc13f861d19260f92367c1410292250a2f3c4c9007a03cc20984170a7e14cc14285a513a624e45a18b3902861874854844707c903ce49b8533050a0bb413f80f30bce2bec4e9804b1a8a429c186832f16962c4455545e781e6147e13f82d681e714cc14282ed04fe03cc01580330a3e24d42f389cd1266050471f82c11491179e28f8935050a0944160891e8a3f0a1457d8939048e29341608b1281e724dc299828505da09fc07985150ac2147c57d89d31626012c12390a7167624e45a585e7061a0c7c1898aab0d9e2ce228fc0f30ac2145449b8533050a0bb413f8b33126a147c1228b17139e012c8538b230bce0c3418f8313154e2c54367c1631cd9147e1768533050a24dc079851f0ac224d402c80b50a2a08bc29f81eb04fe273459a86cf07c241a42239063160d1b3e1ea868f0cf61854318815d00fa06640ce8aa50092062418683330bce2c3a28fc55f0ac2147c36789cd14922bdc586812f00ca3a4423f85cf160d1b3e2b0827f048a273c5938a4a8a3f158428a827f15f6274c5278a4d162607bc02580b700ca247c8538b3b1696179c186831f0626394c5558b390a3e058c01440f3845e24dc29f8533050a0bb413f89d101e62bec4e98a4d0096)))) (q (q (ReplayFast.packedGroup 6 0x131426f8065016e00a402688c5170e231c09885a30092364c4648435082e1d3a024c4c30982402201fc005047a34bc4658fe30cb218bc0048887033a032c5c5887d007e155c30c4009800a12fc262800710d600dc0c7818d008601440cc8857118a08f42a381fd0cb218bc5c5887d001200fe4628547000a21ac01b823d03fa196434b8001116e07dc27588cb08d20a1c22790210fee23246c982b680130e9c15388ba800b0c3418d831d061e221c46788bd0bf6232411f800710d613146b88009118a001442b4007809240ba002cd2f119617ec4648417050e0e32000c21900020014186830f02ea2e14460837b117900160008231097e001432c862f000e151c2a085450a76231446588cf11920ffc763886b10ae00dc02d836b00f601dc208819d1e6e221a003c001000e0d1445e84c306821314185837b1181001e003886b000a0b9c462803f0cb218bc3288d37046207dc46080cf01e6215c02d88bb054a0b6408d814900f6105446340f391760a9407940cf843223242b08dfb1de6017442b887d1ba604ac7ab86f504b60a9416c4007800a0b9c462803f0cb2195c31186510cde34dc000823103ce001c1b44009897e1314021832d031d001e460889700da0f5434b84c3098a143c443800706f6145418588cf068235642648511019e112c0bc81770336067c004821d1bf6159c2b284dd0d3a106c2a1400784320d4445e8345000e057c0f6861f06e201746c7887c8a2b130c262837b064e0c22288c4bf1ab213242258711029a231a287c4bf098a010c6d74369800a0b9c462803f0cb218bc3288d37000208c425f885700b60dac6af8077110e0664460818d064a22f41a2821d0ac61452175c4eb097e0da2173c6590c5e0b9c435850f000212fc175851110ae3b1c2158e091192116c46585c90a2b183c4664511806e000411884bf098a016c1b58d5f00ee221c0cc818a86d704741b5450f800208c4023805110ae221c0ce8b8b06d721f444b8d4511750bae173886b006e08c446382eb008e014442b888700b6048c6af42eb918e21ac32d867f0cb218bc27584bf05d623242b0857d08220da671783f885d712fc763906b10ae104402d8bdc85cf196c33f86590c5e08c425f804d05d6231c17388c91d8e41ac42b84110062016c03e8b1f033235ec44342eb809a12fc07a845d11920fe42b08d7c85cf12fc1ff85cf11950016173800480030004173c5450a76233c2fd88c88003000432f865304320d4c0ba8005a09600ac018803b10ae221c6e38896800308641a9817511860d1c11884bf000a19bc32880011bf60874464850f209600fc01888c51d8e215a000c231097e000402d904b209e215c2a388c91d8e23120bac30d061e400445e4005800a22ec0ba8896800b230446183470462143c28a82e7117a0bac6b080052096195c1d6864306d50b9e2b088c90a1e230c16588cd04320d4c11884c3098a07d41858307064a0c9c1cf8887119e2de482888cb0cb21a5c17382c9117621f416c811b026a357c42b42e7897e017402d887d10ae3b1c6e988c510d6113c6ac41759182230c1a3821906a608c426184c5043a3bcc000800910ae052c0ba88bd06160c1c1cf82d882eb230c1a3821906a608c425f817505d60b9c4678511075a412c40088150cae0ccc321888706d205bc3cd4dd38082130426280b71f89371e25f84c51b5f06a40c54d7b897e13147e64d779116067442f485590aa06744424d5f846600c418d819d1e3a412a6abcb570c5135266378a13050a3072508ca1118c1351e18e908c9a8b04e40e781e09a8708bc16d4901889e2402697c5510c31340e226890299ef2bc41bd89da99e702846a1448389be120c27b4cb581820442578ccb51dc22b0c18e8af0992700c40fc8bf79e3201f21c6c44f16390e2e1c6838a97d700b45eec12300f52f3e0b1818a979306e472643e3882e0f8a098c0b7026211fc8524ba9806640d25c7c0b720812c7601f8b1c971700b47824941818225025c3c53f20d12e162628f5487cb151c1f24b7b8532357a4b1c23d12c52de62c88d9e922b01b448a4b3182563e5a2a1c54316612d56022902496a713fc81e4b5185423cf25a3c2af1d712d161e08fae968706f47b04b4189ca3f6a1f2c03f07c92cd66a7822c9667010471f4b278c0a38aa592c0410176050c0774b1f833a01f258ec5471d0e07ea58dcb1b1cee41ea58dc037089a047c06c4b15a1761662589cbc904762e3a4bcc9791a062fac4bccb1312f208ec62f4b13847208dc4c1478d96261e345d2823917512c4e5c58beb047e2fc23c6c2350f192c4628d90b4961b150476e49f193e2287416689bc958f2fcc64582cd150927a618a89e89583104420741c78202071a352c6a51d192afe1af81a31b6e35ea55bc57b1ba527761eb8017004e36744ee8444956b076c6e34aab878a4122553c1e503ad29362fb84cc93b7276c55f8313062e2b02525cded17b927a618d8b4c93c7076c716464f875e193c69649e18a0a13e437849df86ce0f4a4eec5f70311276e55f8ac706220c545e749d584aa40ca4e9cfe51601274627684e0939f27a45008283145d273614f85ec865f013c197820e92c70c747e149578a6e105c59849458ab240524a1c353205925060e78f9292770a3479f4937809e084a49ac18f09b7003c26d492f9d1e085248fcf4b060d) (q (ReplayFast.packedGroup 6 0x199628c8f168caf1384321812f027a13ac2328135086604e42758851113e10542258827107e20f4244810b0fc20ed4307889c8c8704bc09c88688c4704bc74842f985f2133a30fc54f04a6162a2ffce9f03190dce1b98b4e8bdb38fc0078e908bc3003c70c45679cee03622a1c22106a5145627f8808898305cc0b6875c871b00447084017871a142c00b838d09fa1eca207c1710f610ee607f87c8871b0e3400b87b4871b005c013c4ff1075005e00b8603004e0e84207838d078e2da430180270742005c207838d078e182c6338ccb09e207841e7815102721a04662848d151e045c2378807100a0ee43ea438d8c06103c305860109ea13b43068ccb03b20e3460480651d35103e1d683b10ffd005e01384c10752103c7e98515002e278437c4515804e180c28a83b5075a1f4a28ac3a906a6103c27a8dfd03b2079409c810b026617fc30084ed1ada1a9c2988d3d1b1a1564804440f8c060e842ff84f509da150c1a783530ace14540d785e11ada076c0ec80130c16103c7d28d3c881f3cec2ff86011eae13b46b684e100d2029c2078e27049611f42b2cc6d18d614462e68c708983180c1d0860d16d2183430585ff0c0613042b3851503b60d4c0d785110a27092c16d45118c060e8463344c18c060e840ef81e5155604e463343d79ada2cd2013c60307420f5c2ff84c103ea0c142f08f8b004e17fc30084ed0c1a14441a98ae9063e0c6c6668bd10ab21592260c60307420f5c26085130c1a144464a81e506220c4c1878ae9199a2f447c78e6f05a6319a289c60d0a262ba42f68ccd063e32aa2f6c5ff0c02180c2768cab06360c445e88c9503de15644a18f3b0acb35b429845138bfe180430184ed1f1606a464a8cab1e760c4c1878ccd17a207bc7c78e6f0ab2389c2988cc70c1635b466582610b920a8c66444dd9b8a06aa260c3d70c060e8428943d78c060e8427a83d70aca13046fe83b5075a1d0c1b18b5a898315941eb83a90c060e842ff860109ea13742f681d91fa60d4c1a782210bc23e2c0138db11c4e0794260813b0c16420a2c7c56f081d13762b283a90c060e8430084dd0b1e178400f801303be34040f2827d027204b47c1900b1ce60eb43c4458f87ae0ea41a744dd876a13742c785ed8aca077a2c7c3a909ea0f5c0ec85650c060e842ff81e502720d3c7c58ad489bb15941eb83a90c060e842ff860109ea05b42c781d903ca3cbc09c812d09ba3e0c8058e73075a1d322c7c603075a1d0a2b2c6030bfe0ea41eb85650a2a3f4c1d0860109ea13b479d856709c20d4c1a781af03b607646b685e10a6213042c7854b0c16411423e90828b1f17f44ea8af08acf180c2ff851509da0d4c0d781e11ada026c787456587520f5c2a1c5ff0c0606b428acf8b069d0f5e1d68514802f009c00b83d70312111228ac3b10c061e6427f880e8a2718345b445118c1a32aa287cbed059a31c226ec0130b1d135e0328d6d045113062aa855115e10d266ca84d70691106e1ba83ff8cfa1a021c6c2cd05862a3c7978c3a86df1314844436b8d4e0d4a0cfc19f120224121b4c1cf02760782198c44f11e90cb62a690668617224448384c912050b9e27584bf1f22343c214846683fb00dc01a888283db12fc26f8fe71f4e011c21b419f8896340a0cdc1cf03bd05e608d82da82ef10442c541759136052c16d415f898612fc2ac83310bf1033e00088ba816f12fc262818a814712fc262907480fb12fc2628fde80030004455807d000222ac05b80a30bda2302051c0a310ae000445580b71cde221c017822f048a094c45b88bf1192016c2b080cf118a105c58f86291a6e08741a083450c2e22f2067c05b000222ac7378887005e12fc68786e108220c341958b1f1aae22f205bc0011156233c05b80cf01e7094c2fe40cf800222ac02782130a9e17f205bc8bf0146215c443802f000222ac25f819d035e02dc117824504a622dc464805b0ac214dc33288c51a1e104474140b78146215c0ce8001115612fc69888c509921d2c11b8243116e392c46440a3800222ac03e800111563cfc7908d3880fb0a7c4604061829e050c15b4001800222fa024c13d1cb900262b48008807f130426281f100c200a427784eb1be2028c09a80c8807705140f2400180022302004c4c30982152472840058b22171a000c89711760004152814505b1000645d8009000a21ac01b803f10ae08f400088c9209e195c32c86430c5e00ec443819d171621f444b8d4506de230a000c03f10ae08f44358037117600240028001116e12fc2b6824d1b2621f402c80b100922e2c0cc819d110e3afc114404983ce18a4315865303fa3f0c28988cf0c2a0c9c19988bd02be221a01fc8bb000222dc030824b007e08fc78488c8807f22ec00088b704963bdc43581f109d612fc44b814b0a1e221c02488c90ada3b1c82d8f2b118a11a4465854b089e00fc3f94049800222dc45d8ef7119a092c2e4905b119500fe26488ce80770ccc2fe40099176002442b8001116e3bdc466803b119217f469785c9119500ee1258f0a801300244438005000222dc036823d033a06bc3a2803b0bfa093445d403b800a002403681af110e067411e87450076000445b81f71a5e232c7f186590d2e18bc01f886b009221f402c807d00ee048446388bb054a093401e88c9082e2312024c8cb00da07c427684eb0982) (ReplayFast.packedGroup 6 0x2034526884290fb0094396c50b0e5902de25f84e1078a079485181d7131e121c45e406780ce121c05b48239ada207625f83ef1017344c70246458a0a0094322884c87db0fb426946459b520f0c0dc86032116228c25f8f3b09c215bc4c4901b16a50dae25f8d8d06d5149e25f8fcf0c890d261d5834883fb3d5c79d8dea804b2d4c28280250cee149c26883a109fe19dc0fe4527912e19dc42b8823103a149c3a6880a804b21f401284ff1155009627f8b0913ba2c6c01281b51d3e0e9471083a1157e2c7c460835f15c12afe0b486611182424c55f49678b62259a012cb0913ba2c6c00b84bf1b9a13dc21e8025078a184c3f385c6804b2c2425f89dd1636005c6e6802512e2368c3538ac9163f05b4285880c959340b41d08ac915b623041a28ae0804b2c2425f89dd1636005c27b843d07de05a401288c1163e17bc2658531157e2d3e25a900e963f133455f4b1b897e42742fb84cd163606dc58f84bf078a3f4c480817f043e1caa58dcb1b163f13fc0b48abf11812c6e1e2890103b2042c3534abf957e13a4285884296131414426461b8c3616da573c4bf1fed1d9e42b876690fb141443e884d90ae142c4264ad981d6040c21f826f1a1521f625f8da9078621f40dc8ff6957b15bc270487d8216373a2e8c87d07620d7c34385d10c110f761ee81ae956f0df41c1834e956b38e40f081ac834301d40d04ab1850e2762546c4eb08d1299e27781d8943f0b345334a0f8216425a4fec72b06a127864e5846b08ce0fa470a472b89c235b439549cf8a9236f24e5c5b31dd90dd633e83749327129c7ee49619a020c1a4a1c13903c924d60858e951b4d240e1268901878a0d4a467c39f0015233653e8dab1839143e2878a7c91970f0c0dc839c91932a345ff82c11865201e1ca8eeb100d231e22a84f6918b006c72248bb8a4a22ea461cdd309c12306285881e8df713bc27046f789de07420fec9e303b63cec0d681fd167a1bec6ff452793c6076c79d8dd1156a148429381f103de1bdc2c5861c917f172463848bd822601941a948bb8a52171a45bc10b1fe517462f186c91b321742459cd4f045122b62bd85d486ef0ddc6cb4483892e120a3f3c57106a51d6667d87588c8f142c3f341a386be191c0d148ab8a161da2453c10700d5228e1e186a4903b13fc40e489d96ee2e020e2c1930389168e22085a289e313c4279839687ff02747d9437787fe0dda44bc3c51fa63cec44b468d8bfa06bc3468352912f0f140ed8ddf011e06c244ac60f16e5224e2788464910f0274573464b8c9635020c8c1911b0e3ba2441c095030206ba43ec3b1079d21ae033811887a71a2c1e9486581c63752431c45d0579215e27f84fd0f990f4e1b183d287b70f0c30181b909be0f6c6e74847813a37d23dfc7bf108d214e66f8bd7050e28e2428c23512c1120e2748075156d030e03384df09ee120c06144c19c920f92207c4c1081e1cd23f4c9cb15de0a145674749850a264a3a3c74906c60d5c3a347498fd20d6c3a440f79d1610ec07b46578cae30dc4e78281179503de007801901ed20fe17a8d62904f316456a831118a9205618f8b0e8a5f14bc01482ff099d203e00d800f031d201e06281d0900b328465b831319dd1be637c8805050e2e62402c9e5050627f2400c801100a2b4c18a8c52900b0c6c1878ad090032e947668abc8fff004456c47f7862622b23f9c1a9008606223f0c66109ed18763f0861d162d1f863f08b6304622c223f0c23504722bfa3eac62f17151f4e3e9834c8dbb1b747d482ef0fa715c411347b19ada3c3a365c43b0d9507f63d881fd1b72362c72141fd83fa1ec65ad8b4f061e0c4c1888b7516023e3c558478989e60a8460d4227869e089a0fec75d20da0e9400981fc8ebb013c7c5851d04291d3e0d7813f03591d361d58dc107fe35ca3a5d04512691d1621d8dda8e87180c1ce46f99756308c1408a1a8deb06345e783388d3b0a1c58d4657939e0a141438b9c84ef09dc5a182788acf159c32b8c57061e2eba32bc31d06262e8a321ca0f0626287a2b3cc65174a0c5c629449587862f220fec32b1ed907b629f803907c102de0608112802b15541518f3f08b60052000c4e10c86195c09c84e1026a07b40008051036202da000c4bf027a04d409784eb08ce000400ac2a31a1e34c41298436800304e4097813d09d6119c76c80cf088e04d408d80011b2600540fe80b31146224c140856703ff14ec1208954802b07f40598853109e218414080d90c6e19547de830d064234bc4324001827204d442881fd027204bc09e84eb08ce3b6406780b3088e046c34e801505d6104444a805b027204f408d88a11126000411981fe802b07f476c80cf0166111c00a8009112a016c45088930002228c119841903ff03647d18bea83db195c09c84e1027a04bc09a8495002a07fc450844d114a3b640f680cf1b26002434ec8950586229a0ffc13909c2195c25f8f9103fe00064498281050e000476c88a483ff04e409e81ff1db2228445285cb1136229c1478484892b12fc24a82ea83ff046c09a8139097e3e44067813d11361a74059885111262294016854101b218dc31986550ce207fc82f830d06e20e8234ec0b3097e3e447f38fa703da005401584111b26002406c86370c5a225416188631166016c119807a8cdf0a044584657827204f427086571141))) (q (q (ReplayFast.packedGroup 6 0xdde27c87cc832b32dc1bb83a31aca13f401287410f46139c0ca835f0dd62f921bbc39f196e00941bb8cef89fa1ea21bbccb7075a33bc71082df06ed33be65b802509fa0eb43a087a309ce00940d186eb89f205a484e87cc864f1c0428586ea864b13f440c43238eba0c941938323035e17f40958b790df11fbe3f7850b0efd33860f98e5f1a21215e42b88388dbb0f0436e4cdd9a32153484a4ccf897e1caa666c4f910ad0bce2f882f2996f32dc41dc83b1973142c3d94cb789fe2a7627e87b4948313fc3da49619f4a3fd4395822909da15c470e483790761f7e01287ce8fb725e43f6478f9bf22582397c78f0e5e0d5c398478f86be0d8c3c747758f92009441b471f8fbe00943bc438186be06541d583808e331f6c01287748e0b1c6401287048e171c7c012870a8d37219423544838af61a6c241485991aa2164091886c937b1214746436b86ce0daa4b6c5fb04bd244609189bc8e9324443a4896c92bb0b1c166895c937726ec4e381231539281620c8f1b03fd26ee090811d148126664cc8a05024226ea4ccc11d024629ca420c99910813026538828114c525be4b7891287c700cc1f146ff8dfe1bba308c6111811210666b899b082e333a41ec83d108125be4b7828112a51bfe01286fe9877009441a430380260c0a175c42d008e162c1758e668cdf033c337887297af2f5c51c828118812f465e88c3b050228ca659c2491865328678988cc992b31b462c824312f5323e5d3897b048231b2260c4c112f52f265e4893e98ab203c71b4c339a9e3c2260dc45d19a52cb60078b2c84f309fc13c4c0f81760a5c7304c0989ee0e2c0628394898313046354bfb854239825f5c41109792f7609c8b70979f05445b84bcb828a2dc25e4c9d9023a294a077c27f01dd2c2602d8b08978b27d4513823712252f0e49f89d902462db25d9c1e111812ebe22c84f69757153c6a64ba592de267c1428912974735dc4744b99828201047b24b8b981a30fc1618cda970f0b046214b85863a33721b6cb8506da2fea5c2cb8504663fb45e14b8592a608c44c64b5786e240b256dc43b1db508d65ab8235195e08c45eb49dd801e2772311c0650c4526665c28cd108322662547cadb151d2e16209841513390a0e1418cde95b72b6c53482bf14e12b6e16482c517d12b0e56d8bb306222b0a56dc30f06362b6a547ca8f18120b0461d4235846a2d5a59ccb3919b12e065c08bd712a6090c5e14b81970208f411f899c970332bc120898c96eb338462082c7152908d611c823517852d8e54b89bf050e298a141cbd7050631025abcc0f172208fc5fd4b5399b22f541438a36967330fc1418bd4966716747124b1b96361e1a58fc4031d512c6e10d87a281af02c408e80d6904b209450944c1824229f206fc4490981036e227875a8007036c00180de961300b403d4ae98d82029a570c8ff11ea1324445474d99921d345b84ac988220fea088c11b02212afe2ce8a4e95632ac473b8ed6956300dc6bc4a4f85223962526c04102863c524eec519045126ce2aa82a31e7d0f8601c8d3307c1035e29a844f01ad0d1e1a38dfa932315b46f0498f902e086c3f647a588fe345a16ec27f05b91e663cc87a5076e1e6a3ccc3ad07621e62420cecb1082127c42249718b2e031c493827c922f245c27b4939927220ea4a0c0c71ab524f63e785a70f8124e62d388309197147429485b6918300345b848bd944e2f0c1408c2c91572dc45588b0090fb16a42d5883290972f6c51e8281188921260718dea9087179456b481d9a262072411c4bf104505be0b78ae88c9310ec2588e8b0c910bc60bd82f11d0920964bd811d14f91f563ea8658903f1d541ef8756903b39941cc480d9e763a5a3fac5f513210f8e29c83e28d3b02c434e4769827a39fa33ac3110ce91d7630188ca8eb30ca43ae41ff806207fa0f6c44f03d904ae0958b328e9b04cc4a0472d80662e1a07ac04d01e91b6e09e8dca819b00b406646838a4a41e233ec3c120dd01c625580708ceb08dc5ab464fa10e293a199c97106661332240c5990901192643281568c8f11f427044dd83b635fc26e46459ace20721d7c09f0da10de665c8bc5062e323a1b5c06f1279009627f8645004a349c39642e9a032070636d8da2804b13fc01241a5897e19d2012c02516120ba43278647097e0dac1d0874d0a16203441283af1f6e365c42586810d0626cc33e864901f607043fa872b06c20d4c30781a517f5070604d8e3902d207045a980cb06f212c47d086d28e9b0ba43a6436b897e1d3479d84e11eae0daa3a6c50b101a19e440f467589c20dae1e08fa9069e0d4c3f382fd00d21cac04d81af0306359c35e8353097e1cac4c88e4706d5193e01282e909fe191c2858769101a0d8c7d842e989fe2c24012864509a2077c174850b0ed220941a6c1930c9d0ba62fb830d06e219d41a085fd05de0f047d4834d0fa608bc127824d049224e457d8b4b16720ba47e14675838a1d62322c0250c8d0f268228d00834b0b3465940b78bee426a012c645161213fc01281a5016e134400b84bf09c23cec46083c5069e184c480806916a612fc270856f1fa613441f783490b8e14c424385ef1a22060c3464349922e166205bc0b7118106960d284d10a1620943a6880c834b21f428588250ed20eac1af819507921a0434286751b6e14241a481a51092) (ReplayFast.packedGroup 6 0x35547c3405584560e9c14d83a1032a0c9c02a82b107861d7433b837f0d4a06bc2fe8da9001237a47d542b180aa065400b822b074e0ab41d082b106f60dfc2fe8613081e0784293c5270c0a0c6c40a460596ce0c8457f440f8ad2152444381ae85633cec02a822b074e0ab414d83a1064e07740f082b10e8606f40dd8dc5035d0ac61d382a7055a08ac4ed86cf0bf61a0a0eec2b113d22d3a02ac22b074e0ab4153805503ba2002158caad155e0c3c55241dd874e0ab4153819506fe154202acf3b04560e9c156829b07420654193875d06fe17f46d485490ad216442988b2700aa07743978b6715fe0c8429341dd881e149a02ac3a705360e843ae8195002e0ab415382b1064e07941e18da91e7616440dc85fd0a9215a461780090a62355456c8b27060207742c580ad0052024c02a41dd83721cdc12c81dd03b115460ef852715f60c8418d8b668a4f34e455d437f8aa2404a115cf3b032a0dfc4078605074e0ab414d82a707420c9c00b85fd0d9e154480986830c261d0c1a78d670086098c115878d0a4d1a0e1d0819507821a0c45785278a4e1e0c27c87848a4f009466687ec86ff181479d84bf074e0ab415383a1032a0c9c2fe85ef0a4e005c4e588b506fe0f0430783c309ee373421f87f71046096a3fbc4bf126215d4206811911ce1fdc0be88dc91cf060c46ec1df169122d60ca8017097e2af430945279ec60dfc29348af845e36623fbcf3b064e328401446059e7618142b483270a9216442988ec90742344c00485fb1b5a0e143fb477b8ef61dfc1ac879a8ef70d841ab877a8fef373445d46058bf61fdc1d086051b5a0dec30947f7874e0ab41538195184e27b42fd8566862f1fdc45788f1062e23723fbc8e70fee22d2473c30f063a239a613cfa9074128c67448d5d060e1d72512ca2514620c5c5104a25861e0c74512491786de245a5dccbb918720c3c6154bb9863a0c5c6134af5854234c256ec2a1048a3c92422c84515ba324418c8cc095bb211418f8311194d211657a8add06262b92393c24d18651c965dc8bdf06262f1a040c0810e4a126c24e87268e4b020439284ad108936de0218fea86ab13f437f4327864e1bfc27e80250de507c60f881f5078a0d526a4c1f303de3e2473986d2856b0ad473886d2991714647534c058b320ba25cacf3b03e6397a4f5c40b021201aa404c969180a08f45ca464b901200943ca43b3832e0ecc32549a78826269a3fcc2db18dd1e2e6a482b985721b4a15dc2bb13d61b4a247c5f51a760cfa220c48d091e11042048d9109c51b4e36980250ff11b4e3c584fd0da511ce34086890d3e1acc2394c3b98761f1a643c831004a1f02642c1f31cc9320e6418c81190e172c6444c839906173c2e68c8a990732146414daf82a212f269ccd39155d36ae18b8afe8e6f3cec74944e589ce139439b4d9b89f61f0a4f0c0eb13c1054e2b88ee71e1e054a1d7c3e7096a0eba6ccc9310f19365e2fb8d9c9b2b058c1a8496792ce0af26c7c5811edd1dce07e80ff0ee51c3638684ff0e4d361e102820304451a0e12d86831ebd25064a0827c9ab7292c6cd8af089e313c46ad83929afb02347bb481d9a26359c0148397060220726bcc089036135966b289009aef203c0d74d659f523b9c6fc492f9bd24252181c303125d358e2798465055e118a6b0c21b0ed9218e22d886293631474183402380460064008801f1361357e2e78c6c93633f444d84d5b88c60a742324b4f95fa0c4457f49e187ce13345a784b50bde27826abc9d10c2520fe0ca883e9a730c745524b2d8d0608a20c0c181165925864b089009a6707d40f7833887b300a41ec88a69213042c4844c858b92321237bcf110dee24c2697c0c709ed349e6808308923f12fc6e643c98792247a681cccf06a533ee1e18dce994310342704be58266079223bc0eb08ed2e6665082d6965b081c19f49bd9b5226f400541a59e76069258ac1951629277e0ca8f52935f3cec74c40f9832a03e2397c0250e5d1e260ca8f8c81ef03dc596473d832a3b7a378c24b17311bbe0ca907c8dd70654727433d832a0cf219dc19506750cfe0ca833e8673065419c4337832a0cda1d3c195074d0e860ca83a08d9f06546974007832a001a342c19520fd0ba628d82e88cdb02144d745e7832a179a0d2cf57034914be26288c486930dbc1a4452d8a5a14ba00ac0151f211746151878889d3016c6af403f849600fa271cf49200511de4e582bc873f138c273873c869b03fc7e4432385a219b423b42d9887612c47df8e8b10c9068e40b80250f4106863ee80250eed06560ca8837034632dc012819503421e9c3bb8dc90699068e0d0839f196e00940ca81a304fe1e9c39f8677078636a4352848505b20c8a1cfccb7004a06540d081a304fe1bbc3d386cf0b5236a43d085bf0ba1068e3d3839f0f1506860d081a2869b33ec3d041a18342065465b8025069a1dda0d0c1a10347065465b80250e7e134427441a1832a32dc01281a30f0a0d9c4ef86851b6e141c3e081a109d10cce0a88e3503b1068684e833302d206843dd41a3804a0eb40d184e98a061f2a0d1c0250de21bbc25f85f71b1a17f43fa87bb0b0236c427481a30f42240470e82f31c8e1a9a0d1d09f0345065665b80250dd606520e2c4d106ed065665b8025032a13f43bc81c50e8106560ca8cb7004a1bae26883a389fa)) (q (ReplayFast.packedGroup 6 0x76c100816f09fe0e7c2a183530dc6092439b810b11761ebc39d879310ca0d8c68a439f8f3206e40ec810b0f5e0ec43cf436783de05bc27f815304061f640ed839f04020ffc1b387d903b613fc37187370a1a042c35a87af0e760f4c3c943ff82a6080c07581ef08da22ec1ff82b98a8638843718d1710ca1cdc15c810307420bec01443ff83de05bc27f815304061f640ed820106cf1e6415681b903b204ec62e42ad8e5e1cd43c8835b0f35054e075815307860d9c156846b09620ffc14a8dc71b9d0ffe25888bb0786233c518813b1b9d0ab6156829900150d9e1e186030372014c4d481d9107e233c0838b9482a705bc27f80eb06ce076c44b83ff02a62eac33b84fd0f7a2c6c2bd8bf086cf05bc27f867702de07bc1b384ff19dd0d9e27f84fd0f6a1d041d6836707a21a243598b4109f21ef445a87cc873f0e7c272467789fa1e1a2c7d09d1a1d05be0f7816f032a005c1d383a101d60a7c14a82ad03720f0c56c87431b9e041c08588bb146204ec23580530052131417d8c0109c2163c68c86770d2a173c5f88c21057e31da34acc7517de0afc60f467798f22fcc15f8c22876f0ec41db882082df183c6e2810302de2bec6dd84dd89ba04b409c878a89bb041c0f789390fb23a24029878b027a19da0b7c60b0c1e371434a88bb1b8e07bc3ed804f00a6080c00982090612370426e844503a641c42e8816e9b83076c09c9071088a05ba3edc103072a03ac30787d9027204cc3c588650ad215c43f38dc1004a09843ed4dc78206041c30781ef00162dec68b856f1b8e37266eb80289b8f041c0f7801300a619dc09d8cfc9b8b183c6e2801903b2373c27783951a9e2a3a6e2c60f1a021a5445d81ef105237140148dc70412080c77a8dc9092a37e41834dc9872a2a3a6e3cafb151e15c477a85c7048a16443c54dc583de183c008873682df068c6e08025104220e43af83b702dd37063cc8c669b7b07bc0298d990cee15546b582a28d2b12c4085843b1d16182c30781d9036e1a526ddc5551ad50e7e45a839e9b7311ac2328555087a16da3dbc7b70f8e125c3dd47b7894e126c3db4db181c6367e0db8ffa9b33012c0228156804f00940134bed866a251474246958d2a07bc014882900a6119249bcf4b14611b4e11b8bec8c0b24dc369427f84fe18126b5c27f1ad5148613f85209b2309fc759468384fe1a0a6c4c27f1cf1239e47386d291bb237436943ff87fe1b4a45ac8b50da5259e4b386d2903b20743694d639ac61b4a6c3ce750da522be45786d290c7218c369402380461b4a23bc4770da526f613f89bc9acf09fc7e54d3984fe3c7a698c27f1e49232e13f88ca9a4b09fc70b47898f121b4a56ccad90da5219643286d28c3709fc30d41a784fe069a467c8cf0da503de13f80f68ccb09fc3324d2384fe39822e8c5d10da504ae13f812a84ef09fc13b4d1384fe367a688c27f1e5117b613f85ec80c301843694b2584fe2c92197c27f065d338613f8dba994f09fc6c44ca184fe429a5bcc27f16f1321613f8f3e807b09fc01e46e184fe1b822f3c27f0bcd30e613f8f70985f09fc75b4c2784fe394a13dc27f04f51b3613f86cc971f2e3c3694bb984fe39525d0c27f1c0d2e7613f8f748d5309fc3544b9b84fe3dca40cc8190da52e1679c86d2969f09fc7904b4984fe3c9a57fc27f1d61121613f848495f709fc6924adf84fe38fa55dc27f15bd2ab613f8eae954b09fc7a749e984fe39ba0c3c27f030d259613f896493c309fc69846b784fe1ada4e5c27f1a451afe13f86be8c2f09fc30b45bd84fe16f22d8c5b10da50ab615686d2855f0abc36942a385461b4a101c2030da5082610486d2842f09fc10b429f853e1b4a155c2ab0da50a5e14b86d285430a8436942a5854a1b4a154c2a90da503b607686d285330a643694295852a1b4a146c28d0da50a4e14986d285230a44369427184e21b4a147c28f0da509ce13986d281cb0394369420184021b4a108c27f0421084e13f8212841f09fc107427584fe09d215ec2bd0da50ade15b86d28b6716cc3694205840a1b4a105c20b0da50ace15986d28b6f09fc2db43a784fe0e9a169c2d30da5038607086d281cf039c369426f84de1b4a075c0eb0da526768408028927b1e9c17087a0927303a43ec471d97722e6c5d0831317391c1e38e84ff0e0d24de100833691e3167429844419e761102473cf3b1b0d237679d8c84916b3cec4f047fb9e761fea40ecf3b103922be79d9072821b3cec08643d99e760f62443cf3b19c1138e79d84e288ef3cec23b42d99e760b62424cf3b1091192679d864890173cec40546459e76191226ecf3b09b9219679d89ca816f3cec05b48299e762192336cf3b0cd9208e79d8e308be73cec2f9467d9e7619f2339cf3b0ce5181e79d860684473cec11148199e763d6a40acf3b1c4d200679d8ea48fef3cec6b347d99e76377a3c1cf3b1c8d1dc679d8d908edf3cec6e2417f9e7605fa35ecf3b0d791d4e79d8db08e8f3cec68947379e763442298cf3b0a6100a679d80288d37266c2e6899c8a571dc424f876e8a43148429546839a7624da33bcf3b0d35181669282ba881f2e145ea437f9032169c40842b18e8e0d641b083650ea50a9e3ec80250ee10a6e49e8025127108ae414882d092e20d202ac05504560e9c15682a707420654222801705360e14400429b897e) (ReplayFast.packedGroup 6 0x13ac26f8469173a2ab40229016929f251c49c84b509d6137c0ca894f08d2255421a89b311a525560ca88d304a60b724a7c195128e253c5a4825311a5253e49c8195128e12d426f843511a6094416e48a9897e21a444f88a9110202cc397494789d6251c23482a300aa234a4a3c2ab0542234a49cc4eb09be118c232843308622d3c1574927874e226a488c0611761142628485070f9d243e53c8a750b9a29ca478ce89021a075a366c6131c7a1b32467ccb1050a289a465c4c502c23552006c00d1ef120861948f8a88db2ee4410846c916b2d945908237128d1dfe26f84c50efd229e1218cb08de31bc47b280450575224660489be909b15540278212906b2ee41c5827597721b34493827481df046c0774831841e084400989b0905f117c8554821834e004480e479586be35ba1e9c3d30f290ffe01283ff0f29205e6fc8be51ab9181e19386068ff70a0455847e5878628c23f1c30d1ab51f6e7c187b68fb32e4c15a476182421d821a3c239068d1f460ed87fa8daf125c36b418783e2061a36ac1f30da91f2604189ea8df31be415b47b79ce60aca3d3c1f50bba14c23cbc22f0e55120e24b84828bcf34cc2f342bd97820af226dc11b09b51e1e3de8025105d1dfe03580288e37017c5ca420d857208343b0892485730ae438d476984ae04d416d47258fee0e6a391c8e506222242384c8cb088a401236ac56911e11a761e189bc8c670bbc19b4325864a205a296c72309fe1c22226cbb908cd01863cb80610f0e1e9c52540618f5e292c02a8bbd089a2eec03085c9177d01863d7844d17761a7438e8a4b00aa032c15b8bbd0b9e1c9403084470ed2298416287b680c3292c3d780550d3a1c742268bbb177a173c39280610166276c186852d0c65018606582b7005a00e44a78bb700c23bdc2158b8d097611fc1608a608c6702cc36a444d94960154065869d056e1c743d78bbd13b60c3422687c90efe2efc31980b30fa22edc01c86d581b2046c3ec8a61023a1b523ecc47f17fa1d2a3e8c54d0852353416982570976253c23f802d14c2047406c47c98f5e292c02a8bbd089a1a7438e80b301960adc4ed87250f9218cc06c802d0072253c5db825705d7153417546338f5e292c02a8bbd0d3a1c74059852d8a5a18ca3e4c11b0246047c4a78afd14c2095c02f8eba889b276c223844f08991dfe16382c314c2364c5c646d595fa1dfc4a7444d889a2edc36a87248d3b1a7452547b78c1e2ed23d7ca4b063a0c3c3cb87af0ce230ac34ec28f0acd19c63c38a4b00aa351c187831d13b6099415b867113161a7409a87b68d3b2a243e4814f194a1a742e5823119523bdc5fc47c98efe2d623dbc30f063a0b6c12587b717f232a415f87c88ce302cc02a8d47047a2c34328852d8ce214b482f47c98c1e328a3dbc24b05862fe23d7ca4b0f2e1e9e15285668f2f0e9c5254787944a1e1a3c9ccb7004a13743bcc1a109fa1de23bbca9d0f651c6601284dd0eee13e438c479198be172463140a9882202a23c3c9e7062627ba3bfc1a903c91c5e3a98612822b1c5c08a864e8ed71b047614761823e243a15cc12105711c6e4888a808e2f1c6c38b475f9dfa2552346c68d09fe1d0e3b584dd0efd1c6e26e871a80ab01541cf473b8ec213f43af41e3873e078c293473596ce36ac5a6473395b608b2397c0391ab2132433d863b109a037236fcb8316c20c7458346b39b5a2192190c321158a2f7c18f8bc686430c84579831d15c50c8618d832119791a56276900107391a363e884dd0fd908ae11580250f6d1a263f284dd106919e63f184dd106119b61528195001a293c28d8c27054a0e7c00681dd07063442325cc35197e0a1451645bd812a00a226ec4dd0a5b0dc41d044dd8a5a13741d085bd074e13741d0852d076a192410f8ab703860e7c0ca832700aa0f041a782fb0c9607840d282d3103238e47ef82b68c9708840d88f85167d192680383508ba3011469d82168b7b06541e08fa906a615c46818f0f1aee3bd22a1c3530bfa340c346880f1e11137626e80250f4613f40d1452d8a8614b426e81a30a5a070c01281df0e7e0f041da839f06c62d72296c5bd076a14b22dec02509fa1d022a1c3b5004a1ccc296c39f03260d8c6da44e582fa00a226ec679073f06541cf864a88db1b84234439f89fe0e7c0ca83ff804a0f4e27e8796873f06543c843678dbe3cd2199c3c30c1a34ba15cca81023a285a104c821004a1e9a0b7c5550b6d054e307815306660d9c1cf8dbb09ba3404104816f13c6002c15c860b09fe0f4c35f85bd06121b8c45d852d096236f21e9c00b1c421e641568caa873f0e9c0a94367890a373c57f43338c1e182c0a981ef032a0ccc2ce827915fe06dc24a8c9f065617f424785690ce50cce0a98dbb03de183c0ca8209040e1f64005815302de13fc26e87370dc61e6475e814518cd08260a9860f041207bc28f8dbb09ba1e2c6808d310c92322a104c1ef008a1f64336814b027e084c2aa878a83ab229c014415381d6054c14682a3053e0754104860f03de137419987d88573040c6d841d582a60b4c15180eb135217442358151027a183c0ea41538c1e054c101816f09fe07bc15c83670962042c4d7436789fa1f2215cc36703de054c10187d903b608040b784ff08da0ae41568c5a857322ec07582b886cf05bc1b3849b06ce07bc0a982030fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x3206dc24505b5000626f8015097e343c067803b09d611a43df80db097a000425b849103de130c69d878281b7067c43a8879089221da067c0cf0546036c0ea88ec81b726cc42e84bf002a343c475803b082e20ac01287b8819f033c4d9803b097e0054687815f01b6090c101819d111a105c1f187f110561a3c122835f1a6e42e442a4203936606bc01d84bf0ecd036e06d89b310bd057e4d982a302be21840eac2530a3d057e06780db11f226cc0d782a3007612fc00a8d0f09d6094c5a8861f05ba19943b38465033a054444040cf854621344f480f28077033c01d80db832a0a8c61c86cf0bf9033e067803b0546249c01d80d30545033e01d82a3097e005468784eb019e11942dd40cf913600ec06782a281a7051405a40cf82a202d201dc4bf098a034c06d84bf002a343c01d8ae1128a034a01dc15f01a612fc00a8d0f098613140ca829f00761bbc1018307019e0d4c142824510ea219c61784c910f5057e06984bf002a343c26184c502be0c2c19583a5060e23ec32482451399057e25f84c501b7013c194818e81a7034c47788e501b60e7c14f8723062627a448340db91f6034e0af80d301b609147c780150bfa15b430f40db9a7e033c12281d509d612fc00a8d0f08d20e7406d8872873b34fc12280150de22d541adc14b0359036e25f80151a1e06bc06d88f517463eea06dc4bf002a343c01281af11ea2e8c06d41d5873e0a7c19789cd050a22a2069c4bf098a034c02781d5032a063a0eac35b02be075414684bf002a343c06784eb08d2179c45c885f11ea0b0c00a841711f223f41298baa83ab0d6c069835109d612fc00a8d0f02be11a445c88df11d227a41a2887311ea23fc42f844f0626206c401841703aa23e21adc0d309d612fc00a8d0f02be11a412886830d0a09441ce84bf002a343c14680cf0bce0f7c1a8835a873b12fc00a8d0f11e9034e27584bf002a343c0af846901a61a1412888f506a221cc227835b91d2237c45c835b068a17421adc7810f5a0d743ce40d389d612fc00a8d0f02be11a4069829f10e6057c27584bf002a343c23480d3053e2e8c0d784eb097e0054687846911ea113c198c739004a1d6a069c1af06a212fc00a8d0f01a606541cf8c39066223ac438885d111223b4227841702e21d8a198c33106b616b41ce886e8b5b0c441a28884873b12fc00a8d0f11c2216c471844f082e1d8a198c4bf002a343c198839d02e20c4440f88e0873b12fc00a8d0f111a223c427844f082e206a198c4bf002a343c43a886702e2207a069c1af06a222e446f88e9068a2e8c25f80151a1e1cc43ab881f01a621d20afc2a116a2057c173c9e90bf905d65a885fc82bf0a8402584bf002a343c0ba830b1942057a0bac15f00771a1433681af0075057e5a884bf002a343c4748ae111ea237c47c85591f2a2b740d7885f17460d4445c8417068a1d5200ac15f05ce005419889a8802b057c25f8f9109d6137c00a8af502e90b9e0af84bf1f22156c26182e704a60e7405a8810866b0654370829e85cf0cd425f815f1f2207bc46981950dc20aac02a85ad05ce0982408c2010bf236322d6c4eb098a10ac04688af08cd0cd60af8249048e014c2d681af205e0cd42fe45ad897e057c7c88249073a09140f28898873b137c25a8f9e82eb0bb416d415f82be06540ba88d2841720cc0c5c0250f8505d60af839d041608040ba8329009e065449c841103de0a8414682a3019e16b40c585e711f5062e25f84c509be15b47958ef705b610cc0a881b10315179e1a888f511d2237c43988b90a7e02cc227834507c2174601288108b5b137c2188435029e057c1ce820105b50e761ce815f02ea0cd419485fd03ab153c2f3417582be05d40d784df08660654469889b02a207920bac1d50ab2057c0ca8175190a234a0bac15f032a08040ba88d283ab0e740ea893909be2d441508435028242aa1cec33102bd07560af833102be065426f81d5086610d412988a483ab057c0ea89b30663065446941d582be24e40ca81d5040212fc1ce87bf066221e40cf8fc111b10cc61988872873b057c0ca8ae083ab075457084bf0f7e1f342d688fa83ab12fc57087bf01a621ca0afc1d50ba207bc4a381d5008a137c4ea8431113e0a544aa80cf00aa057c03e84ef09da13ac26184c50742253c10a851911a2022c01480c910d20da41ce83071a7a1922434c05510d1255627784eb098a021c09b80c90051253e050809f11a30794434489f83aa011444f80a11a76085244fc4df03aa2754218889b029a07920eac8d100fa07544a3889f00aa0a54067886909be10d42a78618913f137c21a85fb00fa07540d5889e91a3137c4a7843483ab137c21a85fb00fa06bc0ea889f897e2b845d1876683ab137c21a854f086601f444f8947129e0a540ea8215001e0e7c26f8433086a13bc0d781df03ca04ec0ec820311a20ac4784835084070dec1b741d583de13bc27584c509be080c12481af03be07940ea813b0191253e2c48ce09153219c43d831910dd227e26f889f086a10cc61c8253053e229644d815105b5227e12884df13aa3f04218486990d2229444f844f1151251e26f894716a20a8455d8434928f012c26f8947086a162481c494789be27542188143127242ac15588d29273137c49c84b5128e253c4aa8d91184e153c21a80a103ca249a4aac94f128e) (q (ReplayFast.packedGroup 6 0x6540e09031009e26a40af83a7053e0aac4ea80df064e0e7c0f285fb09a60e841358b3b0562359417e87831eba045438c864f06ca1c0a0e0c3a70492057c14f82ab032a275406f81c10ad2183c2c483a105660ba480083111f5a22ea188d001064e1e0c462830685d309241a942b3832a192480084e11312373c0ab820d0e0a137429641c182be09ac1d0415f832a057c02790310742092406f83a7053e0aac14a89d5064e17ec2c085890c0e133c1a888150eba06541938607099e0dc4117902f00aa0e7c159819905d2183c3c1859b0b3214bc3fb818f00ae35e40e081e1088e119c08d813b0622347c18984ff0346068434483bd02022702189c02d063a18ac31a80d9204e02cc5378a7b062629b2188c055073e0c4418c80030c6e18b44be831d805a01da18cc31913fe28041898a0c8633190c15f89f2862320145458311063228fc1898a228633000c6a59060862330a41898c4885d30ba42d1852f031d0ace8178661180a06320f1c5891a1d057e1d385fb053e057c569839f053e0aca0afc39f053e0acc14f8c65053e0e7c18c8c5281bf078c06f854d0a9615242a785850b06057c18e83a1065e0c4427f8242865f078c6f183a0863b0e841848743073e159c188c37b07060d4c37c80070f2d057e0af8309073e08b40d681af03c2053409f832108d614ac26e8fe90f65057e269839f004a0c2411681ad035e07840a6813f064211ac0af8fe90a0219e2184cd6507410c1639a82e30f5e2c3a173cdf91a4d08b61cf81df0a4d078e1cf854b0a9e065428e81e313da037c2b341e38a3a153c2a58311032a0e7c4ed830520020c1c0f180df0a920e0c37c874f073e276c1c186f9032a40041d3839f01d615441ed84e083c7153c2a580131c7a16142c18ae9035e13840f18989154d037e1d0854f0a92152c2a680df045a1614173851f1c7a147464582db2132065400b908f051e0a941cf830913da1a3438e8745062b0c5432082bf06f10c56171867106c20d641bf8be086130d6c0d742e781be06542c2822d0a96150a116c31507420f0c18482e7032a14742a7854b0622203c1bd8519073e1614116821b0c810c2617381950a3a153c2a58311101e0e7c1be837b0e3a0b8c1cf854f06f6152c030830f0a32183c5f1822d05862e5a173c54b0a9e0e7c25f83a1074e0f0c1be83c106f60a942c2871d1262086c32082e30ce22e5a10dc68d05ce263c27f821b0f350b9e01284dd1ac1037e2a5854f0a3a065418480df062206341d382e686230e7c0ca8cf7060a276a06fc309078a037a184c3a7032a037c2a5854f0a3a0e7c14782e7031a276c184878f12861f92184c54b0a9e14741cf819513b60c1418483531b263402173c0df07420a3c2a6854b0a3a06543ae858509a635944f640df8a9a152c2a4854f0a3a0e7c0ca81df0b06149c0c685e101be0c4439a8f8b1b020e0c1bd82e720ee0c2a188c3a7032a0e7c2a5854f03be149c2f0907706220e7c2c282b1062b0f041d043118a92152c2a68583032a0e7c2a781df0a4e063406f82a505ce0a3c18542e7827a2ff425e847908d1037e0ca839f0a96153c0ef85830a4e063425f84c70bc215342a483110dbe16143b582b107420e9c1e08fa9051e3bd418a80df12920c7449940df85ce0c7411e80df16fd0c565c4831d16150c460ef854b0a9e0e7c29387350a9606540b185fe86170c2c5948a5105822c5a185c2e7063a2cdc52e82c116450b9e5818af7057e2be2172c44f0e5d0b8e18e831312210ace159831f0622315a159cad706262b42135c37b1c79034620b80d084d3031469042438fda00943c24239856625c415e420f80622fdc76e41eb83de07cc15a41e988be16ea0b6c775092e1e1a0b5c3c90eb9035e6078bb2819b08ec57b40798472090c4a540338cae192c50880cd00661d243428a27050a30b2019c0cd03d6284432b8033082e05ac0f4828503da2f9c33d8c2d048a18c40ca839f065e084456685191a7a29bc08e805901ae05b403c41e993e60914513819504222774107416b819a07ac01983d50a6a195c0f4856100b605ac77f834104d628042c682bf04d2289c514839f13960b8c510426b819a07ac02d823b082e00cc50881ed0cf618c403d8203823602d20f5ca110cae07ac1428c31066a30b20f5ca110cae28ac5008335119d05ae32f86910b5614ca066ca110cae30dc51781eb016632c41cf8685066a1d2465d8417005a0f5429c8203198227344f4822f048a2b94601805b04d6197c066869102d60f8a135c05b0ac207ac77f834104d6185c64882e385c60b9428b420399620cd465d8539073e06542f18203065e08441078ae5108a1464007895710621a3c1a08d371dfe08a46014203882e08bc1228c0301a315842be84170d721aec348862f0a660344584419f95863e720bac97b0da63162067c0cf0fb1057e3df849f1055033e2ce85910569028e37980250e0100ee46f88b1062a222a006c6e7004a1b92000c01500020034128814120b22fea006c001009600340a2803b032a028c0f2403b80020a845a8803b05ce06ba01dc00116a235ec01d84bf002a343c47a885f174623e420b8764801b000406784bf002a343c27584df02be118c0ba800d1d8220f4450417580020a844f4817482bf06c400084bf098a05247e6800d80020a8402580cf007606c425f87671a36) (ReplayFast.packedGroup 6 0xc4a06ac5d9016218ac31a869901aa14142f44169800e0c7454b8311133e0dec1ad8a3b066a156c6698417205218ac34890bd06f104560038ce5063a2a5c1ac800719ca0cd418e8a971a7e0c5a06cc007006a2bbc02783351916034460882450ae20854194860f044d034619a828f000e0d6c51d8311133e00b418e8a9700b200d4577804f06f60cd408d821313d2085c1298ce7061a0ca46588cdf193603442b08537068a1764669821d022a197c20886992182343a01ac007066a05a4122837d006a053c77b9082806b001c19a8169048a34fc1be8cdf18860d6c51d803506f60c7454b80b10236267c18a81510a3e3364163841919ca40a477a862b00d218d434880d9217a111c18c8cd282d3001c608833502d20a3e169838282d3001c6088311133e0c740b4837b152e046c658819d051e0b0416682c918863394664838915fd0c46003831106690e0e0038335063a2a5c28f828d170d0dee003833506f60dfe188899e86f7001c19a837b188634fc608823719610dee003837b19be0c7454b822f06fa0b04608437d800e23ec619437b800e229a1bccbcf19b10d6e0038bcb06690d661668c10866b001c637432f96920a5a190c54b0f4d0c760038c6f000e2f7218ccf471f210c5e1638c42862b001c5b84313800e104420b83fb19a50c460a58b7084cf001c1338c1d0d5231ba185c5971a250c260038c6a860f37dc3b84303800e2dba176c00711810ba600381e116790b9600388aa85c7001c4e9407980f22564171885112a10b8e1208b1285ab35547f342d182820b7215bc0370ebd0ace0ef8e42806300c450242b183aa0a8a155c45d009a2e6a153c5850ab90a962cb85b6853f0a7c4d28ce9082e33b214fc29f13461064675429f882a269a14dc2f500510a5646c88d70b92236a147ccb115de326c608899f0cea00bc02d82d484f7357c635426b966a1b04130425986523f82116c5971741086e2e78c6e83c7001c59e41c18c0609ea0cacd7901bd060e13e83951cf505c620e84b6800f001c3c940d18a72034203cc959047e01e2003c00719f60e820b5ca5714b6172452c400780aa001c1cf8195074206e46d48dbf03ca04e408588bb19162b9c0c685f907461f3c39f87cb02e2210a061c507190d01562858026800f0154013800680ab142c003c77709ba1de41d083c302d61ddc1d0800700aa1f1c0d183b1073e0d5c0ca90990e260f3434083c90cd20d34132875c80ab068c1d881b9073e06545078d730d0219a400b83c31146184c07d85bf090e0b4427082650d29001e0b583a700aa0e840ca8327000e17f444b83bf1bf20d3c17d8ab70c921c4c1c380650186398c4a28b2d0aae060c0868095035e3ab471e8e9d08fe121c3dd846b09c212ac14d890482d70e8c0b583270fa105ae1d181c10742065400b83c31146184c7a38067090e05aa0e0c3a11bce225c1c380c30745060e032874b1d2206bc12582b6818737e40dc80c31e8d05ce68685fc82bf0eb4104411580b6197477f40df83061392040c23313290186025854f042d00ae0f189a8800f020403085890b0217ec01580df032a0c9c1d083a700aa0e0c1bd826b000e373c4c484e1098640043c186e3120605cc74886f8800f0e841358055022a0e142c08195000e40042ef848109c1001e1c18327164e192440a824d162a001c37c4115956a08b2040c0610bf600ac06f839f062e276c2c48581064e0e841d380550c0e07046d6875d102a02040ef81e103520b4c12c86a70f06168a040c305073d01861d085fb00560e7c040826b1b523ea4791821b0c820b8c030830f172d020602a83a70bf600ac06f839f032a15a46a6860f022a0c240dc81c10d2a24c40408025004e13fc3f7832506b2263c6018c07053617942668838810335340dc8195074e15a40e08695015a1d7402a839f0ef6057c04082db051e3a2409c8d00851f06e40ca83071176042c0ec408189261d740ca8327056e0a3c40c88af0d4a2c7c040428f864e007c1808d010a6205cc67f415f8372065434a875d073e057c15b828f02c639a4190428f864e0e7c40c88af0d4a39fc29e8320838323741c18dac82e7042c68b88bb056e04b43f2415f83720654147875d0d2a24c416d815f0272042c49b415f9d1a054446441158c1e037c6a6856900aa0e9c2fd802b022a07041d3828f054a183c02a8195002e0c9c1cf82db211e057c6d68301117612cc2218295045a0c847fa809d005242841f683eb053e137466681730536263c565429f834212841534173873e33343d9817310710a56221840309660c9c6db81890f9200a20afc195002e183c8478055074e0c9c1cf853102be166c38e868d05da0c520e0c28f032a0c9c1cf8b270f06150c11681df0bc20e3477a8119061504560ca8115164e1b5415b854303821f4a08acd4d032a0e7c08a81e10a4e0c144f69001052904566a68195022a40040af82959bde22ea0e0cd810459057e0ca89ed0d8e08b208ac567073d00ae0ca89d5038240c402781af022a00ac0ef8195038226a4818801302be275406f829506060c1c1bd85250b1642847a5429583820c22015c5fb032a07044d49031009e134c08a811b00560e9c14f82ab052a01541cf82b1155e2ca44eb8b6516be2d9c05982e485632d2c18f89c915522ae455980b30b1a113c06c86370c761a4c31285ae822b))) (q (q (ReplayFast.packedGroup 6 0x2a4a285c00719a9141e00388fc8a0b001c66d4501800e31c227fc007134113960038a3c89bb001c54c44d3800e332a266c00716e5132600388b0898f001c5ed44b7800e2e7a250c00717a50aee00382ba890f001c5804481800e254a15ac007056911e60038ace88df001c64c4463800e2b52227c007192d112e0038c668893001c47b4443800e33121fdc00719190fb60038b6887c7001c57543df800e226a1edc00710bd0f5600388e8879b001c4794399800e0e621cbc007072d0f2600389968783001c66b43bd800e338a1dbc007195d0e9e0038c728747001c5d343a1800e30321cfc007146d0e7600389128737001c4ec4393800e2f521c6c00713350e1e0038a68870b001c58c4383800e24fa1bfc00719590df60038b5a86f7001c5094379800e25ea1adc00715290d660038a62868f001c4df4335800e0e6a190c00707250c760038c448633001c61f4317800e29c218ac00716550c4e0038be88623001c62042d9800e280a16bc007188d0b2e0038a52857f001c62c428f800e2632142c00714f905be003816f0b26165446984f6847f16a40064233800e234a113c007146508760038c6c8437001c4664215905a13fc3d5420f800e22420ffc00716d907e600387b708be0ad20f3c0070cdd057648089de826303ac16d4115800e2bc206dc7eb004a1df206cc0071c8503460038da480ff043c3c18f6a80cf0f4c1ff851480bb1e6401284ff076e0c9201ac00705ad00c6003827106421252016c00713ea0a145f4400d800e2dc40038c6f006a0034018802d0e1a14b401287130942001c01688fb19b212f46f784b8801b001c033800d006200b40f2852d004a017411787f880bb001c018802d0332104422387070142267c5d4807f19a618ac329863503fe000c5ec8a3b08ba0a8402e4067800e337c0068031005a17ec26687110a5a009427c8712801b00c4006802d0e1614b40128713094e257c5a0405d8436336201bc007009603b424282b48063001c6378007001a339401b8a97006200b447d8b711a8a017403384e080bb001c6648c11057e310a01bc007006a036c51d8031182200b402e811d133e00dc12882da806f001c0068ce5147600b45ec8037044e0b6c12b8cdf196203643288d37068e034206dc007062a00346728abf188600c460882bf199235141608a968063001c0068ce5005a3bdc4cf80350062036c02b8a97023a28ec5b88007001a339477b899f005a036c02b8a9700b22f648088cdf0a760b6c11781e50332083c2088417183612f202bc0070ae204c43d282ba8063001c0068ce51dee267c2b88cd90246048451d8a9716e2188c69e8d9319be10640038cd9005a079467984ad1ff200943dd400d800e31bc0068031006a0a32018c007001a310c0ae824503f100360038bd9001a0454018822f00ae267c02f81e702ba0af20f3c007045e293466f823f1961015e003824104660872018c00718de003402b80350061015e00385630abe0852018c007001a00c40f38cde8063001c006803105760304147899f022a2f6401688fb0a7607fc328865b1a6e19fc2be8411082e334c25e845100ae0b2c168c4f70c062502165c00703962dc202bc007018200b447d8cb51f72015c6088dfb05960d04664838b078d00c6003828f133e04540068bd9006a00c4148865b188619fc1618c111b26337c29d855f0afa001c01684171d56334a147c007001a00b416d824b18220b0c165874d1885089e117815c843b31bc10accdf1b2630420fcc2c3182103660038cb117b207ec69581f919a6337c7a0831b085a03620f3cd931822001c0f3800c822b001c637800d022a001c6c98c1103cf2dc46a282cb199104560038cf8807b013456f400d800e00346374031800e07fc0fd8cdf01ea334a006c00700622a5c08a800c8063001c018899f001a2a5c168824b06b100c6003800d152e2f6401681e705ba42ac1178447042a00c401e8cdf19a614ec2af84170cc614ca10ac007152e16fc0168cd91fe204842378721004a1c3a0f3c007022b0a4418b4035805a02d2018c007049a0d62006c007152e0af401a800d000e00c2006c007057a00b46a18007001a334c66f8bd914760af40168115133e047402c8417016a40fa08ac007057a00b4289811482bb00b416d4115800e0d62006c00717b2337c51d803701620af40168cb1047e04544cf811d00b2003410e8aef02ba01ec20882151e6e339a0aec00717b232c411f8a3b006e079c314862b0c2a194c0ae904f061a35c47a0421d847e00dc18d819d0faa413a10ac007023a32c401b80b1005a258c32c863916e236bc05a8d8282d3104479b4115800e00b4023842b1ece0d6206ccf3715dd00d60038cd90b9a337c0038a97006323ec1668727182100b60038335006a0c540a89083000e0c444cf8315066a036401a8cdf005a2f6418e8a9700b2046c0a88cd900620d6c15d8bb911f609fc57f80c51c1d0366003803519be00b45ec833504820dfa06ac41508963b4481440d18c1e332201ac007066a0c7454b88fb0e4e304401a8ce50c1e0b246644035800e0c741668a96805b001c47d802d0a9e32cc0688c10805b001c08a80d906b628ec188899f005a0c7454b8059006a2bbc027837b03de0cd408d8cdf02d2034460882451dea3e3c10982150036339c18683290a6e326c06a807b05b2) (ReplayFast.packedGroup 6 0x4fc12185590c76264400a872a8c5716f42ac8243027e188615f8379047a0e8a2dec55903c5169e16582c7062915660a281410706090c2d3800d029207fc2e7830316a215622d3cb470ab3121c11e837c8a5b105c29944d383fe14bc2098302897b0c2410e84130a65127e2e4821c89231afc1a844838c42267221bc437042911ee15e8f810b150236046821488970a8c235440388060852221caa5030609cc79743ff86c60ffa1efce5b04850f7629680250e2613f438a43cb8016345c6d4422384e209bc11143ab849241dc15e438183ea07cc2d683730dd10d9e2e185c50ee2138a1afc123068d09764a6825d04850c8e17b86788483165c13c8ca70022007c40640cd9d8a090406642e782fa037c4578d34845b259415a421b83e23552103c4cb0bf107c625f80151a1d027604e8214838f1a4c0c3c4390429028605082148203040424d85c10c9a071a0afc43b1c760852073c78d0485030e2d285e68093001c11684fd1972001e2ac84fd000e061c0248559004a057c3e385c10186322c07384470b4e3b2400640e7830e057c0128049000e1f1c2e080c3040e0854200822b0f82054c07380fb027a04bc700832307260e7c2bd85790ff5039e0038c8b030e15640af8207004a1f1c115804901ce0f140f8844281cf1bfc01282150f42039c39f89e303b635fc12186f71a9a18843b7807881cf120c1af824307960d9c16940c384561404269850502a2198a003c1870092156410a800701ce22dc27e80c281cf042c3078d010b86009407383cd09fa1bfc10d8443135e127c00780110f8220a413e81530c6a1904169872a8437042c0f8c15103ad039e27e815e800f0124085818701ce2aac10d80c70922137c1eb800681cf061c02480e70b860b9c08583c503b2075c0db827d0612051c25885e70b1615542da40e78092042c0c38493070207c41e28aab03b226bc2e181b71b3209f4067858b01d216ec0734381830e124c024810b07021234063821a8703061c173c0250f32081e307844a830f0f0c6e78049021608ac1e18cfd027204ec1844049804a012432487128093081c0c383c5042a0b9c0f28aa721460fb40f1804902be12a40ff42e7878a07c448082e705e20e0403283ab0c2613b430086a71ada1dc4086818104510eae480838109a208544c48ee709c21fd4441823307fa3d9c02489030d250e061e281f103b22aac27786a71a9e0f744418ef485cf24041e2834f042a005c1b78613095613847d586a71a9e11ec1738ef50612177448185fc830f081c1e282150c06002c24a88a3030e3ea4011859d131212ac27089011aca239c22480579b66015a103c2070ab2009427e8712840f009410a86490f42081c1e184ab076219da103c0250c921e8410a820907020eac39f84ab0cee0f7c10384ba87bf1124184860f07ae02d4282864b07420b347a682910a2617440e787690c55081e25e860f040e073c1ef8646840f10ec37f8f6b1f36001c16d860d1f6a06d40db85bd040d19de1e6844309763eb432390488c9313f42acc7df0ab200943d481b9078638f40ec8fab097e0dda2acc559042916be4438011030515661d6846d8d622d021eec60f1f563eb44d742e9804a1d041af899284eb1e5467a4215842a00943de802509fa1eea121c7ef004a19dc121426b86120de420a8532845b009c3da42118b5e21aa0bdc17b035d081e0e681b081b708b42ac82070422084c4f08d3904ea17ec06d86dd00160ba46dc81e30276192206dc00f0bce359c11489790b4a099c06d422d8b1608b415e420793d21564236832b040e09d42f38ba11b7618042fd86130bce359c119865f0c360f741e28e85036e09ac01443dd83c60f740ef459b83be078a13ac233106a09d42cd8afb0d991a6600686918d220872236c9e90dc211b438485e68d2b345c15d450f902a17f2003c0070a1d159600385648d27001c420427b800e09ea159c00705651a4600388be81af001c06b468f800e2e92346c007109507ae00381ea8a23001c288403b800e00ea11cc0070471033e00380ce8d13001c45e4175800e05d211ac00704691a160038bd68d07001c5b144c1800e130233fc00712dd0a0e00382828cfb001c59c4679800e1c92338c007178909fe003827e8cdf001c5c0466d800e2d4a332c0070d35198e0038894881f001c207465f800e352232ec0071b11196e003896686db001c1b64657800e1f8a329c007103913c600384f08ca3001c6c3464f800e218a325c0071715008e00380228c93001c5cc4477800e11da321c0070d3919060038bd08c77001c64a4639800e323a31ac007151d18be00388248c5b001c5ba462b800e2f0a312c0071791188e00387288c2f001c4294615800e1fa2303c007104d17fe00386f484ef001c13b45e9800e1f6a2f3c0070f151256003849486e7001c1b945e5800e42da005c007001517860038c4a8bbf001c83645d9800e19f22e8c007210516be0038b8e857b001c15e45ad800e3f422d1c0071e59067e003819e8b37001c5a14599800e32722cac0071d69162e00387b6830f001c0c3457d800e2bb22b3c00713e9158e0038b908ac3001c439455f800e28e22a8c00711f1152e0038cc68a87001c51a453d800e2a4229bc007198514d60038c3c8a67001c634452f800e2daa295c00719a1145e0038c0a8a2b001c47a4513800e)) (q (ReplayFast.packedGroup 6 0x1a0c02c80e900f503ce6c9851f016a159c117811b00b601ea071c00d0e5a19ec3188415050e048c07186831b26147c2b1822f1611038e29f80e901a9035e030801501ae02d2062c151073501de2a1828709410186030802d002a031405c8077038e19c4129824280ef124c00a81f700ee1694062828b0cce1b140308567027a0d1c16685d2818b005401a806100ee0314158802d002a071c07180b9027a18ea071c555042a02d409e84b5070e16e435b831705861372062c03500ee1554030802d002a04741ee80e301e6071c0a880c5042a12d435b8385059a0b0418e40c5802a0f7401680c5038d03ce03b82b10029038e5bd8077806a01840168077002a00340e380e3018a02d2071c0e30a2e14ac05a813d0b9214f4164850b0c1e14da071c0b5023604f407181ed0cf618c4079835b070e08ec58440f383da19ec318902901d308bc28f40e3868e157c2b385c9059213943078226818b0544320407783aa0052030c015048a147a01ac0b900c219fc347802d002a00d415881c680c301841ed837a80c3005405a8015073a00340168061006a071a030c015050e0754240403582a20e0a019c12106bd00be1c680e90a2500b605c8015005a05140a48035005e2d442e88abf05d900be01680150ab205140978149009a00d400685ab0b52062c05180e308b200bc2a685fb0b1209342c0804907fa1dfc3a98da3109213dc821866105c60e3c39e402f801a174455f867d0b9e0a0a016c035001a16a42d5818b005a005401780d70576003433685cf0b96185c03085691be6345a017c01501e62782016c035001a00542ab802d057600cc030859d0a3e00bc2ee87a70daa15c412f402f806a00b415d800d002a16a42d5818b0066018413f80c515fe035c01740338b9217ec30b402d806a00342d485ab0316005437089e104a627a4195802d00ee00cc2e8407795f6031457f86e1005e00ce25a858e805f354c3078396805b278411786e1065627a400a8253048a014c01a800d0b5216ac0c5811b00661a3c30a802d033a00bc02d8077213a18a47198675096a113c2e7846e81af0544172406189ca0a1c2634035817203d401a80610aa600542dd8d670b4214846b585b708b60f9c1f8859301ae3cdc2fe861f0b2a232c11588230919035e01a85bb07e2116c2a98d6b01ea018400a80d70cfe13fc10982530cc9035e01a85bb07ce08541f8845b0aa6359c07a8061002a03dc30f80d681ef03dc84e821681ef165420c868481eb154c152403580c2154c01a8d0f07fa0fdc008805108b6069c06bc215002a165433f84191ad61a1434689cf0d12035c07a83130502159a07ac2c305b211e409184e90a8a17ec16b40d7896e0b0c2b14035806a116c2dd40358b76035c0308553006e0a9401a40d780c2154c06b82a51ad6165434685cd0d0a162428f801481af154c2dd83eb08ae018400a81ef0426085c1298dbb054a1a8406b80bf1b1a35f43fe8bed0231035e00a80d7016903a6090811d073d035e00a824503de035c68581b507b1035e00a8253048a07bc06b87fd037605942de863481af005412281bd1b1a12441e38634817302d400a403789da19da01ac21b03ce355200ac035006e0054030c4610b75012e21a8214802b012c01a8015006e07a436881c080970f7402584c1038e00dc2a4823303c6186c0e581e0809700dc4178034806f02e401a80370096018456f40b9806a00dc11980611a46035c05c80bd007b18340ec4037856a00d44b28501001a127c3108037006a01848558379056a02ec6928463088e00341d182ab0a660afc18d8fe30cb21a5c1f285fb0c4500de03083dd006a130401e90ab15be00dc35085ec807b085403083dd098200d401e826a816f12ac1844061801a00d407a864d025a09ec1a180e901c6082c83580b700c208b205bc00d0b5207ac05b80f702da0c22105c64d04150d0e32680f50685193607a800d006a00542c4827a8687085401a8379061209ac20c8343043903d607a800d0d2200d40a3896505d903d600685a90b56062c01a80f5096a082e01a81c1028e078a0e0c26b042900d601a8693001a07042d4864d09621dd441b8035001a16a410580490e3e0404520464d806a00342d585a90317062c43e420b806a070410581570bce1934006420b806a00342d585a9038212d41054693806a179c00681c102ae1936242812c806b19242c5864d0d263ccc3498215006a14b2349c6930c9900d632680350d27070425a85ba806b19340e080350276078a01ac6490b163ffc01a464d8c92162c0e0815702b61a4c370864d1a1e05bc0e584d10b35193634986490c9a162c2c489e08d27192432685bb0382056c0ab858b04d608545bc88930da2184c42681af033519de27a861a8c9b19242c58dbb0ac915461ed8515082e1542324c23306f7165c13b41c187ba07041bd862f194e162c2aa81e30cbe36ec6b3875306d2184a0e0c3dd0c5e0dec0f1836907ba18bc2f384850182070430946478c92191c05a82a08c93098412146478292098400a464187060c0c20b852e8a5b0de4296821c86f70de4184812306f509de41a82768c770d6c20b853c87ab06bc1ea872b13fa1d641b6436f80020dbc01d462b90460f722dec351078d0cbe15e8d1d0b1504b618485cb0a01005631585bd027e090c2ac863b065e04b401a862b0b7a) (ReplayFast.packedGroup 6 0x100c24540a582360292053c11b014d0a0608d8bea8437046c10d427f823612e2089c11b0225079608d81e484f7046c16e415b82b60f720aac15507b905660ac83dc83cf079c1ee41e183c20f72049c09307b9027e04f83dc810f021c1ee409d813a0f72075c0eb07b909de25883dc827704ec1ee4147828e0f720a8c15107b904f609e83dc829305241ee413982720f720a5c14b07b904de09b83dc829b05341ee414f829e0f720a0c14107b9050e0a183dc812302441ee427585a60f72042c08507b9041e08383dc821304241ee410b82160f72081c10307b9038607083dc827f04fc1ee408381060f720edc1db07b9023e04783dc820b04141ee413382660f7209ac13507b9088e1c482228483091c3d840cd80da033211dc1f3048101fe00e807e806300c4005422d87563c22115c30d06dd02b602680ac844f13ec28440a78822029a10dc4110975085e20883f6842b10441fe421388220fe2107c431042908362198214841712bc10a41fd885208520fbc42b042907b61f3821483d30fac10a41e7896a08520f0c4b30429024e049821483ab109410a41c9884208520e2c41f0429070e20e8214813f027c10a4099813208520e0c3e9042906ee2c38214834f15fc10a41a5884e08520cec4230429065e2168214831710bc10a4087810e0852045c08b0429025e04b821482db101c10a4165880a08520abc3270a61009640980250f3d054e37e80250dd9051632e865a825f1f74080c4fd000d01266f7804881ef162410a40f58cc60fb2040c8090102256c11b8bcc810308c4040409b81360f72079c0050d2903a613d800c81cf1e4463040e3841a035e0ab83dc81a303441f140d5804e162a016c439042a035406b802d1301035e209841912fd035621c82151902260c20a8c7c819f24cc20b8b04818b116c7f340ad88ba3542051c1cb039a1cda038c7ad09461eca013cb4f0029001e01387b5019e1c7c00380710eea03141ee849d01461f3c05687a307720ec423982751a820f7c3a040ad800e37f41e284ef036e075c0568112819f01c43ba87b502021f3a062c7b500e21dd43e780c502021c7a062c7cf0f6a01c43ba80a3019e1e8c44b8d5d0e8203143d440cf8f6a0ec43da800700e21dd43e7849b014603543e184b5019d035627d87ce819f170444e40718f9e1ed403883dd0146035c38f83b501aa08545a084a70d561ab435a86af022e1b6434586c9019e1e8c6e182e91c5a090a067c7b5076a033c6ee8740819f1ed405181b11c5a01b412188ad0af616fc26c8fa9019d035625980d509d637ba06bc0a30f6a242400340d58f6a035438f8da7000d03563da80a3076a03543d180d701f604141bb81fd1ed21d0410a8fd71ff9035e706848d042a129c5bb40d58f6a028c07381171faa035c07d8b77091901c63e780d5042a3a8c35a863f00921c7c25680a31cae01c403681b10e81035625680a31b3612bc0ff40cf9a5a1ea2051c0d50f6a028c07187a301d21c7c1e28007019e38742f984ed0c02005c18385fc819f001c4808571078a0d3c0ed89610352033c6f784c309de1e0c0ec85831d39033e45d83cb000a20846c580cf1b1a0b6a074c1c301c61e8c06a87cf03c203a40d2837681d31ed43e781010eea070c0f083b501d2090c701846d042903a60e181e10f9e1ed406a80e30f4608bc07483d306c20afc0a583d481d3071406a40e78f6a1a043558d4109f213ec5a082430f9a1f0c1d7821481c71f3c3da80e3076212b407387750772170426a84730baa0f442bb83570bfa0f4c2fb837681cf1ed408d81e1000e3da41bb40e38f6a0ec406a80a307ba076c38f819702021dd406b80e3042a2d047ee86ab06ba0d5c08b824307a636840e487a901f60d9c22084b11b35038e3da834101aa211c70184b31e46090c58d835d17fd035e3da84a7042a380c1d9824281ab1ed43a080d50f460ec43e781df03ca001c27d82750f86126c683877481ab03540ef81e5102e37e409c813b002a37e408383bf0f9e028c7d48049092a002c17e82fb110e13ec3e1815307d611dc2bf843881ab077c0f287cf0f521d043da8049078a24d43ba80c5875a139c24d86b10a1902e617f8350816b14c43a3832280f716b4329407784c618e412140618eda00943eb405984b6039a01ac5130a0a0b341d04033853e061a016cc7b082e320200ac015006600d455f802d16f20bb40a280b8806b005405a8035002a00cc14e8059001a05140a485cb03fd016600a8059006500d60198015006a02d402cc145099900d600a80b50066005409781450b4d00b60168033002a17ac0e3403380c201dc0628359006612dc01a82c10ac500d6030802d018a00d40e384c90e4e005201ac0c500c200cc02c803500ee0d6408e83dd00f60052019c059006a01dc03080c506b204741ee80330b4a099414486670d8a035c24985d70aee035206bc0330b2e00b468981c6818b02e40628033005a035c0e380d581aa16ea06bc0c5061600ca06ac597005a12d410a855104ed031600a80e900b200d403b8061041e04741ee8281005a14d42a38915002a03542ca807b82a2179203bc033002a3b6402c8061016a04e42f24059802a080c00a83dd018a00d40168543002a071c1cf8415042a162428f4033806a00b40308915002a003403b80d7038e19b439684150cf618c407180f30066)))) (q (q (ReplayFast.packedGroup 6 0xb4c00685cf060506ce0f182a300ea03ac0d9814f026a38d40e841b3840201d407581ef00a60a6c2ad82ef1f1e06ac014810703a206cc84e821485df17f4169c1f119b90aae4a085e68537006415541ab9f1e0cac742407580ea078c0f2817b80a605ec0d5809d040207c4169417b840205ec7c781ae82f705ec0d5855b03de17f40d38752838b13840e285fc82f708040f782ef01d60a840bd829b115d0bbe0d5805303e20a2c0f7817b005210fc27b80bf036e06cc71486248367079c06b82a31c6906ae2ad805309a208520c2c0a31c51018e100818502f2018a0c2c18503de014c0b381f10c0606cc014820100c606ac0f78053005207c4360429b83e206ae0d5828a837b12ac2bd8c80836706f4072826f1aaa179a0c2c1850572018a0d5c24300e60de20c2c06300eb08040bc4063830a180c10080530ab607c4121806303ce11441c7821509ee06e40038d0903be0e0c03a84fd06ad018e07581ab00c6035a0d5c0eb0c060804151828d00c638d419a82ef05ee07bc029829b0ab607c4405840d2075066e00581de830b014c0f881ef033606147e387f6830b180c0318185035604e40b3805301d607c46aa85e71f8e2e520d5c0eb02b60a8c1468e35066a0ca40d941858ab6014c0f3813b042a06140d5419b833604f409d81e28337018c075819b037238d415183aa8337018c07586030402066c0838065073e0a341d5c1df02b50e7e0f88d550486179c1cc8139073d066e37581f10c063554100824300c603ac029819b0bce0e6409c8225073f22d40ff85cb0cc5066e075828d172a056c0cd883e80c7018c09a839d8266078a031c1f10c060804075838f073a355417580530ab607bc031829b127609bc64180290c1e20fa14dc6791ff60a6a031c0530ab6021c0318f4704290e76075805303de06e43fb8e3501060a8c0ef8158871f05340a781e2870f12b424e8c3a8703116c2f3437b84a605e21bbc3c9082e14da1b9c0210225015602a838080e3015403842b780aa0ada1b7c05512790ab602a82ac86cf01543b9435f80aa0f8206ec05501b9000e02a800286bb01543e2435980aa1f2a1abc0550e7d0d1e2a985b6840f08140bc41318a32081c09885810c3213842b785d0840f04c42928523064e143a098c055026211ac1a389a907a6090c1ab820706b2093c2bd8165086e05e40a5852686b3081c1ab8243026211ac4d483470a4a146430c85f907e207b439580790d82029c054814b0359081e098846b0a4a146410385fd06af04c4235835700a240bc733435780aa15ac1e9813108d626a42928519022a3d1c2fc4131826208fe11f8006826304c4096856901d10d1e1a3846a86a338a40ff431d89320c721a7c4ab02d203421a3c9a905790d0e255834183ca07fa191c055033e0f4a01dc05507a640bc01d42c79582138215cc1e503c50a760b289d0849f15f41de4097812e093a14bc63d0d9204946f285d6825b04b40064285821a046a127c08b005108c607b85fc837715b40bb4121810606c208fc4ab03fd02ee255823102f202ec07b81ba8177047c118820305220d040bc81210176093c14285cb0b9a0b1c6264285936e173c4da424f849a25744bb82c112d108c608f8285024202ec4c385cb130a0a74163896a8377047c0dd85cb0b9a2a0c1a08a9e8377047c55085cf150e0d0455140bb823e06ec05d82310a223222118c1790406092c1a082910462173c60b82c1189d08c660c82c118a102ee18384ab094a0ae4020824f017603bc0cb8c7f052e2eb458e822f1e162fd41188c62849f236c61282b51966093a15cc3410a01093e1608bf48377047c24985cb0b9a06ec14e82b906820c8c1278a1e8683080c1544323853a0c8a15cc29d02f20ae4191c2c718410ae614e8f0b143d06ee0dd817919063c2c56341bb8376320c1278ac68377080c1258257052230541608c4c823f12ac25282b906460d0408f83470b9617340dd8a43060e286a0ddc1bb02f228644368c3313e106ee117834f1432065c0dd8255142a162c1a189e4869f080c125829304ae27dc1608a06868f047c50e81790406092c12b89fb148a173c1608a470526282a1a0c49300aa0ae419184a50682271c543817904060944117825714ca2a842e7853b15461fec149890e86830ae419185cb0b9a0d0454f830715090d062e6849309560ae419184a5068205e41424341845e0d04541819704aa06ec53f858b14be0d0e1528b1c8683080c125829304ae243c1618a6a8573124c0918121057226ec0bc82030b9617344e289c3052609344cc82c313710c8e1a085cb0b9a0d0c08f8761123624640bc82030526093419182c112150d0e2e685cb124a24ac494817904060a4c1268323058624821a0c91d023e24b2191c90d023e248a190c21f12010c762548c3a8637059421b431788b62b22189c56902ed0c1e12b817885ff05dc2b585691b090bee15a84610b150bb62ab82150bee019a174c0550ff50b9605d80f081531b0405442dd86e60c8410441e1880607841064289834e0a2216dc5531ad50b663c184888413040410440c389260f1455581d703b216fc0f28151028e06dc2e9818301850b5e1e290a308fe075a08dc43b02350b4e36084e1014e0722164c2770c56035a155c10309050a7e2ab8214851705b4270428982ca083a143c403086d0a0e0b287528237) (q (ReplayFast.packedGroup 6 0x13407080251efa0af2054c0e1004a02a43278efa815302a401280e301c207cc01481bf100e05fc098827504fa146c291821502ee42740b8806682ff15ec121827502630a0410d810f1ed502a607080e3004a05ec033822b015215ec12182750502086c13e859f1b99038607180250022007c064813101c20af415d827504de090c2bd80a982f6019c0b8854d0bf602a20bdc071067d05c6186824f074a067a098c01101920064071802500ea0a0410d845d08a20aec13980c102f204c40a180a5835a02920b0c52700cd050e012825f01b23e6c1108067067e18142ab87a68263153410a810d81b2427403340e381c6009402880c9021a117415d80c10c9e05a409881790c4a095c2fe413181c6009402880c9021a1174327801904ea053c1218131045a0db2098c1690bf903360668382824708a403c410d81c60144064802504262b2469484bf0a320a0407080e70579038e071828100a2038c5648519042634a40648025097e039c15e814300ed039e13a814f048615ec4598ec481c705a402880c901c6009422e84510c9e0aec0738275029e04f430181f300a204343bf85fd0716384c2a68e3d099e1b52086c1b1199e17fa073c2bb02f209c40f980e71c26138c81740e782f20c145c2806681c7009402880c901c60a0422e82bb03e609f41ca851b0b3e085425f821b1b9a05848218029021a3daa03ac0250c9e01d2071c05101920094071845d02922b2477c82b481c701440648025057a0aec13a814f04fa090c28d8523042a05dc25f88b300f103262a9831680eb0af415a804d05c901c62fb829e80c7017c08940499592013423d402b857a0ad434c81431a0a0972012c0530ab6012403880c900c626a401585fb004a05ec156828f00ea3d4415782990572066c0ad407584ea0a840f283410246275a015c0530ab6018c4d48017009203242fe8e1b01ee00ac6d183431d3e3a8407588cb1b5a05fa012c0630ab626a40248071019207bc2fd802503be038c18185cf00ea078a012c017004a40b480983a51202088470e81b50d79009610480671c420ab4147837f076e0fec20c82e106de0a1c24d80248093018c0648049026207c403189a9019201c402480e70bf6079413a83d704c104c6156837c81cf014c0648063135207c400b85fd1c3603dc22887e100a6156c054cda30429012603180c900e226a40f8813101520124073817109c105ee2ec82231bc504c606481df00a6018c03889a9026217ec09b824503c504de181822f04c2191c13a82a30c4a003436d85c9099904c60ef80670bfa177c1248d950311039e15c81e704ee363c19082c6815326a4122890080e3018c06489a903e2094412a824700e23b5422d845d08a2179c05482ad1202166a054c0a903be0df2054c0a9029a04dc0eb861101cd01c603189a9048e032403880e312020ab41bf40e383be07fa038c0631352019c06480e300e2027c253883b06c60d5a038c0e300c6019c064813100e20d8c1ab84a3066104c6064806300a626a412a85fd02620c7436580a48263018c4d4825100ce03240f6818d128a181a071c0c90152156c03189a904aa094402981ef013e2b2410a84a7092e34542fe8c3b08ae17bc16c840910c9032603189a902f6038c09880c90356079c04d8169035d032606481b0835726a4228805303e206ac0b481b3838613820d5c1ef1c6e005c0c2ce29014613da098c063135205ec071845108ba116c029855b03e207bc2fe82530b0200ac4ea85e71b4605f400b826909ee065409881db059206fc46e838b117638f2098ce29039618ba071c13100c626a41188063135205ec0c281310ab6014c0f782151b460b9c0448063135207c42fe8fc704a6038c26080ea830b04c40bd80630ab6014c4d481f103de0abc1518457046208546d185fd13aa038c7e38017100213da098c55b00a6018c4d481f103de04c415782a3030a085462a900d0142176c07181af10020b520c2c17b0262115c0298063135207c40f784cb1c6e005c27b81af01360614064413180c605ec09889a900a6156c0f781ab042a05a42f78e3702fe055c07582a1115e06b40d78e2904aa3a146418645069106ae03189a902f604c402981f103da028407b8c55201a2c4414385db035e063c3ff8161175e06ac6418d170bcd06ae03189a904ea171c08980bb005d05fe0988467087a055a0bdc0631352156c0298ac9014203dc2fe8d0d035d032603189a904a2078a031c0631f2217dc2ad8053159207c40e240a983ca0df203ac2a3001901a624a820880c705ec10080530ab607bc03a81b303be0a6c10a8063020e040c0bf80290356368a031c05304020a6c0bd81b303be090c03a80eb03e202a4031843f036e032414681f10e560b4a031c05303e205ec100829b015206cc0ef824300ea03ac0f784e100c6028c03482d30546054471a42d385a625e2031c05302f607c4100829b015201d4075806312820b741c080d685bb07c410081b300ea03ac151815105a637cc7fb85d0853701d40f3817b0366077c075820105360b741518e3503b2183c16985d085bb080403a81b302f6077c14d81e701d60b7406b429b80a607c40f78107020600a40d581c4836701d4031820103c60a8c14681b305350b7602981f109c202a40e4429b80a6156c0f8829b03ce085484e832905ba27f41e3429b83fe) (ReplayFast.packedGroup 6 0x1592043c049021a00fc03085b30cbe021c08d843b0806042408581050b36027407e8437004a0bec0f4856900121944308807a810f00fc024810d01c2021c04f8187004a3c0417d4087821a01241218087004a11ac1448004810f043402480e1007e162c682878c807f0124086812301fe04d408d803f01c23bdc0a582750c3a090a01fc0ff026a046c049809d010e0434024812304ea090c01f846b11260a2400385a50b6216cc1498f0f196e184c1d4812f016a019c1b086090bc6367407140b58a6202d43b882f305f20f1c6cf8028825f1bfc0a9849b006900fe07f8093013a04340248275032e072409185d1052604bc01f84e0825f08d41214123804a112a07fc0ff030e01240128275048610dc26f872b00f103fe02480ff021a09d409180250382090c097813f0102141c619413f848600341b685cb089230ca098c271041104be2d8824300ae30cc1b6412388d603c415182430e560db208bc569000903fe024810d01fe03840c38025022b0c6c07940e1991622ec2b486d5000a0384235410f870a0e0c11b837c81ff012413a824302363b9c0f0802506d9012602480ff0a3d0126086810f0aca043408780491ace00146dd85910236162c08282788093043423582bd0bce320c4f084850091043e00385a9001a152415280d4821b03ac087810d03c5043e09f8014821b03ac0a0801481ff027c00a40fd813a0832078c4eb08c9039e32f85e900520be4733886481c717fc051406180c211aa070c02505750326798804301ad03162b4825502ed030e3608fc701ad02b613782088113235446b85cd11b501d620581090915018601282bc80af130c0d381568007000c772863680a3321c026c15f1875012604f80d6802736a4104400f802607f40e181f7004a012403a8243001e018402681af04be13e402b817304160224682835d01fe17042708d5706d221fa026c1fd03ee01340d181af04be087c02881fd038617f468684e1041602242628d0518762e5407f85c110fd013602681fd03ee124c1d881af02e6082c0448c3b04ca03fc2e0834d0cd6189c23a406183ee06c2026c1c30099015e26585fc809b20ec27c8f4710ad003e026804903ca003c00981fd0159013600981f703fa01d4121802504be012400780c3009a0eb4104404d802607dc0fe80750486009412f8049001e030c0f283a9018a018410f86a303863ea4301805700463724026862480c30ed41d88060818b070c1d486fb03a5030e1d4821903ca124c41d873b19ea139c35586b50d5e045c334863f0d9203240628d5d0186015c85140c9825e39f41dd819101fa032c104832505760b3c7d440c599fa0172056c303001a172407a400f8026003c25f81b2814b0154478400f8026116c02481f71cd6029422d8e6b0aa6009400780670a4e2c442da400f88b639ac03a8243001e004c056855303fa07dc01285b50b22097c19b8da905ae35d2007c013015a116c2a980490386009407080c5001e004408880c90b69038671481fd021a116c0b940c98b22411a056c45b04fe0122044c45b08ba0aea03ac04900ea009400981f703fa18e203ac22f02f10126044801303ee07f4024802500ea03341214089802607f42fe80750026079c01285571a1a02246a880ad001e004411482250a4614947bf85f9057618cc13e4089999e01d600981f7004a07f413a82628093004c012815103fa07dc03b4013804a004c03a814702a2193c0244075811201d410a854d053e17f203ac05100ea004c052c1af03c9022604483f10501022614080c900ea004c012845d08a20aec0f984bf03ca38a404480a501c20614684801681c338a400c8395026102961c58dce811312fc71480c103960b4203ac0131c52079401280470352032419380a30aae0a7c5be8ac9097e0aec228807501821c6c02f81cb12823a141c8818480eb011c012801303ca06a40518557159211440648b7d05760a7c03a8e290112086a051c115067e019a044c4bf03520c9c02381790112092c39b80a3071612fc48f8941003e057400b401381c2009400980a501920ad415d814908ba03c2052c013004a003c02680470576162c2a9845b050209d41218f7f0af608a40bb8ec48027004c13881f301c2038c01280a5001e011c08780e708a2193c1f983f1024609d410d811102c205c43398581028505c6033901303b905863c481608247090c0bc857b04ee048c03381150bf2176c30c88bb0716184a091c33f0bf60c0a073c0a5008e013400780250502012413a82430af6039c19682170a3208a476240e78502009407180a5009a0124781801307ea048c25f82751c7a17140bb80e682470e240914049857a154c024410f804a043c0b8813d0216193c78141719e8a004a091c19f00ce17dc19e410f8026086c054cda908fe3d12052c01303e603840718025014a00a40548f45020e043c10d40a9804a038c091817b00cd029605280a905ea019c091c1ad056502a60ee806700e20cf2052ccfd07123a12009c0e101c600940548013098a09f41ca851b0b3e2b2410a864f213a019c05281230c2606d419940a58026006c052814e82473d6415940a98152011c00780e101c600940b88123050211441f983f104fa0e540bc85290b3e05fc2fc83370c260d2c4b6417f8f12019c48b89da824709d4121827d0a36148c0bb812282e3))) (q (q (ReplayFast.packedGroup 6 0x1cda002c0db0bf9000e0fc8b250c920af2000c0370002001413b81e7003600cc01f81f90056116c320809b0006166c32186a8800700cc00281e7000200dc00d8277007e07e4015845b08be1904117844700523df4057803512e2005c18683a300060e6a01ac4c90a2a00d42b0402983e6180c1378005010a02443fb8029098a114a019c01b000200140f382430af608740a7866e80370004002827703ce124c01d82430af600cc007821d027a053c146835b06220b1400d862c8077001401d803f829e014a01dc1e3006f00dc002800f02a20534000852d03cd00de002814d002900d62a382b68037183c1bb854a8003001413b800103ce001c08b80350036001c27e8c3b0b82140200dc1170a92053c13a82a3048606ec27e8c3b0b820202000c035006e09d41218005029e054400d85fb01460004659810e806f006c0028035001e03ac70f82770bce2ccc01b85fb0676184c1c4803e806f006c03385fb08c60afc18f83a6803700dc01d804f206201f40028035001e09dc0f385810bf602ac00d82c68077001413b803501d600dc01d85e71666013c2a781ef03ce08040bb856d0ad6001400780eb0bce00fc1378da90b36059c0148083024204ec035403f818e11a201dc54f000a00d40f382750002399c0bb4037806a03ac15e80370bf600d4002814f02a2003c6ce90be806f00d407582bd04ea090c002814f02a2003c6cb803720ee0db201bc1211d7d00d62bb800504ee079c2498033800e16a42eb86c30d3e13f461d84010b8211c2002c03f006e015c019803b000e00142a482b10aee169401b803f021a175c361869f09fa00d413a80e1052605dc2b68c3b0b82304c36b4035854a1652002c037007e015c01d8037006600fc02382751ace00540028135049600d2023c2430af60f0201dc03f006600dc01d8047048615ec02b83c0808f08fc13a403b806600ec13a8257002900ee086846b0a9a0bac019803f02ee15b4086851f02460db41214037806600fc08680370076095c17f85490a9a11aa01dc10d1be600dc019803f0a92014c17f4037806e071c01b8033007e052c2694037821a37cc01f8033006e00ec13a82430af604d47f88ef70526178201dc033026a3fc408682db1be500de01d80470aa600dc019843b00ea01246b5827504863bd40664049821a05540198d8509be0124029c01504e9012612184d70199011e0868df2807704346f9803302723fc421d80750aa635ac012827504863bd403c4037802a0092019c10d0076197c019803702b2056c0838103008e00a426281b51b7e0aac197816f004900de086803b0066001c01f80370786027c0e680530b520122029c0470c1a016201bc10d007600cc01f805300ee00dc012858b0ca2051468080190b5d01de30181b9006e016603085b31aaa12fc10a4053821a00cc01f8011008e014c1f9814501ae0af42c582a500ed00ce086846b007e00cc2c580870b66224c03d803b011200440c18059073a01da02cc58b0022060c30980d71bf20244847831300b10226086865f08d600fc019858b010e224c03d86130076022422189af01c2341402c408980f6043401f846b0066162c043803b19fa33ec099807680f7043401d803f00660f0c235858b010e03c4449823880670434078846b0aaa00cc086803b013e183c2b28255125d012613382088067043403d846b16f600ec32f8033008a01240ec407b9b72358a024c05f0266040c7448028806700ec005810d112611ac06b80150216184c00280e10fce0174019403b821a00fc01d804900f6035c044807780c216cc3018e3d011e13c403b8d6305320e6203bc58b00ee0c4c36a82fd1f31023e301865f00c216cc71e8457004a162c03b80090daa384c2fd84ce81131944012826a80f7043402480610b6600ec01f807b0b1600944498613018a12f203dc10d007e00ec02480610b662dec04481590886017c0608e3d1dde171403d808f0b3502260ef809b0352090c051857b0bf60872024c03b021a00fc01bc049010e162c2aa8dbb006e184a043c5971a260d1c25e403b821a00fc307803b010e00542b2812d169e08ec2c540878612015e2538497187500ee307860d00ae00ec2b2810d0b16009407885fb0186021c7058118810f04342c5802501e2030c6b1806101ae3fec022825501cd00ee086806116f6021c2fd80a30076035c0ac81a903bd00ee05180c90182347408c838901860ce401d4087821a01845bd865f007e021c43280890ae60162044c10d007e15d47a38ee301ae05640ef85fd09c2023c14f80f0810f130c27084c30a4a030c5604057821a0184307860d0cbe3fc46c2840910ca015c5bd8d1d07123ea426787330bf6016202bc10d00c2197c6c2840910ca137c7f881050212162c0128d63123e015c0ad81df0aca17ec2678259035d015e0228241005202e41e383010cf101262f3844d00c100fe01f8049021a01842d9865f00ae13b43a9816509c1015e0868049007e01840498457004a0bec04385b30b62184c04e8057011102761c589708127024c07b810d1126021c309810d007e0124030865f012616c42d980f1010e224c06185fb1b3a0a24298815f016a0274497809f81ae073c0ad409d8b360f1c04f809d035e0bcc3ff40b58512197c1e1859b0ce6027407e821101ad027e2cd8119013a035a049c087007e) (ReplayFast.packedGroup 6 0xdc3078022803f007c0064019800613cc3a882a908c9003e000800d095612742568003088e014400780270032000c012829908d50066000800d095615a40078d170806009c05681f3000600ac0188019014607a4021820c8057000425584030006046c088805f005600ee07b81788057000c000885909c1009e0078001001a12ac148801f0ad2345c20180108033003c000800d0956000c00c8284803f0004255849d095a000c026401980d200c40b180a2801f003400180190616007c00789650259007e00c830b000212ac001846b03da3b1c00a40198032003c06a40198002007c00c80270569006613d82530031007e0008b79002a04ac05d400d80060034184800f84060002006c00f00360a8400482910552000c18c837f07261124006858d0a82007c227826d068a1c9c1d0401f801e07d400d82a10012019c00f88af000611241c9837f05220c642fd86c11f8e03e4289823d0582090c12683a08013000c004400f801e006e0018308801f000c091800f001317ec004400f801e019c2fd8327007e16c4000881502f1003e0018061000211ac01282bb02f204c42a68d531c6a00ec07b8581007a019c1a78009881e0dfa001c001008e090c015804f0436000c0c5801a8007000402382430056013c10d800f0006012c26f872b12f1000e0298001009e086c00480030056117c0f580e503aa375c04b404f8012000c0008047048600ac076820b00e60de405382330d81012631e8034805700ac023c053001e011c6cb83271b3a17bc1f780490012000c072800102fa037c0ca87f31c52013c03f821a80a70024001800f008e365c25f804901da19840048017118d011e0238006809f03dc0b6804a8093001c0078445008f13f42818358801f000c007402986e200a2018c031041101161b8805c807f3d24104400b8016082201ec673041100ee2d1820880730dc47a640378c060822019c1b90411008e1cc8208803f0bd4104401b80020de4039819d002308cc2704009800600242d98001003600cc0bc8011040a0aea008c0110182000c0048001001e16cc0088023003e2a347e38da9022100ce2d982bd040a153c121857b0439008e23f8c8a803700241058c8b0006004400485b30002006c00fc51b1e5e179c10382ba8037082c00880011b523bc2008c023000600242d9803305760af40078d691c3e146c0008e2903b205e4307801b1b52387448f827d0022007c15387f51d9e063c1914023800600242d98033057a00040bc822f001e0aec01b855d1ad2146c2fa83ef00ce036440787ff03a209f401c821b004500e6019806701b2000c00780090b662a346b48e1f0a3a10ec5a28f9b13da0e141cb860f02d60b342cc4037800216140bc403380060024102800102f200040048003006616cc0078a8d043618bc0ea84e08067000c00482050486153c105857b043a00040018207001100ae0bc800080130024105802a80130024001803b0736078c01b80b101660b2c18a828d00060024019847d000200e4088805f00ca078c0bc896d1e8e06c475f81608077086c0004039815e00de00080330012000c00784470a5e0e6c01c80dd0c6e19540f1800f0a5e05e411781fb090e0dec1228251026d00ce01b802b000200cc10580090006003c01d837b0c8100ee0048037000200ec07d86248077124c001800f000200ac00480a905ae017401a86c90c7a00dc0198179045e082c2238127024a00f401d82ca807b169414985d7082e15e406782e9165d00ee015847d0006003c54684e0806f00ac0048001006605e4125806d09260b5c054805d006a18f40938385059a03d201ac0070d0e13f41e7883a806700240f1402b80120e6c001800f0a5e0004223821b03c605e411780f7163a0c0c2438539051a0d7c05983148047000c0078001088e3bc41b38a49163a2952004c0090046006e0008e29003613d401e401b8002086c7148003001e006c2778d69039a13842d8861302ca171a00dc001043638a40f281d90c1e0f1401a801b064e00aa00dc001006600040f28e2903b2000c00780f7035e012c351801b09be05b474d825e806b00040f2821b0006003c0f9802b006603dc02584df02da3a6c12f828d04c100ce0bc862e8057000c00081d50316028478684e102f215d426188650529008e00480011c52008c307860d039a3ed2014c20912da195c033833905be00a420d83ce805320ec75183750d55008e0008e2914ce076427a8fad0c2500261b4800908fa11fc6ab400986d20004001800f043600a43018023001100a6000821b003a0da4001800f0056002401480331b660d4a004c001003a044c004816d1aad007600e83728057000410d8e2903960da401580338c260a7438b402b80ba000c007860b001200a41e684528053000c0078e4080130004089806302da0a2c02584eb001211a200dc60f078a0f0c848801b09be067422983d7005200ac272855f0b92271416089f88057282450385c9141500a600080290056047453b8a790b9229d2015c97512e617244bb40298006003c00084470052142c01585c9001900ae4d5811d153500a6059835f0a7e14e460a82c319e1006e001800f0096138400d854f034e3caa00dc1a70bf61aca00cc0d305c5000e0008203002a000c02281ef0002000c5a781e31c52001407784550256006411981850c1a)) (q (ReplayFast.packedGroup 5 0x540d7400b800e0004002800b1de2007426d800d0012000c2fe81b1039e071c3098d57002e155c141400b8002003405d8010800f00340054005801a002c0018001014212ac1a88095001a001c00280090bfa004c0078e1d002e11ac07883d70032080412d80390006192a00cc007000a0024001806716ae15941bf844f02460c3c1c94017800a000c0008025069e0bb2007c0070006224c0388016801b001c00280090006000400f860f001a048c0bc800f014202542fe84ab06a200640d4832701a2019c24785f100e21e0c0788abd01e5006600281ad03a605a400c400f803e183c001800d000205e400483430682079404c84ad070e015405285fd107606841ab85c30b8a1dc40c983ff13590036000800d003e090c15c801b01163bd4007401b8012000c0de8000801f003412180050006001c03085b1001e15bc20185c6801f0014004800f004a1e32006c0070cbe000c00280610c16007c000801b070e12ac08d8403011a0264007800d1b91007e011801f0006000401081af0685008601180070012000c0104023800e00140048003004a048c016401f800e0024001801f00430a1c08a401f803e00240018014803f00242fe4011800e000c0178000801b00142d98021017e1e0c2618d54800f0034003801a801b00240018001095612b41c3840302360a1c37f88c28017000c00083430682057c1c34007800e0d540048001000600341a185fd0022002c0d4801582d2071a005c0050522000c000800d09560d44005817906860a840658e3701a206bc457806700da0bc40948045009100460018001023e003600081790006111c006849d095a0e1c37f8051080600440f280030236001407680090c1e0a1c4788b308023002400180a1086d003600181ff000205e400280ed0012000c0f280a1030e0c6c21b81c108b2137c0b683270ea60612002c0010406000c00480e9000a000c000800908c200b4020823306120874288860b0019003e0048003041d003605e80ee800b0014004c00d0022005400f81990006008c1c6837f00020c240078393047a0024121824d0742016c64980670aee0d442fd87f509a224040c08045042a00a401a82c1052d008e00080110006111c256849d09560e1c02880f702363b9c121817902e9007e00880030002007c12180230e7601bc147836500ce17ec07c84ad1075008e00f82430022000c011830906fe0e34007823d0725008e0008243095a07941b58356803f000c000834301ed004600f8023034a0042011c01f0002000c05b401f860e0002007c00300022d44129827b0245003600f800f00460004019800d095638a401d81e28047) (ReplayFast.packedGroup 1 0x808227190e00240018001001a00140bc8564800b00340048003000a001c005815f0bfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25621 : (runProg 6 (evenMask 217) (s25621,get4 s25621 0) p25621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h46 h56 h64 h75 h78 h87 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s25621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5588 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R Z6961 u92 92),Z920,Z920⟩,⟨(R u43 Z1789 43),(R Z7526 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z167,(R Z6170 u16 16),Z167,Z167⟩,⟨Z1101,(R Z7112 u24 24),Z1101,Z1101⟩,⟨Z2034,(R Z7673 u24 24),Z2034,Z2034⟩,Z3614⟩,⟨⟨(R u23 Z320 23),Z6630,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1299,(R (R Z7298 u16 16) u30 30),Z1299,Z1299⟩,(R u46 (R u45 Z2334 45) 46),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨Z499,(R Z6823 u24 24),Z499,Z499⟩,⟨Z1496,(R Z7385 u16 16),Z1496,Z1496⟩,(R u124 Z2663 124),(R Z5080 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5712 u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z6982 u92 92),Z971,Z971⟩,⟨Z1867,(R Z7573 u24 24),Z1867,Z1867⟩,Z3326⟩,⟨⟨Z187,(R Z6270 u16 16),Z187,Z187⟩,⟨Z1133,Z7164,Z1133,Z1133⟩,⟨(R u56 Z2063 56),Z7708,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3684⟩,⟨⟨Z360,Z6734,Z360,Z360⟩,⟨Z1327,(R Z7316 u16 16),Z1327,Z1327⟩,(R u113 Z2510 113),(R Z4861 u96 96)⟩,⟨⟨(R Z586 u16 16),(R Z6853 u30 30),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z7421,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u113 Z2726 113),(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5797 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z7024,Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R Z7600 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3412⟩,⟨⟨(R u65 Z232 65),(R Z6414 u30 30),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1160 23),(R Z7192 u92 92),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7764 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3823⟩,⟨⟨Z391,(R Z6772 u16 16),Z391,Z391⟩,⟨Z1360,(R (R Z7336 u16 16) u24 24),Z1360,Z1360⟩,(R u49 Z2529 49),(R (R Z4919 u78 78) u126 126)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z6893,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨(R u127 Z1611 127),Z7442,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u56 (R u23 Z2797 23) 56),(R (R Z5167 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u92 92),Z7071,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1988,(R (R Z7648 u24 24) u92 92),Z1988,Z1988⟩,Z3505⟩,⟨⟨Z276,Z6506,Z276,Z276⟩,⟨Z1255,(R (R Z7248 u30 30) u92 92),Z1255,Z1255⟩,⟨(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),(R Z7788 u30 30),(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123)⟩,Z3875⟩,⟨⟨(R u65 Z437 65),(R Z6796 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,(R (R Z7356 u16 16) u92 92),Z1424,Z1424⟩,(R u49 Z2579 49),(R (R Z5019 u96 96) u126 126)⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z6928 u16 16),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1754,Z7484,Z1754,Z1754⟩,(R Z2942 u123 123),Z5277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5612 u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z6967,Z926,Z926⟩,⟨(R u107 Z1827 107),(R Z7531 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨Z175,(R Z6194 u92 92),Z175,Z175⟩,⟨(R (R Z1117 u24 24) u30 30),Z7126,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R Z2043 u111 111),(R Z7679 u24 24),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3618⟩,⟨⟨Z333,(R Z6715 u16 16),Z333,Z333⟩,⟨Z1305,(R Z7302 u16 16),Z1305,Z1305⟩,(R u46 (R u45 Z2338 45) 46),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R Z506 u78 78),Z6833,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1503,(R Z7393 u16 16),Z1503,Z1503⟩,(R u124 Z2674 124),(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5754 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),(R Z6993 u92 92),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,Z7580,Z1875,Z1875⟩,Z3351⟩,⟨⟨Z191,(R Z6286 u16 16),Z191,Z191⟩,⟨Z1137,(R Z7175 u16 16),Z1137,Z1137⟩,⟨Z2067,Z7730,Z2067,Z2067⟩,Z3756⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6743,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1341,(R (R Z7322 u16 16) u92 92),Z1341,Z1341⟩,(R u113 Z2515 113),(R Z4884 u112 112)⟩,⟨⟨Z602,Z6863,Z602,Z602⟩,⟨Z1572,(R Z7429 u24 24),Z1572,Z1572⟩,(R u56 Z2749 56),(R (R Z5146 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5830 u112 112) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R Z7053 u16 16),Z1019,Z1019⟩,⟨Z1955,Z7610,Z1955,Z1955⟩,Z3452⟩,⟨⟨Z244,Z6430,Z244,Z244⟩,⟨(R u23 Z1165 23),(R Z7206 u30 30),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2175,(R Z7772 u30 30),Z2175,Z2175⟩,Z3829⟩,⟨⟨Z395,(R Z6777 u16 16),Z395,Z395⟩,⟨Z1383,(R (R Z7340 u16 16) u24 24),Z1383,Z1383⟩,(R u113 Z2549 113),(R Z4942 u96 96)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z6901 u16 16),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z7448 u92 92),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,(R u56 Z2841 56),(R (R Z5176 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6038 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1045 23),(R Z7086 u30 30),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R Z1994 u110 110),(R (R Z7653 u24 24) u30 30),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z3536⟩,⟨⟨Z286,(R (R Z6534 u30 30) u92 92),Z286,Z286⟩,⟨Z1276,(R Z7257 u30 30),Z1276,Z1276⟩,⟨(R u43 Z2251 43),Z7797,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z4146 u78 78)⟩,⟨⟨Z459,Z6803,Z459,Z459⟩,⟨Z1434,(R (R Z7362 u16 16) u30 30),Z1434,Z1434⟩,(R u113 Z2602 113),(R (R Z5049 u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6936 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,(R Z7492 u30 30),Z1769,Z1769⟩,(R Z2970 u60 60),(R Z5353 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5664 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,(R (R Z6972 u24 24) u92 92),Z931,Z931⟩,⟨Z1837,(R Z7535 u30 30),Z1837,Z1837⟩,(R u127 Z3252 127)⟩,⟨⟨Z179,Z6218,Z179,Z179⟩,⟨Z1124,(R Z7138 u30 30),Z1124,Z1124⟩,⟨(R Z2048 u111 111),(R Z7693 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3633⟩,⟨⟨(R Z347 u87 87),(R Z6721 u92 92),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1310,(R Z7307 u16 16),Z1310,Z1310⟩,(R u49 Z2492 49),(R Z4762 u78 78)⟩,⟨⟨(R Z511 u78 78),(R Z6843 u92 92),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1510,(R Z7402 u30 30),Z1510,Z1510⟩,(R u113 Z2708 113),(R (R Z5117 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5763 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R Z6999 u92 92),Z991,Z991⟩,⟨(R Z1884 u108 108),(R Z7590 u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z3359⟩,⟨⟨(R u1 Z195 1),(R Z6314 u30 30),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1141,(R (R Z7179 u16 16) u30 30),Z1141,Z1141⟩,⟨Z2079,(R (R Z7737 u30 30) u92 92),Z2079,Z2079⟩,Z3762⟩,⟨⟨Z383,Z6758,Z383,Z383⟩,⟨Z1351,(R Z7326 u16 16),Z1351,Z1351⟩,(R u113 Z2521 113),(R Z4909 u78 78)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z6871,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨(R u23 Z1577 23),(R Z7434 u92 92),(R u23 Z1577 23),(R u23 Z1577 23)⟩,Z2770,(R (R Z5151 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5966 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R (R Z7058 u16 16) u92 92),Z1027,Z1027⟩,⟨Z1970,Z7627,Z1970,Z1970⟩,Z3488⟩,⟨⟨Z263,(R (R Z6454 u24 24) u92 92),Z263,Z263⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z7227 u24 24),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R (R Z2204 u108 108) u110 110),(R Z7777 u30 30),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z3843⟩,⟨⟨Z399,(R Z6783 u92 92),Z399,Z399⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z7346 u16 16),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R u113 Z2553 113),(R Z4989 u126 126)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z6919 u16 16),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7453 u30 30),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z5203 u112 112)⟩⟩,⟨⟨⟨Z159,(R Z6062 u92 92),Z159,Z159⟩,⟨Z1077,(R Z7098 u30 30),Z1077,Z1077⟩,⟨(R (R Z2017 u37 37) u47 47),(R (R Z7657 u24 24) u30 30),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,Z3555⟩,⟨⟨(R Z295 u78 78),(R Z6562 u92 92),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1283,(R Z7263 u30 30),Z1283,Z1283⟩,⟨(R u109 Z2325 109),Z7843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z475,Z6812,Z475,Z475⟩,⟨Z1466,(R (R Z7366 u16 16) u30 30),Z1466,Z1466⟩,(R u113 Z2614 113),(R Z5065 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6947 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z7507 u24 24),Z1775,Z1775⟩,(R u124 Z2976 124),Z5384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5670 u96 96) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z6977 u24 24),Z936,Z936⟩,⟨Z1856,Z7561,Z1856,Z1856⟩,Z3319⟩,⟨⟨Z183,(R (R Z6246 u16 16) u24 24),Z183,Z183⟩,⟨Z1128,(R Z7142 u30 30),Z1128,Z1128⟩,⟨Z2056,(R Z7700 u30 30),Z2056,Z2056⟩,Z3641⟩,⟨⟨(R Z352 u87 87),Z6726,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1317,(R (R Z7311 u16 16) u30 30),Z1317,Z1317⟩,(R u113 Z2506 113),(R Z4774 u96 96)⟩,⟨⟨Z565,(R Z6849 u30 30),Z565,Z565⟩,⟨Z1516,(R Z7411 u24 24),Z1516,Z1516⟩,(R u113 Z2718 113),(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5774 u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R Z7004 u30 30),Z998,Z998⟩,⟨(R Z1889 u108 108),(R Z7595 u92 92),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z3378⟩,⟨⟨(R u65 Z225 65),(R Z6366 u30 30),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1145,(R Z7184 u16 16),Z1145,Z1145⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z7746 u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3794⟩,⟨⟨Z387,(R (R Z6767 u16 16) u24 24),Z387,Z387⟩,⟨(R Z1355 u92 92),(R (R Z7332 u16 16) u24 24),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2525 49),(R Z4913 u78 78)⟩,⟨⟨(R u109 Z660 109),Z6887,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z7438,Z1584,Z1584⟩,(R Z2783 u120 120),(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5982 u24 24),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u92 92),(R Z7064 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1976,(R (R (R Z7643 u24 24) u30 30) u92 92),Z1976,Z1976⟩,Z3495⟩,⟨⟨Z270,(R Z6478 u24 24),Z270,Z270⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z7238 u92 92),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2214 43),(R Z7783 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3861⟩,⟨⟨Z403,Z6788,Z403,Z403⟩,⟨Z1415,(R Z7351 u16 16),Z1415,Z1415⟩,(R u113 Z2557 113),(R Z4997 u112 112)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z6923 u16 16) u30 30),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7457 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2902 49),(R Z5269 u96 96)⟩⟩,⟨⟨⟨Z163,Z6086,Z163,Z163⟩,⟨(R Z1091 u87 87),Z7104,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2026,(R Z7663 u24 24),Z2026,Z2026⟩,Z3582⟩,⟨⟨(R Z299 u78 78),(R Z6582 u30 30),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1290,(R Z7294 u16 16),Z1290,Z1290⟩,(R u46 (R u45 Z2330 45) 46),Z4448⟩,⟨⟨Z485,(R (R Z6819 u24 24) u92 92),Z485,Z485⟩,⟨(R (R (R Z1490 u13 13) u30 30) u61 61),(R Z7377 u16 16),(R (R (R Z1490 u13 13) u30 30) u61 61),(R (R (R Z1490 u13 13) u30 30) u61 61)⟩,(R u56 Z2640 56),(R (R Z5071 u78 78) u126 126)⟩,⟨⟨Z904,Z6955,Z904,Z904⟩,⟨Z1779,Z7520,Z1779,Z1779⟩,(R Z2997 u126 126),(R (R Z5468 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5590,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,(R Z6962 u30 30),Z921,Z921⟩,⟨(R u107 Z1815 107),(R Z7527 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z172,Z6174,Z172,Z172⟩,⟨Z1102,(R Z7113 u24 24),Z1102,Z1102⟩,⟨Z2035,(R Z7674 u24 24),Z2035,Z2035⟩,Z3615⟩,⟨⟨Z328,Z6638,Z328,Z328⟩,⟨Z1301,(R Z7299 u16 16),Z1301,Z1301⟩,(R u46 (R u45 Z2335 45) 46),(R Z4741 u96 96)⟩,⟨⟨Z500,(R Z6824 u24 24),Z500,Z500⟩,⟨Z1497,(R Z7386 u16 16),Z1497,Z1497⟩,(R u124 Z2668 124),(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5738 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z6984,Z982,Z982⟩,⟨Z1869,(R Z7574 u24 24),Z1869,Z1869⟩,Z3327⟩,⟨⟨Z188,(R Z6274 u16 16),Z188,Z188⟩,⟨Z1134,Z7167,Z1134,Z1134⟩,⟨Z2064,Z7710,Z2064,Z2064⟩,Z3686⟩,⟨⟨Z366,Z6735,Z366,Z366⟩,⟨Z1338,(R Z7318 u16 16),Z1338,Z1338⟩,(R u113 Z2511 113),(R (R Z4863 u96 96) u112 112)⟩,⟨⟨(R Z588 u16 16),Z6856,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z7423 u24 24),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,Z2731,(R (R Z5136 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5809 u112 112) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z7027,Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R Z7601 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3417⟩,⟨⟨(R u65 Z233 65),Z6418,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1161 23),(R Z7193 u30 30),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7769 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3826⟩,⟨⟨Z392,(R Z6773 u16 16),Z392,Z392⟩,⟨Z1361,(R (R Z7337 u16 16) u24 24),Z1361,Z1361⟩,(R u49 Z2530 49),Z4926⟩,⟨⟨Z724,Z6896,Z724,Z724⟩,⟨(R u127 Z1614 127),(R (R Z7444 u30 30) u92 92),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u127 Z2827 127),(R (R Z5170 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6018,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u92 92),(R Z7073 u30 30),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1990 u110 110),(R (R Z7649 u24 24) u92 92),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z3517⟩,⟨⟨Z277,Z6514,Z277,Z277⟩,⟨Z1257,(R Z7251 u92 92),Z1257,Z1257⟩,⟨(R u43 Z2243 43),(R Z7789 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3881⟩,⟨⟨(R u65 Z440 65),(R Z6797 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R (R Z7357 u16 16) u92 92),Z1425,Z1425⟩,(R u49 Z2588 49),Z5021⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z6930 u16 16),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1755,Z7486,Z1755,Z1755⟩,Z2946,(R Z5287 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5638 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,Z6968,Z927,Z927⟩,⟨(R u107 Z1828 107),(R Z7532 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z176,(R Z6198 u30 30),Z176,Z176⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z7129 u92 92),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R Z2044 u111 111),(R Z7682 u24 24),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3619⟩,⟨⟨Z335,Z6717,Z335,Z335⟩,⟨Z1306,(R Z7303 u16 16),Z1306,Z1306⟩,(R u46 (R u45 Z2339 45) 46),(R Z4759 u78 78)⟩,⟨⟨(R Z507 u78 78),Z6837,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,(R Z7399 u24 24),Z1506,Z1506⟩,(R Z2677 u120 120),(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5755 u96 96),Z35,Z35⟩,⟨Z986,(R Z6994 u92 92),Z986,Z986⟩,⟨Z1876,Z7586,Z1876,Z1876⟩,Z3352⟩,⟨⟨Z192,Z6298,Z192,Z192⟩,⟨Z1138,(R (R Z7176 u16 16) u24 24),Z1138,Z1138⟩,⟨(R u56 Z2068 56),(R (R Z7733 u30 30) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3758⟩,⟨⟨Z380,Z6744,Z380,Z380⟩,⟨Z1342,(R (R Z7323 u16 16) u30 30),Z1342,Z1342⟩,(R u113 Z2517 113),(R Z4892 u126 126)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z6864,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,⟨Z1573,(R Z7430 u24 24),Z1573,Z1573⟩,(R u56 Z2750 56),(R (R Z5148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5845 u112 112) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z7054 u16 16),Z1021,Z1021⟩,⟨Z1956,Z7620,Z1956,Z1956⟩,Z3460⟩,⟨⟨Z247,Z6434,Z247,Z247⟩,⟨(R u23 Z1166 23),Z7211,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2201,(R Z7773 u30 30),Z2201,Z2201⟩,Z3830⟩,⟨⟨Z396,Z6779,Z396,Z396⟩,⟨Z1397,(R (R Z7341 u16 16) u24 24),Z1397,Z1397⟩,(R u113 Z2550 113),Z4946⟩,⟨⟨Z752,(R Z6908 u30 30),Z752,Z752⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z7449 u92 92),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,(R u56 Z2843 56),(R (R Z5178 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z6050,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u23 Z1046 23),Z7090,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨(R Z1995 u110 110),(R (R Z7654 u24 24) u30 30),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z3542⟩,⟨⟨Z289,(R Z6542 u92 92),Z289,Z289⟩,⟨Z1278,(R Z7259 u30 30),Z1278,Z1278⟩,⟨(R u109 Z2322 109),Z7798,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z469,(R Z6806 u24 24),Z469,Z469⟩,⟨(R Z1435 u60 60),(R (R Z7363 u16 16) u30 30),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u113 Z2604 113),(R Z5057 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6937 u30 30),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R (R Z7502 u24 24) u92 92),Z1770,Z1770⟩,Z2971,(R Z5363 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5665 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R Z6973 u24 24) u30 30),Z932,Z932⟩,⟨Z1849,Z7554,Z1849,Z1849⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z180,(R Z6234 u16 16),Z180,Z180⟩,⟨Z1125,(R Z7139 u30 30),Z1125,Z1125⟩,⟨Z2049,(R Z7695 u92 92),Z2049,Z2049⟩,Z3635⟩,⟨⟨(R Z349 u87 87),(R Z6722 u30 30),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1311,(R (R Z7308 u16 16) u24 24),Z1311,Z1311⟩,(R u49 Z2493 49),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨(R u43 Z519 43),(R Z6844 u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1513,Z7406,Z1513,Z1513⟩,(R u113 Z2712 113),(R Z5120 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5766 u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R Z7001 u30 30),Z992,Z992⟩,⟨(R Z1885 u108 108),(R Z7591 u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z3372⟩,⟨⟨(R u1 Z200 1),Z6338,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z7181 u16 16),Z1142,Z1142⟩,⟨Z2082,(R (R Z7738 u30 30) u92 92),Z2082,Z2082⟩,Z3763⟩,⟨⟨Z384,(R Z6764 u16 16),Z384,Z384⟩,⟨Z1352,(R Z7327 u16 16),Z1352,Z1352⟩,Z2522,(R Z4910 u78 78)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z6872,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1578,(R Z7435 u30 30),Z1578,Z1578⟩,Z2779,(R (R (R Z5152 u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5970,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,(R (R Z7059 u16 16) u30 30),Z1028,Z1028⟩,⟨Z1972,(R (R Z7633 u24 24) u92 92),Z1972,Z1972⟩,Z3489⟩,⟨⟨Z267,(R (R Z6458 u24 24) u30 30),Z267,Z267⟩,⟨Z1239,(R (R Z7228 u24 24) u92 92),Z1239,Z1239⟩,⟨(R Z2205 u108 108),(R Z7778 u30 30),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3847⟩,⟨⟨Z400,(R Z6784 u30 30),Z400,Z400⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z7347 u16 16),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u113 Z2554 113),(R Z4992 u96 96)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R Z6920 u16 16) u24 24),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z7454 u30 30),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z5236⟩⟩,⟨⟨⟨Z160,(R Z6066 u30 30),Z160,Z160⟩,⟨Z1078,Z7101,Z1078,Z1078⟩,⟨(R (R Z2018 u37 37) u47 47),(R (R Z7658 u24 24) u30 30),(R (R Z2018 u37 37) u47 47),(R (R Z2018 u37 37) u47 47)⟩,Z3557⟩,⟨⟨Z296,(R Z6570 u30 30),Z296,Z296⟩,⟨Z1284,Z7281,Z1284,Z1284⟩,(R u109 Z2326 109),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨Z478,Z6813,Z478,Z478⟩,⟨Z1477,(R (R Z7367 u16 16) u30 30),Z1477,Z1477⟩,(R u113 Z2617 113),(R Z5066 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6949 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1776,(R Z7508 u24 24),Z1776,Z1776⟩,(R u124 Z2986 124),Z5391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z941 23),(R Z6978 u24 24),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1862,(R (R Z7568 u24 24) u92 92),Z1862,Z1862⟩,Z3320⟩,⟨⟨Z184,(R (R Z6258 u16 16) u30 30),Z184,Z184⟩,⟨Z1130,Z7153,Z1130,Z1130⟩,⟨(R u56 Z2057 56),(R Z7701 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3654⟩,⟨⟨Z353,Z6727,Z353,Z353⟩,⟨Z1321,(R Z7313 u16 16),Z1321,Z1321⟩,(R u113 Z2507 113),(R Z4789 u96 96)⟩,⟨⟨Z568,(R Z6850 u30 30),Z568,Z568⟩,⟨Z1517,Z7412,Z1517,Z1517⟩,(R u113 Z2719 113),(R (R Z5128 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z7005 u30 30),Z999,Z999⟩,⟨(R u109 Z1918 109),(R Z7597 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3380⟩,⟨⟨(R u65 Z226 65),(R Z6402 u24 24),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R Z7186 u16 16),Z1146,Z1146⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z7750 u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3799⟩,⟨⟨Z388,(R Z6768 u16 16),Z388,Z388⟩,⟨(R Z1356 u92 92),(R (R (R Z7333 u16 16) u24 24) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2526 49),(R Z4914 u78 78)⟩,⟨⟨(R u109 Z663 109),Z6888,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1586 23),Z7439,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R (R Z2784 u120 120) u126 126),(R (R Z5160 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u92 92),(R Z7065 u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1981,(R (R Z7644 u24 24) u92 92),Z1981,Z1981⟩,Z3496⟩,⟨⟨Z271,(R Z6482 u24 24),Z271,Z271⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z7239 u30 30),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2223 43),(R Z7784 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3866⟩,⟨⟨Z405,Z6790,Z405,Z405⟩,⟨Z1416,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1416,Z1416⟩,(R u113 Z2558 113),(R Z5013 u96 96)⟩,⟨⟨Z808,(R Z6925 u16 16),Z808,Z808⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7458 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2924 113),(R Z5271 u96 96)⟩⟩,⟨⟨⟨Z164,Z6094,Z164,Z164⟩,⟨Z1093,Z7105,Z1093,Z1093⟩,⟨Z2028,(R Z7667 u24 24),Z2028,Z2028⟩,Z3585⟩,⟨⟨Z300,(R Z6586 u30 30),Z300,Z300⟩,⟨Z1292,(R (R Z7295 u16 16) u24 24),Z1292,Z1292⟩,(R u46 (R u45 Z2331 45) 46),(R Z4450 u112 112)⟩,⟨⟨Z488,(R (R Z6820 u24 24) u30 30),Z488,Z488⟩,⟨Z1493,(R Z7378 u16 16),Z1493,Z1493⟩,(R u56 Z2647 56),(R Z5076 u78 78)⟩,⟨⟨Z906,Z6956,Z906,Z906⟩,⟨Z1780,(R (R Z7522 u30 30) u92 92),Z1780,Z1780⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z5471 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z6965,Z922,Z922⟩,⟨(R u107 Z1818 107),(R Z7528 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z173,Z6178,Z173,Z173⟩,⟨Z1105,(R Z7114 u24 24),Z1105,Z1105⟩,⟨Z2038,(R Z7675 u24 24),Z2038,Z2038⟩,Z3616⟩,⟨⟨Z330,Z6658,Z330,Z330⟩,⟨Z1302,(R Z7300 u16 16),Z1302,Z1302⟩,(R u46 (R u45 Z2336 45) 46),(R Z4751 u78 78)⟩,⟨⟨Z501,(R Z6825 u24 24),Z501,Z501⟩,⟨Z1498,(R Z7388 u16 16),Z1498,Z1498⟩,(R u124 Z2669 124),(R (R Z5083 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5745 u112 112) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z983 u87 87),Z6990,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1870,(R Z7575 u24 24),Z1870,Z1870⟩,Z3328⟩,⟨⟨Z189,(R Z6278 u16 16),Z189,Z189⟩,⟨Z1135,(R Z7173 u16 16),Z1135,Z1135⟩,⟨(R u56 Z2065 56),Z7721,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3688⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6736 u24 24),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1339,(R (R Z7320 u16 16) u24 24),Z1339,Z1339⟩,(R u113 Z2512 113),Z4876⟩,⟨⟨(R Z590 u16 16),Z6857,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z7424 u24 24) u92 92),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,Z2734,(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5818 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z7028,Z1016,Z1016⟩,⟨Z1939,(R Z7602 u30 30),Z1939,Z1939⟩,Z3418⟩,⟨⟨(R u65 Z237 65),Z6422,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1162 23),Z7196,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7770 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3827⟩,⟨⟨Z393,(R Z6774 u16 16),Z393,Z393⟩,⟨Z1362,(R (R Z7338 u16 16) u24 24),Z1362,Z1362⟩,(R u49 Z2531 49),Z4939⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6897,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u127 Z1617 127),(R Z7445 u92 92),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u127 Z2830 127),(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6022,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,Z7079,Z1042,Z1042⟩,⟨(R Z1991 u110 110),(R (R Z7650 u24 24) u92 92),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z3521⟩,⟨⟨Z283,Z6518,Z283,Z283⟩,⟨Z1258,(R Z7253 u92 92),Z1258,Z1258⟩,⟨(R u43 Z2247 43),(R Z7791 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3979 u78 78)⟩,⟨⟨(R u65 Z449 65),Z6800,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z7358 u16 16) u92 92),Z1427,Z1427⟩,(R u49 Z2590 49),Z5023⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z6934 u24 24),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1756,(R Z7489 u24 24),Z1756,Z1756⟩,Z2965,(R Z5293 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5645 u112 112) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,Z6969,Z929,Z929⟩,⟨(R u107 Z1830 107),(R Z7533 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z177,Z6206,Z177,Z177⟩,⟨Z1122,(R Z7131 u92 92),Z1122,Z1122⟩,⟨(R Z2046 u111 111),(R (R Z7688 u30 30) u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3620⟩,⟨⟨Z341,Z6718,Z341,Z341⟩,⟨Z1307,(R Z7304 u16 16),Z1307,Z1307⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4760 u78 78)⟩,⟨⟨(R Z508 u78 78),(R (R Z6839 u30 30) u92 92),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,Z7400,Z1507,Z1507⟩,(R u49 Z2688 49),(R (R Z5100 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5756 u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u87 87),(R Z6996 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,(R (R Z7588 u30 30) u92 92),Z1879,Z1879⟩,Z3353⟩,⟨⟨Z193,Z6306,Z193,Z193⟩,⟨Z1139,(R Z7177 u16 16),Z1139,Z1139⟩,⟨(R u56 Z2069 56),(R (R Z7735 u30 30) u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3760⟩,⟨⟨Z381,Z6745,Z381,Z381⟩,⟨Z1343,(R Z7324 u16 16),Z1343,Z1343⟩,(R u113 Z2518 113),(R (R Z4896 u112 112) u126 126)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z6869,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨(R u23 Z1574 23),(R Z7431 u24 24),(R u23 Z1574 23),(R u23 Z1574 23)⟩,Z2754,(R (R Z5149 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5855 u112 112) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R Z7055 u16 16),Z1022,Z1022⟩,⟨Z1959,Z7623,Z1959,Z1959⟩,Z3464⟩,⟨⟨Z251,Z6438,Z251,Z251⟩,⟨(R u23 Z1167 23),(R Z7217 u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z7774 u30 30),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3831⟩,⟨⟨Z397,(R Z6781 u24 24),Z397,Z397⟩,⟨(R (R Z1408 u92 92) u123 123),(R (R Z7343 u16 16) u92 92),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,(R u113 Z2551 113),Z4955⟩,⟨⟨Z753,(R Z6917 u16 16),Z753,Z753⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7450 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u56 Z2846 56),(R (R Z5181 u78 78) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z6054 u24 24),Z141,Z141⟩,⟨Z1067,Z7096,Z1067,Z1067⟩,⟨Z1996,(R (R Z7655 u24 24) u30 30),Z1996,Z1996⟩,Z3543⟩,⟨⟨Z292,(R Z6550 u92 92),Z292,Z292⟩,⟨Z1279,(R Z7260 u30 30),Z1279,Z1279⟩,⟨(R u109 Z2323 109),Z7803,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z4162 u78 78)⟩,⟨⟨Z471,(R Z6808 u92 92),Z471,Z471⟩,⟨(R Z1437 u60 60),(R (R Z7364 u16 16) u30 30),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2605 113),(R Z5061 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R (R Z7503 u24 24) u30 30),Z1772,Z1772⟩,(R Z2972 u60 60),(R (R Z5377 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5666 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z6975 u24 24),Z933,Z933⟩,⟨Z1850,Z7557,Z1850,Z1850⟩,Z3317⟩,⟨⟨Z181,(R Z6238 u16 16),Z181,Z181⟩,⟨Z1126,(R Z7140 u30 30),Z1126,Z1126⟩,⟨(R u56 Z2052 56),(R Z7697 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3637⟩,⟨⟨(R Z350 u87 87),Z6724,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1315,(R Z7309 u16 16),Z1315,Z1315⟩,(R u49 Z2496 49),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z6845 u92 92),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1514,Z7408,Z1514,Z1514⟩,(R u113 Z2713 113),(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5769 u96 96) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R Z7002 u30 30),Z993,Z993⟩,⟨(R Z1887 u108 108),(R Z7592 u92 92),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z3373⟩,⟨⟨(R u1 Z206 1),Z6342,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1143,(R Z7182 u16 16),Z1143,Z1143⟩,⟨Z2088,(R (R Z7739 u30 30) u92 92),Z2088,Z2088⟩,Z3764⟩,⟨⟨Z385,(R Z6765 u16 16),Z385,Z385⟩,⟨Z1353,(R Z7328 u16 16),Z1353,Z1353⟩,(R u49 Z2523 49),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R u109 Z657 109),Z6875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1580 23),Z7436,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R (R Z2781 u120 120) u126 126),(R (R (R Z5155 u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨Z87,Z5974,Z87,Z87⟩,⟨Z1031,(R Z7061 u16 16),Z1031,Z1031⟩,⟨Z1973,(R (R Z7634 u24 24) u30 30),Z1973,Z1973⟩,Z3491⟩,⟨⟨Z268,(R Z6470 u24 24),Z268,Z268⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z7229 u24 24) u30 30),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u43 Z2212 43),(R Z7779 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3848⟩,⟨⟨Z401,Z6786,Z401,Z401⟩,⟨(R (R Z1412 u75 75) u123 123),(R Z7348 u16 16),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R u113 Z2555 113),Z4993⟩,⟨⟨(R Z774 u111 111),(R Z6921 u16 16),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7455 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z5240⟩⟩,⟨⟨⟨Z161,Z6074,Z161,Z161⟩,⟨(R Z1089 u87 87),Z7102,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R Z2020 u37 37) u47 47),(R Z7661 u24 24),(R (R Z2020 u37 37) u47 47),(R (R Z2020 u37 37) u47 47)⟩,Z3572⟩,⟨⟨(R Z297 u78 78),(R Z6574 u30 30),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1286,Z7288,Z1286,Z1286⟩,(R u109 Z2327 109),Z4266⟩,⟨⟨Z483,Z6814,Z483,Z483⟩,⟨(R (R Z1488 u30 30) u61 61),(R (R Z7368 u16 16) u30 30),(R (R Z1488 u30 30) u61 61),(R (R Z1488 u30 30) u61 61)⟩,(R Z2626 u123 123),(R Z5067 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6950 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,(R Z7509 u24 24),Z1777,Z1777⟩,(R u124 Z2987 124),(R (R Z5410 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5693 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R Z6979 u24 24),Z960,Z960⟩,⟨Z1864,(R (R Z7569 u24 24) u30 30),Z1864,Z1864⟩,Z3324⟩,⟨⟨Z185,(R Z6262 u16 16),Z185,Z185⟩,⟨Z1131,Z7160,Z1131,Z1131⟩,⟨(R u56 Z2059 56),(R Z7702 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3656⟩,⟨⟨Z354,Z6728,Z354,Z354⟩,⟨Z1322,(R Z7314 u16 16),Z1322,Z1322⟩,(R u113 Z2508 113),(R Z4794 u112 112)⟩,⟨⟨Z579,(R Z6851 u30 30),Z579,Z579⟩,⟨Z1518,(R Z7413 u92 92),Z1518,Z1518⟩,(R u113 Z2720 113),(R Z5130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,(R Z7006 u30 30),Z1003,Z1003⟩,⟨(R u109 Z1924 109),(R Z7598 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3395⟩,⟨⟨(R u65 Z227 65),Z6406,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,(R Z7190 u24 24),Z1147,Z1147⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7757 u92 92),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3800⟩,⟨⟨Z389,(R (R Z6769 u16 16) u92 92),Z389,Z389⟩,⟨Z1358,(R (R (R Z7334 u16 16) u24 24) u30 30),Z1358,Z1358⟩,(R u49 Z2527 49),(R Z4915 u78 78)⟩,⟨⟨(R u109 Z664 109),(R Z6889 u24 24),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1589 23),Z7440,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R (R Z2786 u120 120) u126 126),(R (R Z5163 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5990 u92 92),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1038,(R Z7066 u16 16),Z1038,Z1038⟩,⟨Z1982,(R (R Z7646 u24 24) u92 92),Z1982,Z1982⟩,Z3498⟩,⟨⟨Z272,(R Z6494 u92 92),Z272,Z272⟩,⟨(R (R Z1253 u96 96) u120 120),Z7244,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R Z7785 u30 30),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3868⟩,⟨⟨Z406,Z6793,Z406,Z406⟩,⟨Z1418,(R (R Z7354 u16 16) u92 92),Z1418,Z1418⟩,Z2574,(R Z5015 u96 96)⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z6926 u16 16),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1731,(R Z7459 u30 30),Z1731,Z1731⟩,(R u113 Z2928 113),(R (R Z5272 u96 96) u112 112)⟩⟩,⟨⟨⟨Z165,Z6118,Z165,Z165⟩,⟨(R Z1094 u87 87),(R (R Z7109 u24 24) u30 30),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2029,(R Z7668 u24 24),Z2029,Z2029⟩,Z3589⟩,⟨⟨(R u23 Z308 23),(R Z6590 u30 30),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1293,(R Z7296 u16 16),Z1293,Z1293⟩,(R u46 (R u45 Z2332 45) 46),(R Z4562 u96 96)⟩,⟨⟨Z489,(R Z6821 u24 24),Z489,Z489⟩,⟨Z1494,(R Z7379 u16 16),Z1494,Z1494⟩,(R Z2652 u60 60),(R Z5077 u78 78)⟩,⟨⟨Z907,(R Z6959 u24 24),Z907,Z907⟩,⟨Z1781,(R Z7523 u92 92),Z1781,Z1781⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z5501 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5601,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,Z6966,Z923,Z923⟩,⟨(R u107 Z1819 107),(R Z7529 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z174,Z6182,Z174,Z174⟩,⟨Z1114,(R Z7115 u24 24),Z1114,Z1114⟩,⟨Z2041,(R Z7678 u24 24),Z2041,Z2041⟩,Z3617⟩,⟨⟨Z331,Z6694,Z331,Z331⟩,⟨Z1304,(R Z7301 u16 16),Z1304,Z1304⟩,(R u46 (R u45 Z2337 45) 46),(R Z4752 u78 78)⟩,⟨⟨Z505,(R Z6826 u24 24),Z505,Z505⟩,⟨Z1499,(R Z7390 u16 16),Z1499,Z1499⟩,Z2670,(R (R Z5086 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5753 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u87 87),(R (R Z6992 u30 30) u92 92),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1873,(R Z7578 u92 92),Z1873,Z1873⟩,Z3337⟩,⟨⟨Z190,(R Z6282 u16 16),Z190,Z190⟩,⟨Z1136,(R Z7174 u16 16),Z1136,Z1136⟩,⟨(R u56 Z2066 56),Z7728,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3721⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6742,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1340,(R Z7321 u16 16),Z1340,Z1340⟩,(R u113 Z2514 113),(R Z4878 u112 112)⟩,⟨⟨(R Z591 u16 16),Z6858,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z7425 u24 24) u30 30),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u56 Z2748 56),(R (R Z5143 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5823 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z7031,Z1018,Z1018⟩,⟨Z1943,(R Z7603 u30 30),Z1943,Z1943⟩,Z3434⟩,⟨⟨(R u65 Z239 65),Z6426,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1164 23),Z7200,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2155,(R Z7771 u30 30),Z2155,Z2155⟩,Z3828⟩,⟨⟨Z394,(R Z6775 u16 16),Z394,Z394⟩,⟨Z1365,(R (R Z7339 u16 16) u24 24),Z1365,Z1365⟩,(R u49 Z2532 49),Z4940⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6898,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7447 u92 92),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R (R Z2836 u87 87) u120 120),(R (R Z5173 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6034,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1044 23),(R Z7083 u24 24),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1993 u110 110),(R (R Z7652 u24 24) u30 30),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z3528⟩,⟨⟨Z285,Z6526,Z285,Z285⟩,⟨Z1275,(R Z7255 u92 92),Z1275,Z1275⟩,⟨(R u43 Z2249 43),(R Z7792 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z4011 u96 96)⟩,⟨⟨(R Z455 u75 75),Z6801,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1430,(R (R Z7360 u16 16) u92 92),Z1430,Z1430⟩,(R u49 Z2591 49),(R Z5042 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6935,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z7491 u92 92),Z1768,Z1768⟩,(R Z2968 u60 60),(R (R Z5305 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5658 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R Z6971 u24 24),Z930,Z930⟩,⟨Z1833,(R Z7534 u30 30),Z1833,Z1833⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z178,Z6214,Z178,Z178⟩,⟨Z1123,(R Z7137 u30 30),Z1123,Z1123⟩,⟨(R Z2047 u111 111),(R Z7689 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3632⟩,⟨⟨Z344,(R Z6719 u24 24),Z344,Z344⟩,⟨Z1309,(R Z7305 u16 16),Z1309,Z1309⟩,(R u49 Z2490 49),(R Z4761 u78 78)⟩,⟨⟨(R Z510 u78 78),(R Z6842 u92 92),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1509,(R Z7401 u92 92),Z1509,Z1509⟩,(R u49 Z2694 49),(R Z5115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5759 u96 96) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z6997 u92 92),Z989,Z989⟩,⟨Z1882,(R Z7589 u92 92),Z1882,Z1882⟩,Z3357⟩,⟨⟨Z194,(R Z6310 u92 92),Z194,Z194⟩,⟨Z1140,(R (R Z7178 u16 16) u92 92),Z1140,Z1140⟩,⟨Z2076,(R (R Z7736 u30 30) u92 92),Z2076,Z2076⟩,Z3761⟩,⟨⟨Z382,(R Z6748 u16 16),Z382,Z382⟩,⟨Z1350,(R Z7325 u16 16),Z1350,Z1350⟩,(R u113 Z2519 113),(R Z4908 u78 78)⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z6870,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨Z1575,(R Z7432 u24 24),Z1575,Z1575⟩,Z2759,(R (R Z5150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5962,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z7056 u16 16) u24 24),Z1025,Z1025⟩,⟨Z1962,Z7624,Z1962,Z1962⟩,Z3465⟩,⟨⟨Z262,Z6442,Z262,Z262⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z7218 u30 30),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z7776 u30 30),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z3842⟩,⟨⟨Z398,Z6782,Z398,Z398⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R Z7344 u16 16) u30 30),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u113 Z2552 113),Z4982⟩,⟨⟨Z758,(R Z6918 u16 16),Z758,Z758⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z7451 u92 92),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R u56 Z2852 56),(R (R (R Z5185 u78 78) u112 112) u126 126)⟩⟩,⟨⟨⟨Z158,Z6058,Z158,Z158⟩,⟨Z1076,(R Z7097 u92 92),Z1076,Z1076⟩,⟨Z2006,(R (R Z7656 u24 24) u30 30),Z2006,Z2006⟩,Z3553⟩,⟨⟨(R Z294 u78 78),(R Z6554 u92 92),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1281,(R Z7261 u30 30),Z1281,Z1281⟩,⟨(R u109 Z2324 109),Z7813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z472,(R Z6809 u30 30),Z472,Z472⟩,⟨(R Z1439 u60 60),(R (R Z7365 u16 16) u30 30),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u113 Z2613 113),(R Z5064 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6944,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z7506 u24 24),Z1774,Z1774⟩,(R u124 Z2975 124),(R (R Z5380 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5667 u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R Z6976 u24 24),Z934,Z934⟩,⟨Z1853,Z7558,Z1853,Z1853⟩,Z3318⟩,⟨⟨Z182,(R Z6242 u16 16),Z182,Z182⟩,⟨Z1127,(R Z7141 u30 30),Z1127,Z1127⟩,⟨(R u56 Z2055 56),(R Z7699 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3639⟩,⟨⟨(R Z351 u87 87),Z6725,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1316,(R (R Z7310 u16 16) u92 92),Z1316,Z1316⟩,(R u49 Z2505 49),Z4768⟩,⟨⟨(R u43 Z531 43),(R Z6848 u30 30),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1515,Z7409,Z1515,Z1515⟩,(R u113 Z2714 113),(R (R Z5125 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5772 u96 96) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R Z7003 u30 30),Z997,Z997⟩,⟨(R Z1888 u108 108),(R Z7593 u92 92),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z3375⟩,⟨⟨(R u65 Z221 65),Z6350,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R Z7183 u16 16),Z1144,Z1144⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7744 u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3773⟩,⟨⟨Z386,(R Z6766 u16 16),Z386,Z386⟩,⟨(R Z1354 u92 92),(R Z7330 u16 16),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2524 49),(R Z4912 u78 78)⟩,⟨⟨(R u109 Z659 109),Z6878,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1583 23),Z7437,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R (R Z2782 u120 120) u126 126),(R Z5158 u78 78)⟩⟩,⟨⟨⟨Z88,Z5978,Z88,Z88⟩,⟨Z1034,(R Z7063 u16 16),Z1034,Z1034⟩,⟨Z1975,(R Z7641 u24 24),Z1975,Z1975⟩,Z3493⟩,⟨⟨Z269,(R Z6474 u24 24),Z269,Z269⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z7236 u24 24),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u43 Z2213 43),(R Z7782 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3854⟩,⟨⟨Z402,Z6787,Z402,Z402⟩,⟨Z1414,(R Z7349 u16 16),Z1414,Z1414⟩,(R u113 Z2556 113),Z4994⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R Z6922 u16 16) u92 92),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7456 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z5248 u96 96)⟩⟩,⟨⟨⟨Z162,Z6078,Z162,Z162⟩,⟨(R Z1090 u87 87),Z7103,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2021 u47 47),(R Z7662 u24 24),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z3581⟩,⟨⟨(R Z298 u78 78),(R Z6578 u30 30),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1287,(R Z7293 u16 16),Z1287,Z1287⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z4294 u112 112)⟩,⟨⟨Z484,Z6815,Z484,Z484⟩,⟨(R (R (R Z1489 u13 13) u30 30) u61 61),(R Z7371 u16 16),(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z1489 u13 13) u30 30) u61 61)⟩,Z2628,(R (R Z5068 u78 78) u112 112)⟩,⟨⟨Z883,Z6954,Z883,Z883⟩,⟨Z1778,(R Z7512 u92 92),Z1778,Z1778⟩,(R u124 Z2988 124),Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5700 u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z6980 u24 24),Z970,Z970⟩,⟨Z1866,(R Z7572 u24 24),Z1866,Z1866⟩,Z3325⟩,⟨⟨Z186,(R Z6266 u16 16),Z186,Z186⟩,⟨Z1132,Z7163,Z1132,Z1132⟩,⟨(R u56 Z2061 56),(R Z7703 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3680⟩,⟨⟨Z357,(R Z6732 u16 16),Z357,Z357⟩,⟨Z1323,(R Z7315 u16 16),Z1323,Z1323⟩,(R u113 Z2509 113),(R Z4859 u96 96)⟩,⟨⟨Z581,(R Z6852 u30 30),Z581,Z581⟩,⟨Z1550,(R Z7414 u30 30),Z1550,Z1550⟩,(R u113 Z2725 113),(R Z5131 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5791 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z7014,Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R Z7599 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3399⟩,⟨⟨(R u65 Z231 65),(R Z6410 u92 92),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1159 23),Z7191,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7759 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3817⟩,⟨⟨Z390,(R (R Z6770 u16 16) u30 30),Z390,Z390⟩,⟨(R Z1359 u92 92),(R (R Z7335 u16 16) u24 24),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2528 49),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨(R Z665 u78 78),(R Z6892 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1610,Z7441,Z1610,Z1610⟩,Z2787,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5994 u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u92 92),(R Z7070 u24 24),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1985,(R (R Z7647 u24 24) u92 92),Z1985,Z1985⟩,Z3500⟩,⟨⟨Z273,(R Z6498 u30 30),Z273,Z273⟩,⟨Z1254,Z7246,Z1254,Z1254⟩,⟨(R u107 Z2232 107),(R Z7787 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3874⟩,⟨⟨(R u1 Z414 1),(R Z6794 u24 24),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R (R Z7355 u16 16) u92 92),Z1419,Z1419⟩,(R u49 Z2576 49),(R (R Z5016 u96 96) u112 112)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z6927 u16 16),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1742,Z7477,Z1742,Z1742⟩,(R u113 Z2937 113),(R (R Z5275 u96 96) u126 126)⟩⟩,⟨⟨⟨Z166,Z6158,Z166,Z166⟩,⟨Z1095,(R Z7111 u24 24),Z1095,Z1095⟩,⟨Z2032,(R Z7670 u24 24),Z2032,Z2032⟩,Z3613⟩,⟨⟨(R u23 Z310 23),(R Z6594 u30 30),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1296,(R (R Z7297 u16 16) u92 92),Z1296,Z1296⟩,(R u46 (R u45 Z2333 45) 46),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z495,(R Z6822 u24 24),Z495,Z495⟩,⟨Z1495,(R Z7381 u16 16),Z1495,Z1495⟩,(R u124 Z2662 124),(R (R Z5078 u78 78) u96 96)⟩,⟨⟨Z908,Z6960,Z908,Z908⟩,⟨Z1782,(R Z7525 u92 92),Z1782,Z1782⟩,(R u127 (R u109 Z3143 109) 127),Z5587⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25621 ok25621)
