import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 104465350082726) (lf 1099008066416705644) (lf 104465350082726) (lf 104465350082726)) (node (lf 44535523155985) (lf 1153052360450097232) (lf 44535523155985) (lf 44535523155985)) (lf 13577312605488242360368)) (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (node (lf 12819292327) (lf 8707709956493916209164) (lf 12819292327) (lf 12819292327)) (lf 1630359) (lf 8523849851)) (node (node (lf 46732801155093) (lf 1099000913752653832) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551833775) (lf 1071946878650023972) (lf 140200551833775) (lf 140200551833775)) (lf 7047258181) (lf 3162371)) (node (node (lf 1324114369164197927) (lf 1004406082405629994) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 114912455598217) (lf 1098982770468175920) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930637) (lf 3375425))) (node (node (node (lf 2483134469) (lf 95667175669776) (lf 2483134469) (lf 2483134469)) (node (lf 3691405331) (lf 7674512142180183867400) (lf 3691405331) (lf 3691405331)) (lf 132505178579089) (lf 1153054011597586640)) (node (node (lf 13758472325) (lf 139652204838996) (lf 13758472325) (lf 13758472325)) (node (lf 105565331554456) (lf 882808885621522446) (lf 105565331554456) (lf 105565331554456)) (lf 679963) (lf 141304224768189)) (node (node (lf 10671562903) (lf 1071979316256817164) (lf 10671562903) (lf 10671562903)) (node (lf 17248559295) (lf 1153025969217847332) (lf 17248559295) (lf 17248559295)) (lf 9003074085041038983332) (lf 3326221)) (node (node (lf 15637733513) (lf 116012436029488) (lf 15637733513) (lf 15637733513)) (node (lf 13758980235) (lf 140753863868464) (lf 13758980235) (lf 13758980235)) (lf 16980484325) (lf 3490127))) (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299813) (lf 7674647250169005228040) (lf 64325524299813) (lf 64325524299813)) (lf 102762089264516544363790356) (lf 8389566517)) (node (node (lf 1140973577) (lf 9371810776238875213870) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 1153012774004375572) (lf 1548349) (lf 1548349)) (lf 2056347) (lf 9335178535360133824700)) (node (node (lf 1269787) (lf 130856849883150) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839556) (lf 1153051258119880742) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266164902) (lf 3309861)) (node (node (lf 12684927117) (lf 936852082156765244) (lf 12684927117) (lf 12684927117)) (node (lf 114912724033677) (lf 8707718990081450033212) (lf 114912724033677) (lf 114912724033677)) (lf 132507192090831) (lf 3195235))) (node (node (node (lf 110510650499207) (lf 98967723868206) (lf 110510650499207) (lf 110510650499207)) (node (lf 12148056213) (lf 8560226073697495678984) (lf 12148056213) (lf 12148056213)) (lf 680007) (lf 1040503)) (node (node (lf 114908697043081) (lf 1004379691844468744) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738356146207) (lf 1153019371074240532) (lf 35738356146207) (lf 35738356146207)) (lf 1826975) (lf 140204310388927)) (node (node (lf 4362280977) (lf 1044957720103157796) (lf 4362280977) (lf 4362280977)) (node (lf 40136939708425) (lf 882803388063301680) (lf 40136939708425) (lf 40136939708425)) (lf 7449960491) (lf 3260721)) (node (node (lf 61026184060967) (lf 1004417079266902084) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 1153051259596275772) (lf 61028197556239) (lf 61028197556239)) (lf 8855513644349823500462) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 130854635823270) (lf 140753864646772) (lf 130854635823270) (lf 130854635823270)) (node (lf 62127843418185) (lf 1153052362060709992) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107217)) (node (node (lf 13624254603) (lf 112163071557696) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841255) (lf 1153049057351761932) (lf 105015642841255) (lf 105015642841255)) (lf 729173) (lf 16980599027)) (node (node (lf 117110136283283) (lf 1004392886252634124) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287656622) (lf 7010564478907416199204) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7852564549) (lf 3252619)) (node (node (lf 11745419399) (lf 1044957720505810986) (lf 11745419399) (lf 11745419399)) (node (lf 128107668971721) (lf 1044949469739221040) (lf 128107668971721) (lf 128107668971721)) (lf 13429788193594314358860) (lf 3522881))) (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 133053122248883) (lf 7674584199774221926408) (lf 133053122248883) (lf 133053122248883)) (lf 1080978823360118928) (lf 16846332147)) (node (node (lf 43432789811215) (lf 139654889193596) (lf 43432789811215) (lf 43432789811215)) (node (lf 8254906429) (lf 1071960072789655566) (lf 8254906429) (lf 8254906429)) (lf 1810643) (lf 141304224719037)) (node (node (lf 12282159251) (lf 140752454778892) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 1153055656032239652) (lf 46734412161093) (lf 46734412161093)) (lf 7449927751) (lf 3375385)) (node (node (lf 127554490237064) (lf 134155384815664) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162629) (lf 8781496953679609561138) (lf 59928820162629) (lf 59928820162629)) (lf 1957999) (lf 3490133))) (node (node (node (lf 4765048839) (lf 105563317338136) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785700) (lf 7231970428395444469768) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 134704738771093) (lf 139104664576213)) (node (node (lf 5435957263) (lf 9371873831031705026614) (lf 5435957263) (lf 5435957263)) (node (lf 68723839311925) (lf 855765297221992468) (lf 68723839311925) (lf 68723839311925)) (lf 8389369941) (lf 14093884496544902529118)) (node (node (lf 86871821664394) (lf 1004410478975811604) (lf 86871821664394) (lf 86871821664394)) (node (lf 4899528711) (lf 8560136020396645777450) (lf 4899528711) (lf 4899528711)) (lf 132506789404873) (lf 3227943)) (node (node (lf 103365502861452) (lf 1062972120223285308) (lf 103365502861452) (lf 103365502861452)) (node (lf 130306960629957) (lf 8560172059089269456956) (lf 130306960629957) (lf 130306960629957)) (lf 132507192058031) (lf 3228009))) (node (node (node (lf 84122371432581) (lf 116559910174766) (lf 84122371432581) (lf 84122371432581)) (node (lf 9002857884217955877012) (lf 1153035862943596552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1777875) (lf 16577880247)) (node (node (lf 13959831688) (lf 1004393985495842824) (lf 13959831688) (lf 13959831688)) (node (lf 8523341879) (lf 1153024868632461332) (lf 8523341879) (lf 8523341879)) (lf 942183) (lf 9445881518900173848766)) (node (node (lf 1351717) (lf 140751649669156) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 140749434142768) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 3391797)) (node (node (lf 25841409253391) (lf 1099000917779185732) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 8781695118660283990078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1974385) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 62126769446929) (lf 6936606350433440595976) (lf 62126769446929) (lf 62126769446929)) (lf 114912858317001) (lf 141303419347177)) (node (node (lf 1206973497100812292) (lf 131954281152576) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499317) (lf 140747420631054) (lf 1499317) (lf 1499317)) (lf 14564368585) (lf 1144052860663513322)) (node (node (lf 954846693886673028) (lf 122604942131212) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 7010609514903689986084) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16443580645) (lf 3178761)) (node (node (lf 15503515783) (lf 140752455024682) (lf 15503515783) (lf 15503515783)) (node (lf 8560226109437932765320) (lf 140751447654448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16980484331) (lf 3293509))) (node (node (node (lf 10000375941) (lf 86871082516496) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 7674611221371986198536) (lf 1482805) (lf 1482805)) (lf 942163) (lf 16846315699)) (node (node (lf 81605370723237347941498886) (lf 6715425577628246376478) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4093992987) (lf 738671705970737172) (lf 4093992987) (lf 4093992987)) (lf 1827019) (lf 139104664527069)) (node (node (lf 1253401) (lf 14965669902) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 9002812839971183280166) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3473695)) (node (node (lf 15772016811) (lf 1062972119552196658) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 9002866889763781591090) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826572574767) (lf 3473751))) (node (node (node (lf 891803995751907463) (lf 116558433779736) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16443154611) (lf 8781496930589865377800) (lf 16443154611) (lf 16443154611)) (lf 134704470204565) (lf 139104664461493)) (node (node (lf 44531361882121) (lf 131954281152576) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091061) (lf 1062930883168043028) (lf 16980091061) (lf 16980091061)) (lf 16980353229) (lf 141304358985975)) (node (node (lf 122056462254230) (lf 1004393987374891044) (lf 122056462254230) (lf 122056462254230)) (node (lf 15503794375) (lf 1153029268155433002) (lf 15503794375) (lf 15503794375)) (lf 15638241481) (lf 3195179)) (node (node (lf 129754989887628) (lf 140751649865788) (lf 129754989887628) (lf 129754989887628)) (node (lf 8707854109071898132676) (lf 8560226102284798001212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773485263) (lf 3195245))) (node (node (node (lf 110511187435657) (lf 139649654702126) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437512784544503578662) (lf 936825693675831308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1777815) (lf 1144050111280365750)) (node (node (lf 3422724115) (lf 1004407179635572744) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672799) (lf 1153049057888632852) (lf 69823216672799) (lf 69823216672799)) (lf 1925349) (lf 141304358904001)) (node (node (lf 1315106070263537668) (lf 1004406082137194534) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 99135754527527676485861384) (lf 1044938474622779440) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943787) (lf 3506487)) (node (node (lf 61027123585063) (lf 140752455336016) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 1153055657777070142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913489) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 1369155863667154960) (lf 74770012028936) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 114912858284177) (lf 1153054011731837160)) (node (node (lf 9731940491) (lf 1671244) (lf 9731940491) (lf 9731940491)) (node (lf 1581237) (lf 114354578391054) (lf 1581237) (lf 1581237)) (lf 778333) (lf 14020088513050675216444)) (node (node (lf 2080579607) (lf 1004407179904008204) (lf 2080579607) (lf 2080579607)) (node (lf 4362592305) (lf 8707709969688055742500) (lf 4362592305) (lf 4362592305)) (lf 15906676933) (lf 3195149)) (node (node (lf 11208532105) (lf 116011630624816) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 1071986461069115440) (lf 1663051) (lf 1663051)) (lf 139104396091597) (lf 3375437))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 882780298319101960) (lf 29140480991253) (lf 29140480991253)) (lf 1744981) (lf 7852679253)) (node (node (lf 9346855575561) (lf 8855256897381701435422) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751533025017898) (lf 7674584206371291693076) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 2056403) (lf 9445872513900345131228)) (node (node (lf 10268876937) (lf 122608700391438) (lf 10268876937) (lf 10268876937)) (node (lf 125907840311429) (lf 8707709970787567370278) (lf 125907840311429) (lf 125907840311429)) (lf 16040911047) (lf 3178789)) (node (node (lf 15906201765) (lf 140751649783858) (lf 15906201765) (lf 15906201765)) (node (lf 130305886871749) (lf 1153052358436831282) (lf 130305886871749) (lf 130305886871749)) (lf 110621361578709332567834670) (lf 3440987))) (node (node (node (lf 9740205143287027277830) (lf 113260301500446) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134702322573461) (lf 8707718961494147710984) (lf 134702322573461) (lf 134702322573461)) (lf 9003002017000365523092) (lf 1103514964915290292)) (node (node (lf 3288473609) (lf 113263388508236) (lf 3288473609) (lf 3288473609)) (node (lf 4362592303) (lf 6936777493816350752788) (lf 4362592303) (lf 4362592303)) (lf 1040479) (lf 141304358953151)) (node (node (lf 999903581552459926) (lf 1004407181514620964) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503777927) (lf 1153052357899960362) (lf 15503777927) (lf 15503777927)) (lf 7449976939) (lf 3359023)) (node (node (lf 26941189349391) (lf 1044957721847988286) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 8707908141265799938108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407143362735) (lf 3162479))) (node (node (node (lf 1138699) (lf 138550545711156) (lf 1138699) (lf 1138699)) (node (lf 12819292339) (lf 855760899175481356) (lf 12819292339) (lf 12819292339)) (lf 1827015) (lf 1693418338862825560)) (node (node (lf 12013723795) (lf 1004417075240370184) (lf 12013723795) (lf 12013723795)) (node (lf 106115691307167) (lf 1153012775078117412) (lf 106115691307167) (lf 106115691307167)) (lf 1990891) (lf 141304291885248)) (node (node (lf 12148056197) (lf 1044957720237375526) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035271) (lf 936853181466918960) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 3440955)) (node (node (lf 105015105904807) (lf 1099005867393450088) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978770998051014) (lf 8781695128555888640080) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129722695729) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1071961176664260774) (lf 140753327775852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434569) (lf 1153055658985029712) (lf 62127843434569) (lf 62127843434569)) (lf 13577312604388730732592)) (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (node (lf 12819292311) (lf 1153024868095590412) (lf 12819292311) (lf 12819292311)) (lf 2023575) (lf 1024123)) (node (node (lf 10182836929063844724740) (lf 140751649439752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551833759) (lf 1098968476816900132) (lf 140200551833759) (lf 140200551833759)) (lf 7047258149) (lf 3187075)) (node (node (lf 1324114368627269638) (lf 1004407181917274154) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128107668906181) (lf 140750239547440) (lf 128107668906181) (lf 128107668906181)) (lf 13429788193594314408036) (lf 3408193))) (node (node (node (lf 4630618117) (lf 100065222246416) (lf 4630618117) (lf 4630618117)) (node (lf 7717969971) (lf 8559955857719852957704) (lf 7717969971) (lf 7717969971)) (lf 132505178546321) (lf 1990771)) (node (node (lf 918813498284261508) (lf 1966192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228358195) (lf 936852081955274766) (lf 4228358195) (lf 4228358195)) (lf 1007643) (lf 139105067245757)) (node (node (lf 10268893319) (lf 1098994316951322636) (lf 10268893319) (lf 10268893319)) (node (lf 17248559293) (lf 1153035864822644772) (lf 17248559293) (lf 17248559293)) (lf 1892455) (lf 3162383)) (node (node (lf 1351817) (lf 122609505796144) (lf 1351817) (lf 1351817)) (node (lf 13893197963) (lf 7010609522600271380530) (lf 13893197963) (lf 13893197963)) (lf 15906676941) (lf 3539279))) (node (node (node (lf 2617319431) (lf 9298239956233342550032) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299797) (lf 8560090965708674318344) (lf 64325524299797) (lf 64325524299797)) (lf 102762974726248130400632852) (lf 7852433461)) (node (node (lf 26939175854089) (lf 9371873826633658515502) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362575925) (lf 9002776801278559600660) (lf 4362575925) (lf 4362575925)) (lf 9224371956932425629850) (lf 9445872510601273245884)) (node (node (lf 253979) (lf 17181696014) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 1153055656166457382) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3326245)) (node (node (lf 15906349221) (lf 1004417078730031164) (lf 15906349221) (lf 15906349221)) (node (lf 130306960662733) (lf 8781505966376422457404) (lf 130306960662733) (lf 130306960662733)) (lf 132507192090799) (lf 3342691))) (node (node (node (lf 10268778631) (lf 100067235512366) (lf 10268778631) (lf 10268778631)) (node (lf 16443154597) (lf 8707800026287440527368) (lf 16443154597) (lf 16443154597)) (lf 974919) (lf 974903)) (node (node (lf 9731932296) (lf 122604673417224) (lf 9731932296) (lf 9731932296)) (node (lf 69823350956079) (lf 7010609506107596963860) (lf 69823350956079) (lf 69823350956079)) (lf 843877) (lf 9445881521099734106334)) (node (node (lf 1297071879068254224) (lf 1062972118612672548) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 57729259986953) (lf 936846584397054000) (lf 57729259986953) (lf 57729259986953)) (lf 7181262891) (lf 3309873)) (node (node (lf 34637904994319) (lf 1044957722250641476) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 1153052359107919932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762365821102) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 35737416622097) (lf 140753864745076) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388905489) (lf 9003083094431732973676) (lf 44535388905489) (lf 44535388905489)) (lf 141303419363561)) (node (node (lf 11476885643) (lf 113262583201856) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841239) (lf 9003074034455920082956) (lf 105015642841239) (lf 105015642841239)) (lf 729161) (lf 16980599019)) (node (node (lf 117108257235077) (lf 1004393985764278284) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019871287656606) (lf 7674647265562168016932) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7852564517) (lf 3350935)) (node (node (lf 15503581351) (lf 1062972119015325738) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 1062963868517138480) (lf 128107132035209) (lf 128107132035209)) (lf 139104396091627) (lf 3547567))) (node (node (node (lf 10000343173) (lf 131951059927056) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177462849682) (lf 6936723444023752441864) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1080978823360086160) (lf 16443662515)) (node (node (lf 43433863553039) (lf 6715398556030482104350) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094058539) (lf 140750105313294) (lf 4094058539) (lf 4094058539)) (lf 1810635) (lf 141304224653533)) (node (node (lf 10671546503) (lf 122606552645646) (lf 10671546503) (lf 10671546503)) (node (lf 11953940561512800755716) (lf 1153014974235623462) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7449927719) (lf 3424537)) (node (node (lf 1400875) (lf 17181597744) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9002857882564526833714) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929839) (lf 3539285))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764785684) (lf 7674692286165279014920) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 134705007206597) (lf 139104664576181)) (node (node (lf 44533509398543) (lf 109964048269376) (lf 44533509398543) (lf 44533509398543)) (node (lf 1423205656265465908) (lf 882786895388868628) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 8389369933) (lf 14093884496544902398014)) (node (node (lf 1302559) (lf 1044951121959649300) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 8707709972986590625834) (lf 6912860231) (lf 6912860231)) (lf 16175145191) (lf 3309863)) (node (node (lf 129754989936804) (lf 1071979319478042684) (lf 129754989936804) (lf 129754989936804)) (node (lf 121509793800333) (lf 8707746011679214305340) (lf 121509793800333) (lf 121509793800333)) (lf 140203907735759) (lf 3309929))) (node (node (node (lf 9731907717) (lf 1425454) (lf 9731907717) (lf 9731907717)) (node (lf 1499191) (lf 1153051256106614792) (lf 1499191) (lf 1499191)) (lf 1827033) (lf 17114783975)) (node (node (lf 114358941221000) (lf 1004396184519131144) (lf 114358941221000) (lf 114358941221000)) (node (lf 4228243487) (lf 8560145015501272629268) (lf 4228243487) (lf 4228243487)) (lf 942187) (lf 9408965512754617893054)) (node (node (lf 160532187619332) (lf 140752454975524) (lf 160532187619332) (lf 160532187619332)) (node (lf 57729796874249) (lf 855787287454646320) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 3359031)) (node (node (lf 61026049810471) (lf 1044957723055947856) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 9003056047545201262654) (lf 131405666967755) (lf 131405666967755)) (lf 62129856946281) (lf 3359091)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 1369129474381430800) (lf 7010393326728413020168) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 9887797105876965343236) (lf 138551351017536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1581239) (lf 140748494503950) (lf 1581239) (lf 1581239)) (lf 14564368537) (lf 2072701)) (node (node (lf 954862087250813074) (lf 846753701330124812) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581121) (lf 7231970443788607258660) (lf 1581121) (lf 1581121)) (lf 15638241477) (lf 3227913)) (node (node (lf 127005875364007) (lf 122607492284464) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262138234951729288) (lf 1062977062656868400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726093) (lf 3342661))) (node (node (node (lf 11074117765) (lf 6641611572038928285712) (lf 11074117765) (lf 11074117765)) (node (lf 33538661834789) (lf 1153014972222357512) (lf 33538661834789) (lf 33538661834789)) (lf 1745107) (lf 9224480056519836713138)) (node (node (lf 81605370723245044590043142) (lf 7084360459103108497438) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8254890027) (lf 6567779561946705330196) (lf 8254890027) (lf 8254890027)) (lf 2056415) (lf 139104664527037)) (node (node (lf 1677893641) (lf 122607492284430) (lf 1677893641) (lf 1677893641)) (node (lf 125908377215173) (lf 1153019372282200102) (lf 125908377215173) (lf 125908377215173)) (lf 15638257863) (lf 3490079)) (node (node (lf 128654538793098) (lf 1071979318806954034) (lf 128654538793098) (lf 128654538793098)) (node (lf 114912724082885) (lf 1153025970157371442) (lf 114912724082885) (lf 114912724082885)) (lf 62129856700463) (lf 3490135))) (node (node (node (lf 1122313) (lf 95668115193886) (lf 1122313) (lf 1122313)) (node (lf 103915996995733) (lf 1153024867827154952) (lf 103915996995733) (lf 103915996995733)) (lf 9003002018649834406084) (lf 139104664330421)) (node (node (lf 3288473613) (lf 112163608428616) (lf 3288473613) (lf 3288473613)) (node (lf 138551351550132) (lf 1071938082557001748) (lf 138551351550132) (lf 138551351550132)) (lf 138553297895628) (lf 141304358985967)) (node (node (lf 999903581552459926) (lf 122606552743972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512007) (lf 1153035865225297962) (lf 13490512007) (lf 13490512007)) (lf 16175145161) (lf 3244331)) (node (node (lf 1433647) (lf 140750105600060) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 8707800054874742849596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773485231) (lf 3244397))) (node (node (node (lf 13490069641) (lf 100067638165556) (lf 13490069641) (lf 13490069641)) (node (lf 11437512784544503578646) (lf 140746883710988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1728711) (lf 1693418338862825560)) (node (node (lf 10134659219) (lf 936823494854443016) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372719) (lf 9003074038853966594068) (lf 106115691372719) (lf 106115691372719)) (lf 1990885) (lf 141304224686273)) (node (node (lf 1482917) (lf 1004407181648838694) (lf 1482917) (lf 1482917)) (node (lf 114912455614661) (lf 1062952873400696880) (lf 114912455614661) (lf 114912455614661)) (lf 16846250155) (lf 3522871)) (node (node (lf 61026049777679) (lf 1062977070374420584) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378728646) (lf 1153035866970128452) (lf 999913480378728646) (lf 999913480378728646)) (lf 62129856913457) (lf 3375481)))) (node (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 846751500762988552) (lf 1466419) (lf 1466419)) (lf 132505178595473) (lf 1085498367919587536)) (node (node (lf 13758472331) (lf 1687630) (lf 13758472331) (lf 13758472331)) (node (lf 12953493657) (lf 17180262414) (lf 12953493657) (lf 12953493657)) (lf 761939) (lf 14020088513050138345532)) (node (node (lf 3691192343) (lf 1004410478438940684) (lf 3691192343) (lf 3691192343)) (node (lf 4362575921) (lf 9002857874867945439268) (lf 4362575921) (lf 4362575921)) (lf 16443547845) (lf 3244301)) (node (node (lf 15637733541) (lf 107758515421232) (lf 15637733541) (lf 15637733541)) (node (lf 5302231115) (lf 1099008059235991600) (lf 5302231115) (lf 5302231115)) (lf 16980517101) (lf 3359055))) (node (node (node (lf 13221798021) (lf 109960827043856) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 936823494652854280) (lf 64324987412517) (lf 64324987412517)) (lf 64327672045589) (lf 7852679221)) (node (node (lf 1140973581) (lf 9371765731446508404766) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751533025017882) (lf 9002749779680795328532) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 1728667) (lf 9445872513900345131196)) (node (node (lf 14563877013) (lf 122609505796110) (lf 14563877013) (lf 14563877013)) (node (lf 954875284611965060) (lf 1153024869840420902) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040911015) (lf 3195173)) (node (node (lf 12684976269) (lf 140752455090226) (lf 12684976269) (lf 12684976269)) (node (lf 112713566560397) (lf 1153055656971763762) (lf 112713566560397) (lf 112713566560397)) (lf 110620845065368920025317422) (lf 3318163))) (node (node (node (lf 9740205143287027277828) (lf 116558836432926) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12685058213) (lf 8781505937789120135176) (lf 12685058213) (lf 12685058213)) (lf 778329) (lf 9298262528114529304756)) (node (node (lf 5435957257) (lf 131955086458956) (lf 5435957257) (lf 5435957257)) (node (lf 4362592287) (lf 7010564470111323176980) (lf 4362592287) (lf 4362592287)) (lf 778271) (lf 141304358887615)) (node (node (lf 2080579601) (lf 1004410480049553444) (lf 2080579601) (lf 2080579601)) (node (lf 1035941177416278150) (lf 1153055656434892842) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8255283307) (lf 3178801)) (node (node (lf 61026184060971) (lf 1062972120357503038) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 8781695117560772362300) (lf 1695823) (lf 1695823)) (lf 140203773255855) (lf 3244399))) (node (node (node (lf 1006739467) (lf 105565330604086) (lf 1006739467) (lf 1006739467)) (node (lf 12282388647) (lf 936825693676109836) (lf 12282388647) (lf 12282388647)) (lf 2023647) (lf 206716105719896)) (node (node (lf 12013756563) (lf 1062972116733624328) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 1153014974101405732) (lf 140200686117039) (lf 140200686117039)) (lf 133056612319460) (lf 1157564759124345024)) (node (node (lf 15369412773) (lf 1062972118746890278) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147913) (lf 1044939574134423600) (lf 128106595147913) (lf 128106595147913)) (lf 62129722712141) (lf 3522875)) (node (node (lf 131403384971431) (lf 140753059340392) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 1153049061915164752) (lf 1712209) (lf 1712209)) (lf 62129722499121) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 130853629149350) (lf 140753327874156) (lf 130853629149350) (lf 130853629149350)) (node (lf 44535523123217) (lf 8781713156148537688168) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107241)) (node (node (lf 10403029131) (lf 139650191573046) (lf 10403029131) (lf 10403029131)) (node (lf 12282290327) (lf 1153029266142167052) (lf 12282290327) (lf 12282290327)) (lf 9076798002143725928598) (lf 1040507)) (node (node (lf 10182981059645083369476) (lf 122604941852684) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200551768223) (lf 140748494602276) (lf 140200551768223) (lf 140200551768223)) (lf 7315693637) (lf 3195139)) (node (node (lf 1324114369164140550) (lf 1004410480452206634) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119310502109321) (lf 1062957271447273520) (lf 119310502109321) (lf 119310502109321)) (lf 13429734148749317144652) (lf 3440961))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (node (lf 133602945163411) (lf 1153002877594271752) (lf 133602945163411) (lf 133602945163411)) (lf 1080978823360118984) (lf 111830139851395719213236274)) (node (node (lf 17043571204103) (lf 2064508) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228358187) (lf 1044938474622779406) (lf 4228358187) (lf 4228358187)) (lf 104576584825608356753915930) (lf 141304224719085)) (node (node (lf 12282175639) (lf 1099000914021089292) (lf 12282175639) (lf 12282175639)) (node (lf 140750441922748) (lf 1153049058962374692) (lf 140750441922748) (lf 140750441922748)) (lf 7449944167) (lf 3293455)) (node (node (lf 1908901) (lf 129757338239024) (lf 1908901) (lf 1908901)) (node (lf 1053955576194228362) (lf 7674692309255023198258) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16980484301) (lf 3375445))) (node (node (node (lf 2617368583) (lf 86871619387416) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 9002812823478508863496) (lf 64324987297813) (lf 64324987297813)) (lf 102762974708232082422267924) (lf 68727329169461)) (node (node (lf 44531361898505) (lf 138550143057966) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389140541) (lf 1153014973027663892) (lf 8389140541) (lf 8389140541)) (lf 1810525) (lf 2089087)) (node (node (lf 10671579283) (lf 1004396185324437524) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 846770192460939306) (lf 5302198343) (lf 5302198343)) (lf 7584161865) (lf 3162407)) (node (node (lf 15906152589) (lf 1044951124644003900) (lf 15906152589) (lf 15906152589)) (node (lf 121510062301325) (lf 1153025970828460092) (lf 121510062301325) (lf 121510062301325)) (lf 140203907735783) (lf 3178857))) (node (node (node (lf 110511187370119) (lf 105564793733166) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443154581) (lf 8781587002582412951560) (lf 16443154581) (lf 16443154581)) (lf 974871) (lf 8523800631)) (node (node (lf 114358941221000) (lf 1004384089891045384) (lf 114358941221000) (lf 114358941221000)) (node (lf 4228309039) (lf 7674692292762348781588) (lf 4228309039) (lf 4228309039)) (lf 876645) (lf 9445881521099733975230)) (node (node (lf 158331687862288) (lf 1071979317867429924) (lf 158331687862288) (lf 158331687862288)) (node (lf 57729796874309) (lf 1044932977064558640) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3326257)) (node (node (lf 61027123601455) (lf 1062972120760156228) (lf 61027123601455) (lf 61027123601455)) (node (lf 100948774286038799349235726) (lf 1153055657642852412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372026984762097385646) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 630578715562180616) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 1153052362329145452) (lf 62127843418129) (lf 62127843418129)) (lf 132507192074449)) (node (node (lf 13624500363) (lf 116561118134336) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 1153051256375050252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5973286937) (lf 17114816755)) (node (node (lf 117110136316053) (lf 1004396184787566604) (lf 117110136316053) (lf 117110136316053)) (node (lf 1144019871287591070) (lf 9002812838871671652388) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 6778560549) (lf 3514795)) (node (node (lf 12282290311) (lf 1071979318270083114) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769540) (lf 1071971067906097200) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175177963) (lf 3195205))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (node (lf 133052988022930) (lf 7674593206973476683784) (lf 133052988022930) (lf 133052988022930)) (lf 1080978823225868432) (lf 16846348531)) (node (node (lf 43433863667727) (lf 7084333437505344225310) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094058523) (lf 936853181466918926) (lf 4094058523) (lf 4094058523)) (lf 2056413) (lf 141304224653501)) (node (node (lf 12282224791) (lf 122606686879758) (lf 12282224791) (lf 12282224791)) (node (lf 11953940565910847266820) (lf 846767993437683750) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 6912794663) (lf 3522841)) (node (node (lf 1342130966160039946) (lf 1004406082942500914) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 59928820162573) (lf 1153024870645727282) (lf 59928820162573) (lf 59928820162573)) (lf 62129856897071) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1245208) (lf 11208417415) (lf 11208417415)) (node (lf 12685058227) (lf 8560136001704948105224) (lf 12685058227) (lf 12685058227)) (lf 121510330671253) (lf 134706483601589)) (node (node (lf 1140957193) (lf 112163071557696) (lf 1140957193) (lf 1140957193)) (node (lf 12953559221) (lf 936830091722620948) (lf 12953559221) (lf 12953559221)) (lf 14832804045) (lf 14093884496544365527102)) (node (node (lf 4228112399) (lf 1044957719029415956) (lf 4228112399) (lf 4228112399)) (node (lf 5302181895) (lf 8781496949281563050026) (lf 5302181895) (lf 5302181895)) (lf 15638257865) (lf 3326247)) (node (node (lf 129753781928076) (lf 1099000917242314812) (lf 129753781928076) (lf 129753781928076)) (node (lf 130305886822541) (lf 8781532987974186729532) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735727) (lf 3342697))) (node (node (node (lf 110511187370117) (lf 131953073193006) (lf 110511187370117) (lf 110511187370117)) (node (lf 34638307680295) (lf 76969035284492) (lf 34638307680295) (lf 34638307680295)) (lf 1777863) (lf 17114783927)) (node (node (lf 1204243) (lf 122604673695752) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 1153025968144105492) (lf 8523341871) (lf 8523341871)) (lf 1594336947366314084) (lf 141304359002353)) (node (node (lf 160535408967717) (lf 1004396186532397094) (lf 160535408967717) (lf 160535408967717)) (node (lf 99135754527527676485877828) (lf 882808885621522480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 3408183)) (node (node (lf 34637770743823) (lf 1062972121565462608) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 8781713133058793504830) (lf 131405666967751) (lf 131405666967751)) (lf 62129856946257) (lf 3424627)))) (node (node (node (node (lf 80273610948740) (lf 3441023) (lf 80273610948740) (lf 80273610948740)) (node (lf 1369155863667154990) (lf 7674476113383164837896) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 114912858316945) (lf 141303419347153)) (node (node (lf 1207006482449645572) (lf 139650862661696) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12953510041) (lf 846770192460890126) (lf 12953510041) (lf 12953510041)) (lf 14564270233) (lf 68727329366077)) (node (node (lf 954862087049461892) (lf 1004406080392364044) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356260913) (lf 7674692301558441803812) (lf 35738356260913) (lf 35738356260913)) (lf 15638241445) (lf 3293449)) (node (node (lf 1035927981531652230) (lf 122608163455024) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 1071984262045827120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091621) (lf 3424585))) (node (node (node (lf 13221601413) (lf 8855220860888101011472) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834773) (lf 846751500763267080) (lf 33538661834773) (lf 33538661834773)) (lf 1990867) (lf 2007157)) (node (node (lf 81605370723245044522893318) (lf 7084369466302363254814) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228276267) (lf 6936714443421567451156) (lf 4228276267) (lf 4228276267)) (lf 1826971) (lf 139104664395965)) (node (node (lf 10330573011789929414664) (lf 122608163454990) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111478853765) (lf 7231970444888118886438) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831) (lf 3244321)) (node (node (lf 12684976293) (lf 1099000916571226162) (lf 12684976293) (lf 12684976293)) (node (lf 130306155323595) (lf 1153035865762168882) (lf 130306155323595) (lf 130306155323595)) (lf 69826438291535) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 100066161770526) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 134702859460787) (lf 7674701293364533772296) (lf 134702859460787) (lf 134702859460787)) (lf 8117540287063797563540) (lf 1135041812513980596)) (node (node (lf 5435957261) (lf 113263120072776) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 1098959680723877908) (lf 1564735) (lf 1564735)) (lf 1826911) (lf 141304358985919)) (node (node (lf 122058542669978) (lf 1004400584444756004) (lf 122058542669978) (lf 122058542669978)) (node (lf 15503843527) (lf 9003074050948594499626) (lf 15503843527) (lf 15503843527)) (lf 1080992019110461640) (lf 3309867)) (node (node (lf 26941189349415) (lf 1004410481794383934) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 8781587031169715273788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773452495) (lf 3309933))) (node (node (node (lf 13490135177) (lf 105565196386356) (lf 13490135177) (lf 13490135177)) (node (lf 11437512780695877238806) (lf 666609713886167052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2023635) (lf 206716105818216)) (node (node (lf 10403094675) (lf 950373879711924232) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 1153051256911921172) (lf 106115691372703) (lf 106115691372703)) (lf 1925351) (lf 141304291885296)) (node (node (lf 1351813) (lf 1004410480183771174) (lf 1351813) (lf 1351813)) (node (lf 128106595147973) (lf 1071960072789655600) (lf 128106595147973) (lf 128106595147973)) (lf 15772246187) (lf 3359035)) (node (node (lf 61027123585039) (lf 1071984269629177960) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071978771065200842) (lf 1153051260133146692) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 62129856716849) (lf 3408249)))) (node (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 936823494652575752) (lf 3691421747) (lf 3691421747)) (lf 132505178579145) (lf 1153054011731837136)) (node (node (lf 9731940485) (lf 1736788) (lf 9731940485) (lf 9731940485)) (node (lf 1482905) (lf 140749434142734) (lf 1482905) (lf 1482905)) (lf 1007709) (lf 14020088509751603462204)) (node (node (lf 3691241495) (lf 1004417075508805644) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702576) (lf 1153024869706203172) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16443547813) (lf 3260685)) (node (node (lf 1368201) (lf 122608700391472) (lf 1368201) (lf 1368201)) (node (lf 13893214411) (lf 140753326932016) (lf 13893214411) (lf 13893214411)) (lf 16175177933) (lf 3440975))) (node (node (node (lf 7231862348606289805445) (lf 112159850332176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412501) (lf 1071931485487235080) (lf 64324987412501) (lf 64324987412501)) (lf 64327135043605) (lf 8389566565)) (node (node (lf 26939175854093) (lf 9371810767442782191646) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751533024952346) (lf 1153011674492731412) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 2056395) (lf 9445872513900345000124)) (node (node (lf 14563877001) (lf 127558314950670) (lf 14563877001) (lf 14563877001)) (node (lf 1026932878649892996) (lf 1153029267886997542) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781927) (lf 3227941)) (node (node (lf 15906349227) (lf 1004407183125233724) (lf 15906349227) (lf 15906349227)) (node (lf 130305886871693) (lf 7231979464182001549372) (lf 130305886871693) (lf 130305886871693)) (lf 110621361578709332567638062) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 1294366) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685058197) (lf 7674728314962298044424) (lf 12685058197) (lf 12685058197)) (lf 974937) (lf 1135041811574325428)) (node (node (lf 44533509398537) (lf 131955220676686) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523358271) (lf 7674647256766074994708) (lf 8523358271) (lf 8523358271)) (lf 1827023) (lf 140204578889919)) (node (node (lf 4362330137) (lf 1004417077119418404) (lf 4362330137) (lf 4362330137)) (node (lf 1646665) (lf 846774590507466800) (lf 1646665) (lf 1646665)) (lf 7315742795) (lf 3211569)) (node (node (lf 34637904994343) (lf 1071979319612260414) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806735) (lf 1153049060572987452) (lf 61028331806735) (lf 61028331806735)) (lf 9372026984762366017742) (lf 3285391))) (node (node (node (lf 2885787659) (lf 116560447045686) (lf 2885787659) (lf 2885787659)) (node (lf 12282388631) (lf 140746883989516) (lf 12282388631) (lf 12282388631)) (lf 1826967) (lf 206715971502168)) (node (node (lf 7748434236364146507923) (lf 1071979315988381704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 801730896981262372) (lf 140200686117023) (lf 140200686117023)) (lf 1876069) (lf 141304291786944)) (node (node (lf 1368103) (lf 1071979318001647654) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 1062953972912341040) (lf 119311039013061) (lf 119311039013061)) (lf 68726792478797) (lf 3195197)) (node (node (lf 131404458746027) (lf 1071986468652433516) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523156041) (lf 8781713142954398154832) (lf 44535523156041) (lf 44535523156041)) (lf 62129454063665) (lf 3506553))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391869) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130854635823274) (lf 140753462091886) (lf 130854635823274) (lf 130854635823274)) (node (lf 62127843434513) (lf 1153051262549065832) (lf 62127843434513) (lf 62127843434513)) (lf 141303419363565)) (node (node (lf 11476770955) (lf 109964048269376) (lf 11476770955) (lf 11476770955)) (node (lf 16577388711) (lf 1153035863212032012) (lf 16577388711) (lf 16577388711)) (lf 1777753) (lf 17114833147)) (node (node (lf 117108257235091) (lf 1004384090159480844) (lf 117108257235091) (lf 117108257235091)) (node (lf 864796144030826654) (lf 6936777502612443775012) (lf 864796144030826654) (lf 864796144030826654)) (lf 7315693605) (lf 3219847)) (node (node (lf 12282355879) (lf 1004417077522071594) (lf 12282355879) (lf 12282355879)) (node (lf 128106595131529) (lf 140750642249776) (lf 128106595131529) (lf 128106595131529)) (lf 13429788191944845590604) (lf 3473729))) (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (node (lf 100067639189650) (lf 6936714436824497684488) (lf 100067639189650) (lf 100067639189650)) (lf 941365585509941392) (lf 16577896691)) (node (node (lf 25840603766799) (lf 2080894) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228358171) (lf 1062952873400696846) (lf 4228358171) (lf 4228358171)) (lf 1827037) (lf 141304224719069)) (node (node (lf 10671546515) (lf 140751649472524) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 1153052357497307172) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3277077)) (node (node (lf 1908873) (lf 130856849883184) (lf 1908873) (lf 1908873)) (node (lf 1679437) (lf 8707709977384637136946) (lf 1679437) (lf 1679437)) (lf 9298240007368016167116) (lf 3391829))) (node (node (node (lf 2617434119) (lf 95667712540696) (lf 2617434119) (lf 2617434119)) (node (lf 11363464594523139899412) (lf 7010609499510527197192) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 134704738771141) (lf 112434676543674628493180980)) (node (node (lf 3288473615) (lf 9371810780636921724982) (lf 3288473615) (lf 3288473615)) (node (lf 8389107765) (lf 801722100888240148) (lf 8389107765) (lf 8389107765)) (lf 6241820749) (lf 69826975227967)) (node (node (lf 10671579275) (lf 122605479002132) (lf 10671579275) (lf 10671579275)) (node (lf 6912811079) (lf 140748897255466) (lf 6912811079) (lf 6912811079)) (lf 13282160193960349040712) (lf 3211559)) (node (node (lf 15906349197) (lf 1044957721713770556) (lf 15906349197) (lf 15906349197)) (node (lf 130306155323533) (lf 7674728343549600366652) (lf 130306155323533) (lf 130306155323533)) (lf 132507192058063) (lf 3211625))) (node (node (node (lf 13490004103) (lf 113261375242286) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460757) (lf 9002947931467330224136) (lf 134702859460757) (lf 134702859460757)) (lf 103367511432038938879508502) (lf 17114783987)) (node (node (lf 13959831692) (lf 1004392885984198664) (lf 13959831692) (lf 13959831692)) (node (lf 4228309023) (lf 9002857866071852417044) (lf 4228309023) (lf 4228309023)) (lf 876647) (lf 9445881521099197104318)) (node (node (lf 158333969612816) (lf 1099000915631702052) (lf 158333969612816) (lf 158333969612816)) (node (lf 44535120437257) (lf 1098976173398310960) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 3375413)) (node (node (lf 61026184060943) (lf 1071979320014913604) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 8707908142365311565886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372022478413690945710) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 62125695688721) (lf 630578717843881992) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843385361) (lf 1153055660998295662) (lf 62127843385361) (lf 62127843385361)) (lf 141303419363537)) (node (node (lf 1155085) (lf 1572928) (lf 1155085) (lf 1155085)) (node (lf 12953510069) (lf 801722100888010766) (lf 12953510069) (lf 12953510069)) (lf 729113) (lf 17114816747)) (node (node (lf 810731505810817156) (lf 76971384373260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9371810785588483047582) (lf 1153019372147982372) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906709733) (lf 3547567)) (node (node (lf 15503646887) (lf 1099000916034355242) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 1098992666072973360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127639757) (lf 3227973))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (node (lf 133053122240658) (lf 6936741458422261956616) (lf 133053122240658) (lf 133053122240658)) (lf 696403) (lf 16577880243)) (node (node (lf 81604190059559036492267526) (lf 9371729702649489375262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8254890035) (lf 140751447654414) (lf 8254890035) (lf 8254890035)) (lf 1810587) (lf 141304224522429)) (node (node (lf 12282159239) (lf 122606955347982) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565911115702276) (lf 140748628820006) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040927463) (lf 3359007)) (node (node (lf 11745452171) (lf 1004410480989077554) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 8560145031993947045938) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574799) (lf 3424599))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (node (lf 12148170901) (lf 8707709954294892953608) (lf 12148170901) (lf 12148170901)) (lf 134705007206549) (lf 139104664461525)) (node (node (lf 26939175837705) (lf 113262583201856) (lf 26939175837705) (lf 26939175837705)) (node (lf 16980123837) (lf 1044916484390125588) (lf 16980123837) (lf 16980123837)) (lf 16980353237) (lf 14093884494345342271550)) (node (node (lf 86441664369572064459407374) (lf 1062972117538930708) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 1153024870108856362) (lf 13893181639) (lf 13893181639)) (lf 16175145189) (lf 3162411)) (node (node (lf 129754989936780) (lf 140750105501756) (lf 129754989936780) (lf 129754989936780)) (node (lf 130306960629901) (lf 1153029269363392572) (lf 130306960629901) (lf 130306960629901)) (lf 132507191861423) (lf 3178861))) (node (node (node (lf 10268844169) (lf 138550143057966) (lf 10268844169) (lf 10268844169)) (node (lf 11437260579116744491030) (lf 846753699786244108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2023641) (lf 16577781943)) (node (node (lf 1812111379) (lf 1004406080123928584) (lf 1812111379) (lf 1812111379)) (node (lf 8523341855) (lf 9003056024455457079316) (lf 8523341855) (lf 8523341855)) (lf 1892581) (lf 141304359002305)) (node (node (lf 160535408844804) (lf 122606686961702) (lf 160535408844804) (lf 160535408844804)) (node (lf 99135754527527676485877768) (lf 936852081955274800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943819) (lf 3424567)) (node (node (lf 61026049810447) (lf 1071979320820219984) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 9003074061943710777406) (lf 131405532717255) (lf 131405532717255)) (lf 62129856946225) (lf 3277173)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 1369155862660497424) (lf 1152998479547695112) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 132505178595529) (lf 141303419314385)) (node (node (lf 1207006482650996740) (lf 1638472) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1499289) (lf 103358119936014) (lf 1499289) (lf 1499289)) (lf 119311240331416) (lf 14020088513050675347516)) (node (node (lf 954862087250813060) (lf 950363984375562252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592317) (lf 8560136017098110894116) (lf 4362592317) (lf 4362592317)) (lf 16443613413) (lf 3178765)) (node (node (lf 1368229) (lf 122608297689136) (lf 1368229) (lf 1368229)) (node (lf 8560262142083443753096) (lf 140753058463792) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175177957) (lf 3457353))) (node (node (node (lf 11074183301) (lf 8855247882485865283600) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299827) (lf 855758700152225800) (lf 64325524299827) (lf 64325524299827)) (lf 1728659) (lf 8389566579)) (node (node (lf 1187857) (lf 7600878300367170224158) (lf 1187857) (lf 1187857)) (node (lf 11584834534455200006170) (lf 7010501419716539875348) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1728715) (lf 139104127525053)) (node (node (lf 10268893333) (lf 122608297689102) (lf 10268893333) (lf 10268893333)) (node (lf 125908377247941) (lf 8560136018197622521894) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 3277089)) (node (node (lf 11476967565) (lf 140749434413106) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082829) (lf 9003074055346641010738) (lf 114912724082829) (lf 114912724082829)) (lf 69826438094895) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 105563719991326) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573477) (lf 8560145008904202862600) (lf 134702322573477) (lf 134702322573477)) (lf 9003002018649834406036) (lf 1135041812513849524)) (node (node (lf 44533509398541) (lf 131954818023496) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362592311) (lf 140747420860436) (lf 4362592311) (lf 4362592311)) (lf 778319) (lf 141304358953199)) (node (node (lf 122058542669974) (lf 1004406082002976804) (lf 122058542669974) (lf 122058542669974)) (node (lf 13893165191) (lf 1153051258388316202) (lf 13893165191) (lf 13893165191)) (lf 1925227) (lf 3326251)) (node (node (lf 34637904994347) (lf 1004417078864248894) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 1153035866433257532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773452463) (lf 3342701))) (node (node (node (lf 7379382255801213173892) (lf 1474612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512784544503480342) (lf 846753699786522636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1728663) (lf 206716105818200)) (node (node (lf 12013707411) (lf 936823495659749384) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 1153055654958497812) (lf 140200686117047) (lf 140200686117047)) (lf 1990887) (lf 1157564759124345024)) (node (node (lf 1876133) (lf 1004417077253636134) (lf 1876133) (lf 1876133)) (node (lf 110514274869385) (lf 140750105313328) (lf 110514274869385) (lf 110514274869385)) (lf 9224444023324234301610) (lf 3391803)) (node (node (lf 91277957943850287122169870) (lf 1099005866588143720) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065200838) (lf 8707908152260916215888) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 62129722695761) (lf 3424633)))) (node (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 63225610018867) (lf 140746615275528) (lf 63225610018867) (lf 63225610018867)) (lf 114912724066449) (lf 1153054011731804368)) (node (node (lf 13758505101) (lf 131955623329876) (lf 13758505101) (lf 13758505101)) (node (lf 1581209) (lf 855787287454646286) (lf 1581209) (lf 1581209)) (lf 761883) (lf 141304224768245)) (node (node (lf 10268893331) (lf 1044957718492545036) (lf 10268893331) (lf 10268893331)) (node (lf 12953575613) (lf 9002866882067200196644) (lf 12953575613) (lf 12953575613)) (lf 15369543845) (lf 3293453)) (node (node (lf 1908903) (lf 114354779979824) (lf 1908903) (lf 1908903)) (node (lf 15772262603) (lf 140753461166128) (lf 15772262603) (lf 15772262603)) (lf 139104127590605) (lf 3457359))) (node (node (node (lf 1105927) (lf 113259361976336) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 140746615554056) (lf 33538661720085) (lf 33538661720085)) (lf 102762974726248130400632900) (lf 8389566549)) (node (node (lf 44531361898509) (lf 9371873817837565493278) (lf 44531361898509) (lf 44531361898509)) (node (lf 11585104750432842235930) (lf 9002758786880050085908) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 1663131) (lf 9445872513899808129212)) (node (node (lf 972861642219094152) (lf 129757338238990) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276696404100) (lf 1153035864956862502) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15503777959) (lf 3260709)) (node (node (lf 15906201741) (lf 1004410481660166204) (lf 15906201741) (lf 15906201741)) (node (lf 130306155323589) (lf 8560145037491505184828) (lf 130306155323589) (lf 130306155323589)) (lf 140203907735787) (lf 3162467))) (node (node (node (lf 9731907719) (lf 138549069316126) (lf 9731907719) (lf 9731907719)) (node (lf 16443220149) (lf 1153029265873731592) (lf 16443220149) (lf 16443220149)) (lf 729111) (lf 2023543)) (node (node (lf 5436219409) (lf 14965956656) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956087) (lf 9002812830075578630164) (lf 69823350956087) (lf 69823350956087)) (lf 2089183) (lf 140204578824383)) (node (node (lf 4362330129) (lf 1044951123033391140) (lf 4362330129) (lf 4362330129)) (node (lf 57729259987013) (lf 855781789896425520) (lf 57729259987013) (lf 57729259987013)) (lf 7315742763) (lf 3244337)) (node (node (lf 26941189316623) (lf 140752455188542) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 8781713131959281877052) (lf 43435743043599) (lf 43435743043599)) (lf 9372026984762366017710) (lf 3342703))) (node (node (node (lf 2885804043) (lf 1490998) (lf 2885804043) (lf 2885804043)) (node (lf 16577388723) (lf 6936777489418304241676) (lf 16577388723) (lf 16577388723)) (lf 2023623) (lf 2056315)) (node (node (lf 1220629) (lf 1098994316682887176) (lf 1220629) (lf 1220629)) (node (lf 105015642808479) (lf 936838887815643172) (lf 105015642808479) (lf 105015642808479)) (lf 7315726437) (lf 141304157569216)) (node (node (lf 1324087980348203014) (lf 122606955397162) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 128107132035269) (lf 1071961172301299760) (lf 128107132035269) (lf 128107132035269)) (lf 62129722662989) (lf 3350935)) (node (node (lf 131404458746023) (lf 1099008065611399276) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 1153051260938453072) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488510992464) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p21704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e516821b0e8a1d3c640872d0462093c12682511442292c533858714620acc15282b114aa31e4023869314d210ec532852b0ac2329221dc32118fe1b6c37b4047837228a4012816b0e7e1f743f7850b11ee23cc27481ad09ce13ac2b181810306191c0238663087609cc252876d10121eda274c1b91452142c002807d0306285427485270c8e298421e850f14ba00d464a4c7994c6157c6504587837228a4525802502d61cf43f887d30a16161c2b8856b18f2329a2c3c1b9145228ec525802502d61cf43f8871b0b0e32a650a8c831439161e0dc8a29147600940b5873f0fba1fbc39e87f10fa61cec401875d0a16021c0d981bf14c61a5465381fd14aa287418a80450426060c05b84e709d2161c32383a7087a028c01a8a5c994f298c5328c17191b15642c14c8380f602f40484c818e8a09ac640817e8e5b089c51d81b91452003407680fb01f203dc5108025190608a427986230c6218bc3158a670a1609140b8873d0e7e1fc43ee87d30e4e1fbc653872d149606f45318c8d0c8e1a4c534832305a532360dc8a290a1623d447c8439087a297419f8341187a0e9c53085f90b091cb60dc8a29048a142c3968a630d2a32342c3472d837228a4122802511ea23e40828439087a29743968340994f1d3c5188ca1835a327603f8a1c99071d1451684e7190531de0d98a3098bf094462dc27d01f208aa620c49109091f26359865c8f8b29740dc8a29047208ec5108a670e0f00e46174705846206e45148a4b189e08cc1208a4114ce09ec3158c128373065c0dc47038fe21f220dcca3b0e0e292c18d81b9146228b462081a514c2149c3828ca50e061d6c51d8213042a17e453181c5142a02f450e4707837228c45168c41034a29842938705194a1c0c3e787c51476070c0e08a63142a17e427f8c5b0a8e161452e835d074e31a2382c1b91462157c5318c5f145a06945308527038607145258a1500fa28740228c590e8e31dc38380ed01ee1c146504c5f945a29040dc8a31034a29842938c9d0ea21c1c3a38c5e993b06e462081b914623274155807d1496070450a4ca58e8a1d3c651c183000a06b2650c007003e288264fc8110fe532760dc8a31035a0aac2af8a4b0386298a645c7530e12316263bc173037228c41528c77044d31e634a8a62984f1c0400348338a5e182c64541b99476065c0d28a2d14c2149c63c81b90ae206d40db8a4b142a20cc0d981fd14aa287418a8045017a060c3a288010eb6084a419c1b702e6065c51681af106506e60b981a514c228ec53285f3184e06e40db861b142a287441bc0e5017a20da419ca15184e28ec50e80e5017a077c4194c9b83a6320a64cc5730985325e0638a1c992b10e421e8a5d19270f341a0472d87920ee4261470f8e1e1cb2648c4bd07a9323632383a719191b0e0ff8a548d771aec25686c2991f034c0484c8d887210f41a08a5c809f013c2424c8b8db6177a644c3a70145321e2c1821518fb31ec3e84c5b8abe01f41d78c5a8e331c6463dc8030eb931e662e8a3a98b7316c0d64c6d8e2e0242613c231147631e45188c7b1482065c0d28c4114c231f452581c103862854531807d0abe13fc2fc8c6d035a09ac3a782290e0618ac3e78a670c82309a63ec231054a295413c8229044e18ac07b8a670486288263dcc79146208741558a4b0382070c50a8a6300fa157c636ca31032e06945168c4114c2149c0c08c6d035931e60ba8a3b037206d40db8a63149628541638c7d148208d463c8237043a28845338197034a31ec5168a610a4e060427f85f90e9a1624385c70b0fad31f616182311476321c07b8a210486299c3158197034a08a45168a6104d609e463e4c87858608c451d822704d6065c0d28279145a298463eca550a4e17e40ee8c7d0429321640087449907060c640c045143931fe3038a6898fb1d7c0c087098e121d223e1c4ed0e161f0a63dc3a7075e30bc52e4c799476065c62e8a2c8ec31d8439bc7dd0e6d31de13c8a5498eb0c6c10a4c738ace15a42614c718e8a20043ad4c6f8eb6085a636c74718d7200c3a84c698076147c19e4c678db61bf2632c03b0a3e0cfa1ecc8010e9d0f4e1ec84ab07a51c7e3dd871e8f1f1fc43c74c638fe21cf2630c62b0459317e62c8a1c98bb077c50e4c5b8b0a1d3c40087ce98b301140f481828e5f20443974c578a26155262ac5190d71314e31582570cb1314612882790541313e5148a4b047e2882626c0431897149c0c14c49811a130a623c53b0aca179a622c7f70ff21e12621c7fb0f2f1f9c3cb4c41945a28ec0ea8a30987f1374615499d83f6267261ec38306ea12124cec5710bc126664ce89990909245e48b8919090930ee37085e29873137c1878958986f15bc2ee4c35890a130c31684fb0d1e19c2619cc2502b230c60a38014872f0d441a9819487230e5c2368390985f114428d8340985b1b6437e456f8ade15b426147a790121e9a53acacd078229d23d0c3a307f11b7626f84850dba130a386c70d0f4130ae1a783f698530e741e845e58ae206ca2f1c5e509ea178a613c55f0b053096093814502b1308e28885548b1f163c2cf84fa984316442d084fa983f08741394c1d843a0b0c1254c1b891e19da24cc06f027d116e217845b0932110a60cc153028a043a60bca6514c617bc51d4c15810a02242614c1381ee08aa608c0310145) (q (ReplayFast.packedGroup 6 0x1a1c1828cc0901f19ec3f9881109b2203c36548378d0a136417486650d951dde41b8776998f137c6634ccb89c20d3c20c83f29993198c33d4c77892631da3a2c4e106061d12663c5cb0dc611fc1fb4c2b89c230aa220c42f08810dbe1a2836e8c07180c3fb87f90fc531de3298c7688af10cc2678456998b120409f47a98f7a1ea23cdc8110f35330e29785dc9983137c66044538866114a29fc4330a7d330637685cd0dcd1f9e4048769048d1f963f387e4997f134435c4c778866133c63b4cbd89a21afa326c64d09f532be2198c76900f19dc6578806997732a433b4cb9899e1b0265bc39d098532d625f83d69967173437f4cb18c9213ea657c8090fe932b63418641058e1a6263fc66d09be1bbc63f4cab885e18fc2214ca98f4e1fd2653c06900ba0052652c6430ced1d263308748994309cc64fc2bb0eda3276404877685e31a04178476b90221daa2e9c5d31919326e33b8c97993e1daa64ac8f50fe51eb640887ad08cd3236333866b09f5115e24984568f131e2c3c44c81902e1e7e3f3879e98ff1a1c3724c7b8ca6133c35e4c798cc6307a63bc10d08ad317e24585450cf5317660a8014989f1a2435e43f788360fda61ec241161d30be139876f8ff21dba395c7f90e551f5e3eb880e82a7137c17e86e50982054a60bc68f0d1a13ea534c4350d1a18ca532c1ef16e9298e219845688a70cc42294a618866114a52ec0f7044d295626f83050b9a1ba2518c12b06a61212516c5d30bae13ea510c20d16ed287634182c50d31285610e8ba28b8b16fc2e284fa91ef051c0a847738f161dca47ac811101d23ce26885990d7d0bc626c866505e21b2a459c809100d092e10e824a9163087415d474989b21a043a486cb100e20de40488128e671ef439947d790221e023a4c6810d3114fe266833108a914f629f853d09091d1633686e48e0b13e407d822c84db28ec64b826c887706c427d426d947610ec52a8319143a28ec21d8a5503a6001c5208705145a09b402282130e7b31c40bf4705800e29040dc8a2914d21d243f8873d0e8a08c411c823b0e0a288453386a90f8a29743e4c50d004e05ba3e2c51b08a219723a4ca3b03a61d7c10947458e7a20da21dc007148206e45148745145a07e40ff8a3114ca28742b087910ea61d5c3f8877f0e7a1f5c41b8231047208ec1198a2114ce292c21d84fd0a1a141c52e8a6308a21f2221dc007148206e451488370476299c11c8a2102de005c013843b14ba298c60b8c2f074e16123a2c1d3000e29040dc8a290e8a28c44588a630a0e157c3e2821d0e921fc43a981ad000600140b783cf02fd1d2639e874902de00040bf48b1916622c452548b3800e29040dc8a2904661f12458c007148206e451487c5046208ec53386b3063e0b4a3e2c745146206e4514874f14391d160fe8a650a56326c3a288010f9e1ce45328007148206e451488370466292c0de8a63182e141c2ac858502de0e9c01387c4906f06e4514816b02da005c01380250042141c2858a5d144228545318a67079a30ba3f7c51b0ca91e462b081ef0ea301fc0d6474f808a07a43a7818309c6139c0b686c30e011d3e3a287471002200c39c875102da139438045df8a5e177a396c0f704b23182380c07f03d206b2361c3d90e71191e3dd8790879f321439c43bd877a0f3c261462381ee13ae018810e89d314c427d40b58bd63232023c3530029001e023827b147606e451484eb0d86001c05281b3146213a427b86230c5606545338011007e067c2858227143a2984118824d053201fc0b68a4b0e7220043a787230f7e06b441b855f054a29945318a5518fe0c1c2f0814b07b602d2274c6c304f602940d98a3109d608a4117824d0022292c0ca84e9033e0a64291853b0e72298453288010be615843ec872d0b7229543628308814b13d427c8195002208ba003ca3b008e09ec27581b9145223e40cf8a610a061fbc51886471496093411482270c4618ac07680fb01f203dc5338a21004a09140b587390e76200440187010f7e1d7441b8a6503fe29540ac8a1d00fe001c4588213014a29a419188b291630b6c16b88b0906f158429284ec8c8f13a439c88010e9e327432347ef94c228ec023827b09d607ec0fc8a6514aa17cc3f7872d14951fbe5308a3b14ca17cc50e81b91452093411482270c5603dc5338a21037a06ec122861b106e2852396c4e9062a1cec63d82148d8709ec27581b91452003c0098079044e08bc127824d09ee28845258195004a13a439c873d10021fc43a7871b0c8e28c40438ca88c8f06b42b082a50d862992275c1d309d6161e0078013032a13dc11744eb83a613ac0ca8011045e287427c81d918ed13ae0e984f50a7606cc53281db1461011e51d8a2d18ba06e451488f511f2011c400873909d2292c12684eb02de005c0138025004229745108a1501ee043c08a813b026e11342b184f30c6218bc60a8485002a0d4c19e83bb09860524113827902ad158e07b822c89d709340dc8a290a16299c31581b9145213f42838a630d661952274c1b914520b041588a6704a218ac2748a630a0e05b40b78c4f004e297428d84510cb113a63158c5f04a206e451488f511f2145c21d816b02de313c286850318262974530827f0072114461e833e8877145c0dc8a29002e009c012802114ba288450a845119250ac6285824102d9) (ReplayFast.packedGroup 6 0xe926adc4f50aa93566018803508a932ee67481508fe31a1c2c587f098f330940ab8155025630c256dcc8d0dd12b0e035805f0029059e0b38abf853221da2e9c6e50ba61b9a547c5470f761d0a4dac4bd07a123161ab83f28f2713e432c4443823a34ea1c4c6630e1d0d7e332827282cf2274149829f0886355c0b381010c8621fc42e8c030cc6136c3ff815b06be1db441488970f4e01cc1c480e9083e22623b0c7930655059e149887f1aae040432189b505320a4c10e81670cae2b7c114822701f213dc27c8011002605140ac831f05f22b9c56a819503660b1c55f8ac303aa23120b3cd570cc60404321829f088626d414c8293059e059c32184c51975059e10e8c79158e059c0638a8e81fb051407e416782960c4c0b3876115b531e6114822701f218c431586bd064205140ac4adb843a0c4c563821305ca31e456d82fd114d355e14f884c9aab050c1638683193d354e173811d0ffe050c3b88733029d35462688d4f8b4a1afa6a6c54700ae1c543e54d4b884633ba6a4c02901450f9e1cd83e69a8f166c35f4d45897a1b9a674c12b19d1327e10e82e7193e1ffa66dc23315b531e63318cda9807046c08c8854976b198c330888482a711bc23881528ffb1ff433d4b2385fa1b92455c2f902ad21462e68618900f1a0c2c0869a8fff04741738c788f57300c5da823b16451ca6631871a8e1f190440346798b360742339c4f70cb10d8e17482ed05de22aa1afc42f06be1e943d587a70f5a1c3c3fa813506c619e222dc59b03950d8601c834086bf10bc22d844506c204d4394870f0f5a1ffc1af436186c20da433944438912123c4284389898e110a1bcc38906f21212299c5330a6212126a1c1c50d7e1aec69fc6890a3a1962698c5111a6130f669f8d43187a2eb26a1c23704762c7269fcb291a7e2f926a0c4e109be0c424e6c11b18f126d614f8299022526b6063821892ab25544e68957047626b24aacd41136a09044aa4d41846e08cc4b34d3f84662eea3b9c773103534f63e1874284970b1c1254cad992a20da403c807195930be41b82e9023608743328c2e9a77198c41b82e9043a30be61788149a7331ac3ae4cdb99b620da69bc6510d7534d638585849853173437441178b3230a2089c117001a044a699c63f0ced34c628786ba9a5f18ac32c435f86be19e267fc2ed19fd15462a6855109f534b628b856509f51e4e3c987428bab2e1c21e8ad68ba317542e884fa9a57146419e4d2986b61212339c6730ffb1ecc3fe4c238a22308c27b865499af1a1c267849314c6335c37184830b1604fc0d386189a4f0e841eb4d258a66308a691c34f07e134860318123027d162e2ca858a9a3f11bc241813e9a3b00d428d833e9a370d143f64d199a0e1b02614c4131851345e1f480c30c0134562ed83f89a27147c1a04d11864e18d45304d0f88fe0fe2686c30302b132ee65d84429a1700d419e46c987c632043644d0989060562683c4bd07ad063e0c7866f0a81341633683030dd533ee3308cfa9a07004408747318f3e1cc2680ccd3098533fe2d886cc99fb119433b4cfb8b5e1b2267cc39f07a11f1e3e887c699ef004c0874cf58d0a1b2e33086ca99e70d141f24cf1805e0cea677c07301d104a6097812899db055424184c10dd533ae3b58c788fd31c343f44ce9824e005261cc6610d021b2a619c51b06791976654843e8caf19742798656984f140c0b740fd824e03f260cc53b032928c615787b4902319b437248098a260cf2401c49114c5200634386e48ff3118c33d47f78d0e1b8a3f8ccd70dc51fb61cd83e2876b0ed426147eb8e821c7c04b47df805600bc22a4129825200523eec4e118651f662708c188f7b138461c43f789ba0fda3c5c4e1146102d627f80b4888b10bc22243e589ae0f92221c42f088510fe217843e8d971364365414f89b6053a366c4d90d991b2626c86c887d3135c1f443e389ae0f8a1f3c4d707cd1dee3c5877a8f671ef43d947138fe21c4a3dbc8030f6d1e36401878c8efb200c3be473b90061cea3e8c8030fa118963fc86248f5f1fe43d747cd8ff21fda3d8c8090f611da640487688f7320443dc47b590221ed23bac8110ee91d6640887588eff1dfc3ef47bb8efe1f323c9c77f0f251c963dd87248e2b1eec38a47278fba1c9a276c80109d91f064008c268f7f20043ec472390021c8a312c7ed0c491ee63f5862489db1efc27647b78f8213b2252c7b909491ed63da84a48f631edc25244678f62119a3d7c7af08cd1ece3d9846699cf149c0c24c5b84a218ac62d4453892213342294ccf82420562367c4d90d9d330624a8cce9857105c6154c538d0e3302520c51d18a5267629d899c8f4313743d04633886a18ca07ec43701f91166219845888ab10cc22a43f389ba0fca1fac4dd07e90fc626e83f087f313741fc46eb89be1baa371c4df0dc51b9e26f86e6945306e45144007800e29020abc4e102ad054627081508dcb137c37246e989be1ba263fc2f718fd29a63338a68984b13846124ce5823e04fa671c12d05fe0566270815899c30d442424cdf869e10641ca4cdd91ee00520aac4e102a9336e64a867699b3046c13b4cd78c9e19242e2458b8b16323247bc4e111ed33563318676988b311418e47d78fae0c72669c68b0d1213ea668c4af09821b023cac7f90f29333e0908071027d30ae2e78c2a999b))) (q (ReplayFast.packedGroup 6 0xd7401a81ad00f2001402b88c9816e028a45fc9850f2224e21c3c8eb070e262200bc50b0a06143427e80170036009445f88c9137e25244f48259055626ba464c3cd067a232438389f91b222402464c8e5070e2532001c75f0eb6318c1ec87c902d605b4001801b004a13f427285030a16141c45b81bf117e076c0d648bf930a25144c783cd08a20d8245bc90913e512960f882cb02e608c40e889150c4a12942f48c750ebe318c363c16b0d8e05b2252c6250462137c252816d0e821cec323875d125222dc18986fc916f137434a82130bea02dc48e842b08520efc1ae83a71236009c19544a589be142c49284a512511b1e28589250a06247c286891b0036009447088e7120d1a5610a862583ce2412252c6a50de90f86140830e851f01140f9870283e307c41658173046224444ca8997051e072c4bf892b0e720f6427684a507c2269a252c4dd09be311c25244ed87c2269c0ff84a592de1d3c49843e18f2224c2147c1f1132e24441658231037e2694283816d0e72321414781d303f207f4498896f134e011438142a785220c3a147c99709be1384186828f1a810a8e4858905008a05fa0f8c947059608c44888995037e2694283816d0e7232140f882a312de0aa426f84e105d20b9c15342a983a6253c0bf42a3932a08c40df89a50a0e05b439c8c8503e21d0c38584dd09be13840fd89a71262061c15182a9117e0ba445b42a989ba137c17782e711910a8e1f0814d11be265426f84e1054622ec153c2d71b690a8e15482a3054e156426a86c70b6a16bc27685850b06132c34a8625094907c604381b30bca13d427c89a703e225bc4a88011031a08bc151899292a30a440ca41f18a5607c40c1894f808a24c24a3c995054a25fa495c47908f611f423587c902d60ac44cc802513520f343838946921323ec4a78a0113ca239e2288d9891731bec4c84835808a060a3a9c07f0e9e06b44bd87530a0e1f6e631816c8c0b14bc26e84df0aca18142ee47bd89be1be44b547038a56060a1eec07f1b490b2e165817309be13844a9829105320c2c4ac831911290b2e0b982cb07ba0a64381477d8b2613ea381c17312c6137c4b586f90c9b166c37e43dd89be13842bc83dd12ae0b343268291061519364ac82dd09c20bbc174829111690f7616081ca859705cc4848231037606fc4ab896312a61ef43ed81b107ba0c6c0df896312c213fc4a985f903a606ec4ab84dd042a1d7c3ae87030e121f44165864d12ca186c2ac85250b0a151c1d3835d084e027407088e706d2256c19e80b50a361a544b3464d83a607ec4958951008a312a165c96312ae25ac2fc82150eba1df426f86f50d260b2a1eec1d309c220d44a881fb03f214d44b28959125615642f78315042a25ac3ad87bf0c9a16ec1ee895d0c2e0bbc17481871171193610a875d0fa2137c2718d9f190e0e9c349869512ce144437a861712ba0ea44ad80350c9a0d0241ac4dd09be24ac41a89650a5e1774305896a906b17bc29588348fb7254c0df89630fb636cc4b285ef033e2544295892b106b13740228da1016e030c06588e712ba0e2c215861712d51f6e4a981bf12c6137c4b085f90fb624ac461896503ce20d405b82170eba1f4405a869312d60a6437c483592c22594292895303ce258c2ac84ff0bf213746dc8217106a1d7c3ae8db70c3536e6061819d11cd36de38187d10a8e16141ae83a7084d230e26e84df1b711f6e0df896312a625842fc892b12a225844a980c71b451ef60b9890912a606fc4b181bb12ae137426f87db0f7a24ac6db8961118625946dcc5710a76179a461c5f909ba137c270855903ce149445788c30b7202a43df8c6e9b6f24ac4a984df1b6625940f388709b67137426f85710a5e179a3dec95112a6137c14c82910f7a0c540ee88c08fb705cc4848953037e258c0dd895709be13846d987db12ca07f46db47db89be13840e989570ab217bc3ed895103f236de4ac83151b6b0a6445e4db383a6254c4b18db31b6a25926d9c1fd1b6536d62ac85ef1b6a25443edc52b0b721f6c3848183008a24aa6dac1f91b6725640a6892a9b6301fc0ec8d399a72084a6d5c23105a209c40698daa88cb00840b5427189be17a42f786fb140a071c0de81c3125226444b5802103b6158403e816b0d8606b2137c27108ca09ba6d7c01b02dd36b62928da89b5701f46d24da98a062a3c6d3c02102dd36962b081db042e34e669c81ac9b4701146d14719842e1c640494da38a4e36860ef8c71842e31c40c14d9f89c6139c2c24d9d85f20552366c5b70d99366e315822a8b8f15942d343f18b8e0d541f84d0189a234026ccc3870a2600bc19f4cff8d0a33fa6cbc12d05ea055a6cac49300d2042c09f4d938366021c0e84d91805e144c1c3833c9b1f133c26883409b1b0d742aa4d8b8a32146c35d4d898a3a098c32c4d87801a028a6c2c0f7045d360e0048011022136061e384289aff0b3c377832498ab133c3278c5514c135f611d8af69aef050c3ff82e71aed35ee00981149af300c408a4d778eda327415b4d758e5205ba6b9c4cf0b2a193c35c4d71810e028a6b7c03708b135b601b803b08a91fc635f87f10d7935ae39381049ad3145c32a4d6594c235945314d67845218c431786e49acb00e40874d638846154c1ca4d61897e23126afc48102560fcc1d180148a7f124429f4d5d8ad2) (q (ReplayFast.packedGroup 6 0x242c0ee891880070b2c0b9823109ba137c0f88003002e006c0b587390e861cec64287bb0eba05fc0c081d1124215ac302891f0a060ac40e985e30bce17a43048523056624720c0c173059607c400180170462006c0b58739190a1cec3ae817f09ba137c0df818103a60a9406185291282178c3078942854b07c4001801704620b2c00d816b0e72321439d875d02e605fc0df818103a6014c15288c31b6606a20c2c04303090ace1b58546854b07c4001801704620b2c00d816b0e761d744e5831b043217a450382990343137c37e418189be03641098217062617a415386fd140d05fe02981cb0392068418783150302137426f84e1139625f4021817f04d60a944ee830b0626084c10a80b701ba17a4159431589be138418a89cb1282030c10982ab054a0c4c4d989dd05120c2a18ac4dd09be159429d85dd0bd218241c7430f89ba137c4c0898d0c0a2624626896d188e07fc4c1892f062a030c10941818c0a06a200bc00303e20b2c0b98231002e072c0e481810343074c26e84df0342311c187892f03aa24b2187c1d903be25b20d0c98d03b225020c0c181131a272c47e894100fe068405b831b042634e43af84e50fb506864a0874f12fa137426f84e1034227d4281816d0e761d7415582a513662774144830b062608542f485fd056736044f741818c0a06044c4893d0c0a271c26e84df0e9e25e462381ff054a27620c0c4dd09be060447588ef11c61d3c47482a5188e07fc47841818a0605b439d875d03020e1c281816d0e761d7418782b304290e1e26e83c70c120384214430f8a0605b439d875d0b7a085c159c5fd130e24ec3a789768303159426e84df0a7617742f48609042a16f410b4017800607c41658231002e06fc4908605123e140c0b68739190a0604158c2b1121607ec46142b18a4e060c02289048303137426f81d3188e242c0ef8904802f000c0f882cb02e608c426e81d103021cec3ae801703a60ac447e89fd1282077c0f1897d13ba0acc4d685e90bf217ec4fa89ef0716038421542b389be138418983e08563021c0e985e4830305b415885071391005e00b80b70426085c18d8180802f08c426e8017042a17a40c082b10e72321415388fd13fa17e42fd89f513de0e2c21542a78bd2137426f8571133a1774291852f054e17e449f883512f50a9e4bc8835127906062f484dd09be27244e585f90ae2177429789c6802f08c426e84df09c20c4c18c8017063627244e589bd0a0e15c446185e7061e05b44b8852304d61ce46428180802f0c6418d89cb03fa26f2001c231059607c42528003002e06fc15984d5070e158410a82a707620c643cc88b68ac317bc2b088fa916f25c40fc89bc8f3322dc18d80c704250ec63cc83b1079e0ac21c3c0b7070e085c2f788fa916f24fc49685ef03f2085418a8936876316a426f84e102fa14ac1478181041224fc13585ef06160c4c10a42a7859607c425282310006005c0df82b309aa0a9c1c385610762085418d879885631f240b5816d0562009428187bf8a0e22da3ccc9c9126a141c14783cf02d916f618d89350196270a1c3c0b701c20e1c10b43b183e208c416584a50006005c0df82b309aa0ec4153c4df09c223bc47d85ef042a0c4c18a82a711e10ec616581f1094a08c40018017037e0acc26a8561042a0ec410b456189ba17a42f785f3070e10ac1c589f2876307c40638935062a0ec226ac0870462074c0f081e703ca0ec4471893f005217bc2838559043205b405b87430e1632242c242b3837e08c400182b303a607840f381e50762006c0b587430e16137449f85ef0a0e156410c8585128602dc29483a7084e10a41ae861711ce24f21d8c4df09c20c4c49683e1126d0ace0df823100060acc1c3838f8ac2085a1c3c5f50bde27b2159c231003605ac3a08715037e000c159835d0036036410b80570bde010449f42b389ba020404f842b0bd2020e06c821681031374213838f0849005e11882cb03e2129400181730396239400b87390e820f643df86470e2a0e1c45f850d004e020415984d506ce020c1e383b089ab239419583a7076213542b0c0c30a53037449d44d5842e015c2fa8005130e0f962b081ac8763137421283e5071f17a405b82168567014c26e847908d60d741c78393078e184c21480b70426015c020831b1269020645f80270a1a15e400182b306ba239c04042b387620cac26a85f505660f1c04144d58762239426e8217016e0f94041840511ba167446c43e589ba0f1c21343b191ca13741d382b3042e02dc213808309ba100420588d4856713742f485f5084a020e4c387911275020645f835d065a0cac21784c711ca135446f85610f2206b4041808107ca17d41d887990f6a0acc49a43e589aa11e4235821707ca0fec470838c87cb0ec43cc879b0f6a1a142de85b90a520f92470c4dd0802154c46e48df91d6069c4c44387802e08c401a83cd0a320cf41ae88df11ce0e1a00bc23102d6005c0b6438791ca146401a83cd067a0e1c2b0873907b206b403c80a3016e084c10b85f511c20c6c4e348e19b220dfc47c48df91ca08c41ae88e7070e158400d88df0d8605aa1c3c98911c20e1a473c5030be61494547816c91bf0d744728231003605ac3a087430e2a1eec46f85030be614942a348e583b6079c49748df91be2624470c37f130e17d406e821691bf) (ReplayFast.packedGroup 6 0x35da251c4cb100d12760a18c9e88f7049c0a84431891e33221f0c4310f710ace28d82b2876304b4686438f8c5e13e427b85e10c621baa1c5c68505ba1b2a1c3c43318810c565fb8b890bde2fe2187c4c10d7d0b2e6c981ca856f19b415b42b98b360b4435d42b7824a121215ac5c70b4e159c37142b388a20cfa158c2b909460ada154c52f0ada13ea153c697093a1a72152c48f195a3322151c0350a32324a138c5c90b8613ea12dc0451b4108660c48050842b11f4235813e83eb1d0438a805483db015c0f2c7150e81060607480a282ff1af432686c082bf0b9c45e40958abe06b2001c2990006223a049c1fb0519020e1568a30802f057c41440038006020c14880168107024c14880828127265c18d89bc81070b7426f84e105ae0b6c45d40818e52024200bc4df09c20c2a001c25b00060b4416687bc80070204118800308ca1cec3ae816905a20b3404781cd0126005c0414093846211943a0871f004225fc0c0807d0121020604082310006119439c8723190a0b34049809502fe265c498807b008202e40a680ae83bb010c381417f89be1384186830b03f209ac154896e812b137426f84e103a60c344cb82e5012a269c2b885e71186148c0c2896e812b07d44984093810208c400184650e761d7416882cd09ba137c2708093019e02540e9830d0562074c10c82d902fe27746d988c313b225cc6d1893682ff079c49b40958e761d7439c8c8503da085a040c2310006119439d875d0e7232140b482d1059a023c0bf857903ba073404a808100f201ec0f281ed01a6085a0f6c57909be17a413882a70df6281a0f2c4df09c2074c18685e5126e07944a040958e761d7404a80d303da085447881d303ca179447e42158e761d7439c8c85042e09c415388fc83db137c270830d03fa074c47e8271042d025626f84e1035e238c069830d03da23c2040c003011e05a40bf8579059a008411884650e821c7c0e681dd0e761d7416884df09c208540d7830d012a0e9c1d683af01a60a8c0f689d713aa0e0404041ed83c60aca040c4e109be0b340d7830d0102078c0f689d4854724ec49c838103d9085611884650e821c7c01080950462119439d875d074e0eb41d7821513c2364401789eb0bf20a8c1ae833d09e206cc0e98217017a24ea151cdad1b5227bc29385e503f625da10ac3af074e08541ae838b0702278c2fc8dad1b52279c29385e503f625d210ac4dd09be13840408425084e074c2f480b7061a179410c82d9126e079c4ee41dd8006008411884650e821c7c0bf84dd08f211ec23e846b11da077404a83a7075a0ebc4d189990702109c05b809083db129c235800b06760cf428d825d14c5077603d893082ff000c049817f00fa08c423287410e3e00840488181817624c20bfc9a5037a25fa049c2310006119439d875d02d20b44166808f002e020c0e680d30e761d7439c8c85012627f40bf82a7042d05fe26f84e103a60c3446189db03ba25ea049c4df09c209c410b81d303ca0c344ed408389be13840de80d301062634138821703a6079418689828107137c04182b5042d020e26e84df09c2074c1868c47130607744b640178462000c232873b0eba1d0438f873907b200840b482d1059a023c0d5807d039a024c00b81d70105005e04781690356073403e84650e761d743a0871f0042034c00b82711b49005e03e84dd09be27742b2801703a6075462389728127000c04781690356073403e823108ca1cec3ae87410e3e1ce41ec802105a20b3426f84e1061a074c041cdab035a155c069801789ba137c10b80930bd20e9c37d85a709de177450340038462137c27082cb00060b341688083002e071c0dd82a30e720f640c0817f03da262c4ed830d127e1d3c3c8897b03fe27f20bfc97f02fe265a0f6c1c705461cec3ae87430e161ce41ec81bb09be138415281ed0abe06b403f82150bd209c418a86fb070e0c3210ac0790a0e085c2c280b7074e028c01488e283db0c3c10b80c7125d060611882a30e761d740c0821503da0e3c187c4df056b17a445c41ed84620a8c39c83d903da0ad4126893285471f240b5816d004a140c28587be83db07b42af82b5049a26c210ac9a512fe141c2af893102da1b0c0f64181854a0c3c4bf401792221b1c39c873b190a1d740c0890d042a24641518625002e2482151c1bd05462484153838e854709c418c8694842b137c270830d0616074c0fc826b05450606488847908f6137c23e84e108d606041d88917061a074c10a821702be21721d8c1d7071f0c6410a41f18eba085a0f6c1ed0ea1020e0418911010608c4165801b02d61ce41ec8003059a06ec4bf817f03e2265a187c1ed126107c615a824d132505fe26f84e109da0c32041c2310596006c0b5873b0eba1ce4642800305a20b3426f84e102fe07c40e382a5061e020c18680d9042e17a413886fb070f281c4c88a0503fe157c3a989428107020c18ac4df0bd21bec4ef430f8462006c0b5873b0eba137c06c82170bd21bec4c882b5049a26ea159c4dd09be085c158c5e904e21bec2f18a06854b137c27081d3061a0a940eb81e3125d0a964c181d9126d07c623c847b09be11f4270846b121a03640c0821703a6075c18689168303137c2f486fb125105fe0dd81bd02fe24841388625010505fe00b82a7042e030c482401789be13840e988c3061a)))) (q (q (ReplayFast.packedGroup 6 0x740f280568e9b1d343ab8ca293d70bf46bf49e9828a05424f3c12302a10c7e18f82a093cb09e411349e393c6279455e8235161d279611f823315c1278e58e8ae904722eb24f0ca5306d22f3a12cc25918252776288865493b717cc2fc8c0c93b3087443f49d7844e297407c813e93ab03d40a441e583ca1f223d1c1cb0d821a2c0d9477b8ef61e8a4abcd5310ed202e40587cd12ad272e21b8433022927264e48b970be22e424e4c5f50be62fea3dcc49302161ee24e3c62b04511e362678d7319621ae2195c501189a0cac3c687469387124c65749bf808a077c0c149bd8cca09da4dbc2710c3126ce26786870d7126c607a810e935f0c4c02c49ad8cda1baa477c48102a12346090815691970da419546c39196103c468458782ce0a822bac0670d85019624a806488f7051423d42898aea23ba052c28903f2161c05281b29353101c68b49a78dda335a4d2c1271abd266668786e8932f187c1df8618932b0e7c2bb49938b3a10741ea49918bb20fe234dc6810d35263e53880cf1531263621b84350455262e1ce88b8931314dc338498786b212124c2c5390bc1260e1eb83d3073a10aa20ac41513030e741fa497f8b4a1b024bec64319a9251e1ce894707f125ee0c486c692f30e7420983d492ef137465b4961873a104469147ff8ffe204a4a2c477024631724a1c355090924fe34282da926301cc49f480f94c611642488c688fff327415e46398a320d0202cc059111d047631c8d3c80b3016408e894111460a7443b829710fe198c62f87f30ed61ffa3dbc75301c51cf664b8c5e856700e415944db831a014208ec9411286047414e887710fe110e22188a6823b250c4a0806f12c2016424584db02961a1c3768931198e197c3338d1f1b0a0a7443b887f113604743ff821d068a1dc44db87b28cf71cf410b43df8efe1d321a1c4551866298a0f8c7b703e10b86161894485b7198440740599282258426d889700e212540a182db05c2229c33086850716204c40a88190f9a1ccc14b887f023a18940a7887718ee227421784890f5e19ec1a1854319be0e5444d841f07be016444c42e19282225c14b887f05c222742b08963853a21da170c29710fe01c44b0814b18ee1d444b1887711460b0c3ff876b0f020b8443580e30ea6048c36145618912190c2b049638846258c4984975831a1a5a4b9c649129124fe20f893e9007133c40149718ca632e21b6c36d1886317a4b7c751002925b63208cd492cf00c408849658dca1b8c2e6830692c711fc2378553120d258649b888e91830bac46040eb80de03aa0fbc5b303ed24de4a0829d126d05c600d817092bb18fc50e495b8cda0c0448849598842039a4abc4891a65254e286817092a301cc075494f9ab2028a4a6c3fd1a352526516891e91cf1324473494788e6130a4a2cc4508b9250e14b894182ba2132170c2e1041a0c7249fc09f01d524f63e485b90efe1d0a49cc5cd123d0fb61f68484926f21dc0ae88a5109a355414b887e8fdf11543f78a62924b108c310467d88be2492231c54509161f3433e846318bd10fe24484c7087d24d653e80b9947e02e454d49338cde3382498c6870dda1a5418386e48e6b00043898734925f2ecc576823916411946328864b09f524b6384871a9257061c0d449298aea0e92492c7cd19f910c62a28430924309f4242490999a6242233ec7cd0f2a19f4688836c923f19b418086ea923b19b41808c289237173c30d49198cda1b8a48bc39b00b11a6631f869887cf0f9c00a4915831206a22c5c6870dda162c34a49118dca32cc375490d8c9e1684360490b8a8a102430047318d0e1bb46a343e78252063402f835700a102b61ff80ad029e1cc41f349098d7e1af43248c20920f01cc1ca446187361e6c3da84610fd924160ca83550a760fe2480cad515e617e457748fd8a66155247dc03b1a2523e62b581b291e319bc3348c2091df02340d948ed86a60e1a45bc6ef116d23ae2a28bfa91d3325462f480986fe2022473c48919551efe261856f0f7d0cb6013850d065a239632387410f91238e2b585a691c313c427c865491bf22ec6b448d5806a0d02461c46b098522fe3158806917713cc27c85a691730d5c1fc48b78d0e1afa41fc58d09f520d61778cf48b17162c35f43618a320d82403c51d0ca91f6e1fa83f9069e10b23dfc5db07491e4e27887928f7b0bec6bf47b98fbe04fa3c3c20d05b216cc18e86010fca1e1a3d8c6430ad9180e16486410d310f9e2d983e68aff180c33d457b8afe15ec3db4799891e19ea291c39b068a148a3c8c4df0866133c3438c148ea7026404e80148ea3124c0838ce48e9f0ff444d4729802e217237dc6fb172e184c5ce46fb8c2e18545c946cb975e2bac11e8bea8d930d5c21246c782460142361c35304311a762368cc48d2f0d4c02844d585b6135234ac6870b9a1bb43714675892a01d409f465d89123292326c40d07fe20fa312c38b0d0a0b0c10e805b9026327415d4059885e131c3d8400180b2000402d445d8cea117433e46058fe616f647a838a8adb131c24485450652197433e45618cc6326c3ff40658246019409f45298d0e0c14372437188120dc2291c6610d0a16bc3644371898e0ca42478c5f0a8a1fd43fd87a70f2e1104099837089db0b7416b888489cb04b417f815689ab0b5c16e88ba894f058441444a5843a) (q (ReplayFast.packedGroup 6 0x25fc4ea49e7811605424c7c39d07e11166267845892ff002c6bd486f9362130a403c0dd0186263a3e1c68d0c4e1baa368c0131b0d1a3e26084af1a9d19fe268897e85731bb415c465d824204fa32ac545081e18022c3c9af10b91116321865d1952111227ec4d107a9126e6b28112876335b46ac81d086271a343478a2d15b50bf60048d02857f04e407142a7801633da13ac12113ce33720a9c2fd053e054c426421f8f5a215a0a9c8770262201c34684ad05fa0c4c32082c7043e2804114887f043a054c2c3421f843e0c4c40384c10cfe09d41d8887e84eb0b1c247811b043a198c172870f093e328210fc68d0d0e195427e880706260b1c2478641098219fc43586d11136135c500887f02360874331896d0e1e1fcc3fa849f09361dac3ba821f0d9e22cc15f827506960a9c2af87c30e99056e0ad882886270bf442e88071aaa0a4c43f42fd8626223a0a9c2fd17560c8c61281531ac9201e34388a48dab144c2888a608da703cc6444313862621da196c53d00990c4e36982c90d0e0c4c16984c1194e0ec432082a109821a3434384ad199e1b545f286570caa201c21c886f0a36144458e8139179e2f744f0832c994f1b4c5e1c0a310b92a7e653813e93e70404426486f89261fba369c68705860c4c169868d0da608a444182d7043a2e8c36a8bac90bf1dd43c046d390be0b0c343886f05b20c4c16989f30da61b545e18a9f03ce2daa4f9cbc505021b7c59d8be303e62aaa42fc68709820c0414b884f02ba27cc42f467d886e19f2663c4bb08ee0a040a88306998b033c04b4cb983ce085a647c71f01a6025a2e3c6090b8d07fe29d81ff03291f5621a8d2c8f97007c64743e583b60f92323c6470faa1f2c6cf8546996f107c0724bf9886611cc2348393072a0f0447d4bf58a4e26fa5bfc02f0c712a360f081dc943b10cc21b825d1439234e12e88d286570da41954a85886a10cc32c48d38062272a271c1df09c5230e23488c28b770f7c2dd43ad8e961c9405843ab91a6103441d43a987522a145f983ad17e90ea61d48bff07562a321d4c3a9075e2a1a274c30712320c320c2c98308590346295818480af00640688056822319a427440f781ee04424fec88f094f129c42647c786ca1d8205ac4ff0a4a02d43e38546865700741954761804e1d8206dc0db13f927763478bf892f7018c4bd432f8a1a0cba4bac27916fd24a631389dc825f04bc4ba408d811a24a2230c4d708c1148e1ff8522928f13744a3497d891225f2640c0731ac525d60338974865f009c19743e999020fa2026cd41032a01340274cb38242365463c47618a1a1d843e44cb18a0e05ba04ac1d900fe025212ac255195f03ec6304cad8e0a15ba655c239047a2ca22eac5d51741328e6be8abc993f002c63c4c9b984a08b253dc5071b5d27f606c80cd14f5138e06382130ebe318c384816f09c626fa4ccc24517410d6e1ae835a928321744a0888e8903176c24046d1860a176c4cc84810da227f23d6c0590e511b3e331811b0f590b8e2db82e30d9d2ebe3428cfa8de31bc44aec2fd175d202e405895c856f125415b4c1d8ed2307264bc305040d26a6203848b0a8a0d144d44c958606324e09681568d73130435c4c8b89261152644c4b909661212187c4af061d20fe2678a608b2f165c41f4c878cda1bf24d4c9a906dd31d651a8c29818e286a17ac29f05f2211c62e82f910c20bf417c887105ea0b546144c5d84622afa17ac2f505f2218a62cc489106e32544be497789a225da625c297061130a63328c29106d311e0a884bf1995310e40b879f129927be2a282da91d3198447489ee988312fc1e84c298ee6307e08d8c1e92170c1446847e9868a0ff410685b312161fa43f6462585be189208bc4d1022d096631582589827199c1144701803a1c025fcc5bf0aed2fde2608d0897d704ec09b8484975f055c0aa848309822c8a50ac2d714291fc626786870fe12dfe126822883d307a40228c5916fb02bc58dc7250e952c361e08808960f144c6854af380fe01043e04aef89262982575c04319cd18ee0178d2a87c30d7403b421f8cc618ec10f83e095cf00ec6b74adf8de60b3c6a34ad999d2121255dc06f01c50fa61a2840507d11f7e63c8d590fbe038a4cccd4513312ad626784c295670bb42db86ce919713442d28d188e03140446544e7990a0f6462c84e70e0127be33086ce89030c1437584bd09820fe424081588e93132431f8748926f1bc448e40a38d2624da042c08501451de6293855f13dd19f621a822c8c0704840a8445f8d061904164821d0cc619f424f86030e1e201422f8cea8cfb198c15d8ca10cfa1de254cc6db04092a3e5bd8b7f0bd62df2538c0c10176283a15bc4df056d05c6285817094db28640668a6c930b12142b78984824b04940908306928b047c4a247bf89be1b4c3df4595881e15145c443cf8b2a34da0c2c01b030a0f3c0b74a3183c216ea50ec02b0229281e17c832480b71a14174821d00b620da502c745140313041d849fd9a121baa4fcc7df068527d604d80a1002927ce0968158927f0bb449f49ef99161c0246ac51311a91ca63948017111d1ca6394885693db27cc4f689ef048208cc56f49f393e627d458d823d160d27d611a8243161927ce5598ab5046e2aea4f7c9ed15b208ec57349ed848a08fc11c8baa8eaf189c317826883cb) (ReplayFast.packedGroup 6 0x694059ca5316ee01341d38b1d00360d8c1d68a830166033c5e780970e361c7c63187630a0636bc2328bdd0a160f7c5f24409955626fc59d43df84620efc5eb8b770b4a0f7c5f1852f0efa18ac3e289e287bf17d41798aaa875b2c741d383c7079a2f5c5e783670ec10d8e5298b77163a006c02683a717c232c43a0871f06c63314541436394a601345bb809f1556030c414434989ca25021a3c19716750c4639d87c8850f0a1c24242f783aa149c2a387bb0e990bd654683df13850bce0618cb883c701ec5fa80450759060e3e48b1c82331d0438f8c83155502ce541801916ee033c58e850d1aea025a054c35d084d012629680490305013655582f3016e0464054814b139e274c5bb804d03a6335c50384e5114e21fc17588370cca20546a588970916078c426811b0165078e301829d0282016c43b404d93a221ac0f181d903ce077c5e28b4f17c62cec4f3853b08e2120c096804c85e72ddc41480c715550bc66428c6e81671ebc1a280b285d713b444a82e910f5053e25784ad060a053a14dc29b05b20b5c431429b90ca0b9443d429585360b6416e887082e327845ee416582ca2194108882082cb083c1068824829f34243724119815205c405b88a3029604642728aab10fe281c44782d7178a0c144538665106e20543e68c5f112e05940398131029e294a08cc8a310d60464510888e8233228c4358d9712ba21fc45382e5106e1a145e28813023232740a08b7709460af20b8c8a3105205c4447821116ed05c60548a07114620a4435820f16ed05961ae80b700e6294c020814f02662ba4150823104ca09845f28b1d003607b40b8414f8e6a0592059c665106e20543b787af137a0d1c1a489bf163602ca095c4091079046617a85b117c62aac0a8812b03fe2cec0ef8b76815321743d6811910ba229c342814305de20d45e28813193a0af405482f310fe127455f40a9914e0bbc5e2814f10d62ddc0ea82811675029e05380a910cd046608c829504e21ef442e882910d6029c55542958232229442e829505ee24dc5e282eb10d50a5643f8d55157d046614a81191281053e1888bc506c60b9c442411985e20a5442e88a705de2f14342884d0232050c41a88131032327439982bd029e1294179886b03b22dda252c8a710fe30bc55f44a383b22aaa178c2f118fe21fc0b38abf0532087462243258e0a130a14dc86505da225214ac2fb10ba0c9445382ef178a1a1414a82f3053621fc24e8876852b0a54188432585e2217463f887f0f7a21ac14d8b7710ee255c0ec84a485e3217417d82f1114a0a5443f8d55053621da17dc7ad10b90bc642e894105e2229444c88a3109a050c34184a302322014397877516ee0c9416a82fb029e0af40ec886a8d37132c34d42f192820c944528899114e228c42e84a3100a23d467f82f110d60bcc43f4a67851232622b9c5730d2128a611e82728f5b052c3d6453f886614fa003ca2914ce08ec0034cd581e63592366c2ed0d99311635e82291759136e56184db1a1925ce3278972975306340d44ba782e606a249cc153127125e635486a5175217bc5d3496f96d208e4582459989a2166408b896112f2347436045b983060f7c2dc48ed9b2a25ba364c43311da1b24242426f84de1fca1bcc3790aa91dee3bd82bc9887311466a4b0d8f3e1fb2518c39d1286340205ac5eb0169202e264880a938714ac518467389de19ca1fbc2c307ed094e1298a5c917f006c613425784ae22fa281c5031b4d253e01a8b0c928b11f44a246cf891e1b3a0f4c07f03d1117e16b845e84bf097c4e1453f982a253a133c53f04ce114a4b2c0bd143d16de333896488c30c1418941ef8f021dd43cd8461057a07bc68142e38b6e310c1714a9f81fa2a7a4a1c4dd0cde250a687cd591ada0732681c39b1a052a7e09088f7153d335e18285cd19ad1fc660b86ea8ba71bb43f8449982421262189c3130ba525c61688c2112e134363a980e49a070ff46794cfd8efa265267dca6914591b362db8c430d992d9e0908b6682ff12bc260817e99ef12a425b83d699d705040a84ce78e4a02ba137c76b0eea09ba492c55312491df62d1877c99cb0c1463c4481860a1204241815699c31ab437f4ab58cda0c0c374c6e9156a1baa66fc7f70b223232532ca9714ca2d1266bc6e917ee1b9a4f3c9e70bc90f161db83c5098532fe008811f1a5132a6181894084df09bc0ea82b096cf12bc0a84adf8b4a32fa55ac6870dfd2ace6b881ca950f151416dc48b05b527e653e8a7301962a1a3edc7db0851104e20981171b162ad21f4cab30b6e02ac1f449598be22dc237ac5e90de9217e16b82c3043a217c18e488d82ce223242fc85f057523be04f895882f302840bc867891cb0f040e848758b9a0c14373432f91ca0cba2e5c87507ef0b1443c43f58b96106c1fa83f7097e23ba379c493027227e2338c6270ce1116e1228b6684e30b3c56f845b0de6166c35d851d039e027404c830f05260c946548167034a1af430c827119760c425a6c0430a4e353254acb4d03ce2a525d5c7250ec52b7e37982cf064a166c35d8167099e193c56f868b19ae07f45d5861899af0b2c0db81a301c532a637982cf0fe2059a653c2710bc91af626786890c921af248bc4d7122d2eae2a58cd2956b12f41f88cd28cd310cc55a42258cd20054112863295b7004400481149403))) (q (ReplayFast.packedGroup 6 0x2445288a70c8225b4387815316461fd426287690b0203fc12540098cc608741908323184a089c45287330e1e2e8c5ae84cb0e6a034c44c82f914fe00244fa4757904630bc40e4749891e24fa3a1c8a9110621e4617884e8e83220c16388728e6b21fc172886a8e67229416388768e5f2174452887f1aaa21da379c4cf0de50986130880e8e4704e43824721877e239238fc62f1b09056e42e815b109910ee5888239174505ee0e881cf02f610ea386c35712f517162498c550b3626cc32485c5099e1cc4666852d051206ec1eb8451134d0fe61ab84850dc20fe2367c2d30dfe012a34dcab303a11a0600a804700a10be617c8c788c6f048431b463d8bd62e3231bc1510d8e30c22c0c46f0cce1fba2bec17304d1076e17c88ab03b63672253c18b03f61fc20fbc20f03ed078e05e81e28827104c47943ab816e0eaa250c0b713f90c7e0b6831e879f05b41e7444582da1d5a1fec16d18f509a60b6826885a705b416943f589ea33f2196cd4106590e5e21b8cbe85db122422242d183f2331a166c67d195905e60b6817884bf0b0c50a416d85a205b2092c483024a1b92126c2d518a60a6a0fbc0ab03ed07c63eb838a82db22940b688a7059a1c8416681f1053a27f20f8c2c1059a223c16e8749113a0e2c40d8789102a1dbc3e68813116619840b6824d0bd202dc12f884d18361e6418e86370c7a150c17681d309ca23bc43f88990d321a6c293857d03e10bb612f884d02e60a4443f83090d3231e40be806b03510af620d80e684bf2d9c12f426785ba0bb2126c8a5049a05b4453424d91460b3412682c1111e0b7461c874910262274459825f0b02133444c425d895e32d2126c2cd111e2134451868105820b742478749071627bc44e8813112e22cc1338581113107be5688b85087a2e6a0edc4af08e21f7a0b6c29d05221cbc38f8c5d058208c40b9886b114a213443f829b091e198c40584a703b6228c37f820d18862c1412e824d0c7a05b456b8b690e7e00941108d6a83b721ac43f81610cc6202c44e815d10ba05cc16085e907ea0e5c44d889703b61c8c44c41db868a135c34186630236123c26581db09421ff436787af0f661e043ce87711a060c746d1869883b70ff40ed81ef0639076e0ed869903be07543bd8d0283b71db43b88c9d0e1a0af40ed894c8e5f317444747238842027c2ce84cd039a0a241ea4397892201cc6408553072e2e9a38fc71f18ba0c140aa81570982120c488471f853a1c7a390cbc3111d1c7e62e89408e372a4454e823915251c4e321888c8e13259450b44d58a5e0de206bc0bd01ae2aba0afc4d502bd0fa633083e88d9b1a1436647058e0a29c4536470581b2031c0698a0c85db0bbc17688ac8e0713c46ad47018e02034c06c8a128e0329e40668a3685d31a143ff415f85d2057c46342e985de0ba445a46df813a31e234cc66319b116062c0869a8c8f036c51d85b981aa283a1b2c0cb01ae28320f6c36b03da22fa143c3650b710a161428286833306640714547886a1a342a386e48203218408088468a8f137c36f85468c7f0c2463c45bb81f2089a2dccbd114960da45e345b199a618cc610458988f625022c2c5a119bd04660fd85711b25031608c8a64812f025c0628a3483e707cc2ac83468abb29ec02181ec8ab70cc462b45478986022c2f24183830631d2296c6e3132a3232062c0c516dd060e0c180c1152d14363438d508a0f0d7421641f5803607d453d45038c961712276c4af188111962328a6f01822842264c4a30d7d12962568c90894712b4683449d99ca1ca21d5c40f07550d961b28bc906d629221b2c36506ce2932232c0bb019a286a0b2c1fd062503160628a9680af059402b4409974a2c5411c8ae487bf138456c43c799d2056204bc0971496032c50d43ad90a6029c41043638d26160a1a3c52b0b710cbe019803b07ad077606c81b883371c24081418381b230a208cca9503b60764554410383c21c0a06ec5250a562cda059c35d0679025e06e80c3154501de29585bb03b9015e415886d04162242026c0c3042d012e02b80b317ae012c5bb804d074e2c7403b8bdd012e2a0c1e687c7179d02ce02b804b009a0f1c54183bf179e008c5bb83a70306323c3a0404b8096015e0d18056812f035c01087eb0a05012e5bb804b17c22f5c02683a701662cec04b8aaa81df157c0ea8d350e9902ce0ce8056812f17ec06581df04b6085c63e8d9e80ef069c02b404b97c22c740258a8300422ddc08c8cb080972f845bb8b1d0a0e015c02683a7139e274c01483c101c22f3c01381a717ba17e46588761065e1ce439f874306ba10e464287270e1616242c286930992156c2ae863f0d322f94402880d0cae2aac3da87a904622fd44738b3b01de040c025813100ed015e1d680b314a62ddc02683a703362f5c06e81c51506006404b871b0e260d8c5ee836b00ae010c1a3419b809a0e9c1df83c7179e2a0c00e80cf012e1c6c38b871f0f1e1c4c3b1870103362f721d6c0b314a62ddc02683a717c20eb45418019019e025c38d87170e421c7c38487130e161d8c1d3819b17ba17e46cf81970811066e39180cf00322aac020807b03362cec0ef80550426057405743ad96ee294c1d68bd701ba2f842fd804d013e20ac1b18620875b2f840598a5316ee01341d383c1179e14140d28bdd0bf22784323870086c7) (q (ReplayFast.packedGroup 6 0x1e3e30981d0811b02346ae81ca8d07225c44e88031149167e2788682814f02dc0534501803a14020f8c2dd03e10cde2cf833683c7077c0f14059801201623bdc02712a51c7e13f871e8ee318ac27d476189ba28c231fc0090c7d093612682ea8a8f199c2a3417f801205fa2dcc68712e505ee2cb817a86cb02841b2456380a200520dcc4fb130e005206dc0db0372158c2dc436582ea074205fc0db04da02fc1b28a188c7b165c27d854f0c3516862d283d28ac70d9440381b886cb201c1b2455d8a5e158a22dc04303e90f0e1e185f50bf630321e1cbff0bde30021d5c12d0b75099e09b813b0a7908ee1508139035108e6270863c8197112432b40bf819602fc50741938ee2064a0ebc0090e51070e2ae826705b2005c45741bd875606f4563823b15a906f611c845a832716840048ce103250206040816e83271c3c1e18193037a070c36a800904aa1d043bd876103ae2bec1228b5a8ec305b43b0477b8e1e1b540e183c304aa1d040c981bd02da002456281d70ec309e411385bb02a1075e36a876103ae0c64432477582da25d464d425598b618ac12a897502b11d06582899915ad1c3e00482fa8b63016442e45a18e1e0f0c0e186d50b42071a1e1c5b10786064c0e1816d001233844a087570e821b5416982950d662e0c13c85908e8300243a088a3041a223a3abc1530e891d060c9886a8b630a5c1e1c00919c200241e186b305a51686359816d0e82237a1e1c00907860b4a2c8cb05174208ec5b443c38eae04ec09b8193038605b436a800914ba1dd41e185910612055c3bd45918b2216842c28c8d090a14e42d84781964e2ee411d8c0e8eeb1b540b6867d137225a411d8a0887db13741f6475782da1bc600482a0878726ec4b5823b14150ed61e183b4844f05b407d822683271d040c946b792de2b5a0c9c7710325127e3788206807b042c01e440180122502125c66d0519064e0c98640838f127c58787571775064e35b824b0802070c0e386d500121acc2d086ad0eea1eac3bd88f10b62064c2ec8425085201cc071419380121b540e1824b0d6e1acc35687750ef6168447885b1032606f4102477b82be0c2c5f88b2104762eca3bac5a119f6161229ac52f0a6a080a3b6c76d163e08f4584476d848a08e45d846b78496070c0b680090cfa1dd41138229002603ec45d86310d6e1ab41d2830b0ed91dd6125877380120a5c4a043a589be16142ed83a48edb05b452e89c70daa359c0af876197e22c841228aec8eaf0914570472f90461d5c312c05b099b0484675440b88f6089a125c6410b421ab423080090daa139443f824b024205440a0888f0c4a229a125c16d0495100620088990e5e1d841fd859d1146101c4c0889a88031dcc414840b099a005c20684011146226c615885c88171cbc20588968e5f1dcc41444cd80121d843b9876d0eea1cbc266477590721034451472f914623344b0872e8ee70fec0e380e68ee300243b6c59b05a51d863b0800905a6169444c47618ec2173c1fd88a3081a071c3b1c0e710511d863a083ff0c821d0e2cd88a287ff22641ff889a8e831694320472f919e101c41c470f80123382384c831002e20e2378c28104091bbe08380148dcb2d0c57c823b1665005e4d780168dab05b443b46c3884625421fbcc8d0dc902b616983f70e8202b44494415914a0b1444742f991de228c36185a9082a0be2361c009111e23bc45188a7013e0b74073841f11d2225a2d7c009111d0c5644d8403112d0be645385af11350b9e18a82e70bf20be2125c24b10991a0e27a839f1a01193637c861c8a83150427d464180120b4a280c50106d22d3231ec12d126517de180881086bf0b7c1af43a5898631cc1d245f1891209ba2c0c9f310ed0ba60a182e88ac715c427d43eb98721dcc34c438f8dd60fac1c7455d84ce230445e44cd8d8620e2192c67d0649132e00d855c898b137421489f1095b12b446e84c50802236a262c841095b19342568407107912b632688d883e30b0c0f8449f9956328a221c4ad13690eb639685630c621b021d5cafd160608f45584387829a07a2137c21d0586190c4be826f18850bbe3308ca485d30bbc1748cf4808f011c1c342e785ce0be219bc4cf0c9e1b5419b85208713133c486432193922e7c60485fd18010c5618a8b89172617b45ca4315862a17dc2f88b98862b18f45c542f9862a17d42fd8c0485cf17cc2fe8bfc85571334577412b855620ec09588408157271c6278228814f0eb405380ab10b10b3e2678908858f12e4259853319a50aae1d588d70816236a14fc9350e12030c0678a728533299c0d942718bee2dc20edc4b919a614e41ef416796d20aac5a3415b947e031c50f40ad843a0b1c5d640098012059c1498299157e0a7c05682711aae123c39786f103b502b6190829f157e0a4c05689eb02b62132056c167099e0b3c1c4829f05320a4c42688a310fe217444c8c0302860be417386ef0f7a22dc43586bd0b42161405685d11135076e0ed874287130c84004809f059e16940e881a3013e038a190c8a50012059c14982991aae123c55f81db86420b1c341849f0e5e21fc0ed86630236087439a8ca086430e2443f42f9888621da125c87702b7092c43f4009852621fc55f8d57026200240ad89eb049730bc453400985320a4c43f8d5702360a4c2478abf02ce198c69d88290e5e) (ReplayFast.packedGroup 6 0x311c49883ff0582226c3c3886a815b0c8c16d86ff06f2115c6708111034a067c14b81a701590e9637682d285b7185c0d380e882230de419180930a8613e453486f90dfa1a8431981110aa60b6a1bdc64311390b6e12688a7112e1a1416d437986461aa41694315982a0c521a4c4e1090a1e2c1bd8d0c862b0d240e6431389c2185c37e8c8709aa341215fc0f51af10a2e0dd89951821049e09381210935095e19189fc84970a2c2dd41b9910e22343d88888829f1bac4d68c12819730944a0409381260a5c04984f30a9e067c19186fd0196319c073c9410eea04b412540cb956a2502049c5130a22143c28a84f302da0c8c150854f033e069c37f86af15de024c056c89d10fe228c09886d502da0b04447864312fa1fd43b4822913b206f45988a4504922edc108845a81271b5407f809281471b54049c88f113a190c18a403d807a2b7411f8b0a807b08d41198ab8806f053c1328657089e054c21984df04da00dc01e81cf182a00c40e5851d04ae065c0dc8201040a173436d86cf015a172a01ec14f04ca195c227843302a6137c01e8301060a0a8409c81070216028c60a89d5002a130c1de870d1ab900f6132814f0a2e35a43e183a5062500de01b8265029e054c47086570866113c0d78517191a011c0df803d1ad2032c26f80930f861f7c30389d50b4e0ed4073409386020afc150403d806e06fc132814f0cae113c3e280cb012633946b6802b007a1394150409384ca054c01b8517029e2384646804701260de41d2c6070dfd0de6132891f0e460a82023c1650dc500de0a78047034600dc0db8ce50147038c3828093903e2094051882c808f053c13281530cae113c065826d0e5a024c023891f0542042c24e40478e5a06bc0a782650cae113c06584df04da17340fe81fb07620de4150823b026e041c494804718450de6094824a812706bc0a981d10762027c1bc866d123e0c04094809286f310cc0a984df054204e409b8107121623b40a4870d011a130a1acc0150693022c62441b986022524094862b0495053e0a786ed0d4a099413681b9022604e409b813b052e09641a481cb03a200c44e58ce506b206a40fd81f910ee0e94451837916ea2dcc2f58b7086f31a9430289790632087443d43598f26137c288853311fa32341bc8cef0e510d260a782650372044c09c86ed032e00dc6728535036e081463382008373053c35386a504ca137c13684330c9e112432485b907620a8409c8137020e0d240cb8359039e06c40d78c8d03710d663278649145a06dc10243498396074404381b1002a13ec0c4835900a1053e132826d0d0e0d2435f844f0bee053c02583a590ee0b0c43d888d0ac2215a1a4c68704da354413286b10a2e16142308a2d0bae1f5435e897f14020e92136c6410d521acc351800904da0d243278649136e152c0d2878d036219c21a4c265022604e41a4826d0a620e5e071870500b50d2613680090c8206ec1cb426d8012190435a86a90d66099431a826d036a06ec0d883a908a2193c224864909f6131414b8348898b062c21982a1047604e409b85510a66038c4c184c48753044c14b83a88a6b038c39443a981fe223c44e831590fe1b544be8c1d0fe909b600486410d660994136831500620cae01b81cc862b044c08a80f5062a180c2d84315822a11ec394426d8012190435a86b30892343c3488139026e041c136800f11ee1edc394426d8892190435986b51a1e1a4408386490c9e00540c4826d145a0812136c0090892190435986b51a1e1a44083801503121c3414b81370272193c22884330d52074c4518575062a14d40d481c101c610ac1d48b3f04da2fec1958bf28a6b23f42aa84e1061614d22bac015026e15d2348c00904ca0a844d88ce3128119c632086b30ce114c632087bd0d521acc34a88510a62199c28881a509f606c4338c3970399173e1e18b9d173e17b45c8428d82520a321cbc6b30d520e5c30c819f04090e5e35486b30d4609942e485c30f1a044c6bc813b01ea17342e482970ce20e5c2e7865b8c060c2a2e7cccf0e510e5e2e685cf0b92180c492815f0616277c1cb46459aa216942514605978217e45df423796d608dc5af40b594b602d452c444584ce0bba117c269088a08ba2b2c69f0d2111de60b89dd191a1b8a177c3590d8d016e02d882e82a3137c0a9853e828715c42b281ca80b7054436a82c100b61cbc40f405b82a21b54160814300b6208a149c60505dd054614980cf852e27f2061c1730f76147c00481510d2610cc47d84b7086a11cc25484690cb606940d180c317f20e544c983bf08ee1d5443b864513fe248c47f89f7019e17e44154755904e227c108888c88ef1a4c37f89aa87ab021c00a4151886e10cc3aa816d0f7600ec08a88fb038212dc254819307aa0e0423b8469027e05423ebc4ff0a4e03ba3aac755086610d46c44755834a1eec21988fb097219fc0d187bb086623ec25b84a917f2264c3dd8009086623ec2398469072a107c1df8bf90dfe27ec50189ab1206249c2fc80cf1085030e2398469083e241a04ac1d9012a030c0208ce70ea91f1e00489fc8f7711cc23481a3034a0e4a3dac88f10521ebe10888a282a3002425d847702a22502370c6e113111eae13489ed10ed04360868c8a895b101c44d412b87f612b461f812a8ac711dc23984370ac51ea6236847100a1))))) (q (q (q (ReplayFast.packedGroup 6 0x39e5b98bd90be62f7a067c2a7055625fa056ca8f015a17e42f78be8815b09f45f340578abe0bda00bc473086a1502003c6410646001c10f80e7000f015c0568323019e06ac003801705d61b54160887b112a08740888836815b0c8c056800799260a040678c9305fe0a240da83230d421abc0038297025a13840b681a904f2053c0158a1d10dd053e07e89fd11ee2b0a02bcc950dda033c0da83230d5a1a8435786a902da001c15081211146242c4f382e7029e1b64145805702a208ec09d82d10659054636a8675037a10ac2168227128d053e46882a082170c140ab40eb8606055a067c163064603ac4fe80cf01d6042c0e08323000e250404c847b0ea62b0c5d4410b82da0c8c15040eb819e005c14b80eb05161b7c2c340eb90521bb43d786d50dda228c35786a902da0b0443f866305ae0c743c287cd12fa317c44e88970926054200bc8a70d0a0b7400b885d0daa0b0467a8813193a0a5c4ec84cd0575033e35686d5039a05a40758163002e033c453885d029e042c0f884e510d6082c55d805a82171b5416089d9021621fa0a7c8a70646005c42e86d5109a30bc43f89fd09ca0be44358899114e0c8c37e82bd11361b343618896819f058c07586ad039a1bb400b816906461b54160885d019e276443f824705ae198c3b387690ed61e0c3fa8c1f063a25f442687b5113a053c65940cf8dda228c35686a9000e1b540b68297019e10e432181131201033e426801710ba0c0c09686ed0d5e1aa40b6889d15ce1f64067410b906e1f9c40940eb8d5a0734075810b02c70c8c447410b82da160407f83230d5e1aa40b1884b101e061408541638d521abc07f832302c62274407818591de27f20b1c0ff113a033e45183230dfa005c35480cf10b903ae07580ff0d5a073419186a90daa0b0422b81630dda0a5c4478017030a21f4450862510b5061635681cd01d6058c37682970daa229c62c887e82c70a5c35480ff08ae05a419186d5058208f40c2816310f625f410e87f50ed209220c2c1ef002e0c8c37e885512160a6c0c241ef802e0b5c42e818582420c8c07f88a30dfa1aa422b86ad0d5e001c33a8c6503de319c145818505cd07be36a8ccf044e07ba11ec6a908ae22720f7c0ff0d9617e45c0823d16bd03ae15882b702421aa407f84570d5a073407582cd03de2272166c67518c9058e38986d481d703ac35480ff08ae0dec36a40eb829604c419186ad0d522d54545807d01a61f2c38b871d07b21cdc1f2816318160c645f78c670db6183c075805a856f0c8c17d42b18d5a073419181a301c627f2145c3230dda053a080c10110d1049e238812684fb17cc5f6425783fa0f1a129c2c31161092e2a2848b06d9053e37e86d90dfe1aa4003824b08ae0a5c0a785b08497092c073821f0497223c37e8303060a0b54101c6d510d621fc2f8889c829f124c2198121060a04e419680e3038206a2085c6ff0d421aa437e81a1086605b44248017108a053c531883f1aca0a9c093803901ea042c150414f90921bf400b884508e2055c00b884502da0c0c150410b898619b46828ce307be0fbc4c240cf8dfe033c18184e50d2610e4003868310d6151416c820d16f5033e21c887f0c821a4c36a82d70cc62734451873d0d0502b60b682a0808f1fdc023855d0512151a051c10b0ddd024e0378d48800f0c8c0038093014609e418f82270c821bb432d40a38146024c308860b000e0694191816d0c821abc35086ed015a0a84113860305f502b60b6867d04f602b406784e1062a082414483250365052616e838b02231ddc15840cf83560b0406780e7802e2172067c89505d2215a056c1cd0dbe0bea051c0ad0146001c19180cf02da0eac1138158815b024c3058617000e0c8c13c8641033e069c376805b061208140dd80be81470c8c3944093800e0c8c049816d0dfa054c051814f04f225d418f824b04a613dc33a8554814705b400383230dfe19f435786fd02a60684049852f0dae319c1668555034e13ec05185e1069e039c261838f01d205b433e86fd015a0adc4fe40e7812614bc2aa80070646068437f86af02da0b3405185e1069e069467086fd02a619f418a84bf01f6089c0a482b7199627f2051c1a50646338437f86af02da1bf40a980070cfa068404983150a5e155436b80a301f6089c0a4829704fa0c4c4fe834908da136a051c3230dfa069467086ff0d5e05b40a980070cfa06840498315034e14bc2aa8c670f7e028c65b83230126001c2978555015a338c39440ad82da0a8452e85bb0ce9028e0b6809f0e520eac0ac400781260c8c00386fd015a095c0738297033e044410181a702421bfc35781a106f2069436a8057037a03fc09d80a30f7210cc0838aef11fa0dd431b4203860a080a088c09301ce001c19186fd02da02b414b86ff0d5e33840888379034a1b542978c6719f615742aa81cd092a0544051829b0ed90546229815084af0c8c056872884071ba410181b11919001e05683230e521384308860b0c2e02b40888379034a0c8c04983a50df21abc350805b0daa069c2a584fb000e06f4323825711a63052003c0df01b2001a12bc6d5037a0a2c32340e784ae02b6088832302da0b6c37e80ad0542067c65480e6815b0c8c16d81a1012602b409c813b026e0ea447e88d301c50ea619182db015a04dc2a1888f0dfa005c451885d1216) (q (ReplayFast.packedGroup 6 0x1d7a020c00700822f6406880ed11de02e40e885530a9e342c5e58bd3149e0d9c58c80b7033e2ce402181e481db001c02081a717b101060038b730bd202dc55380411b46067459c4041800e293c0038aa7008202e458c801b16e617a405b8c2703da1cec5e9875d05e62f843078bde81a3001c30b8be08173001c05c800701a223bc2f480b7034a065c5ec8b390a022f2c3618c6881a3001c5b985e9016e06dc5a581a3149e001c0d2819717b22ce4293804303aa31c205cc1a3149d0246003835d06d20cf45e5408588f6100203ecaff04662d8a02dc0090dfd005e23a8016807b001c01e8408808f001c0e8403f800e072a00cc4931ab22512003c1650e1e016c0a4809d18f2006407f809100b61c3c03e814902da03f43a98155007e001c36a81c70d6e17a40a58009016e190435a80b905020a84098804703b201fc10b8bab015d011e02d8149003203fc387809101fa1d4c01f8193016e0214023800716ae28cc0fa8afa8173006407f809100b61c3c0a4816d01fa1d4c0aa80070daa1adc04c809d19d2027c0048085008e1a043d48343153e02e408081d903be2caa05cc16d05fe0a82048c05b02920274387816d18f209e4205407d80fa006407f870f000e1b5435b82550e8101f602d81490132027c04e801901fe1c3c0c9808502da001c0488757114601f413d818d01fa1d4a048c70f00b6052404c816d013a33a404f801901fe002404286d5054204fc660869d18f2121c24982d50172054c38786d5113a242c048886a817306e44484091841a09bc440401980321c3c003816d01721d5c0c9805b010a05940a4809d013e026404888a301da01f60968047000e01f40d480d10e0604542ef83c2822b109423d83e681a327a4340409180b6052404f809d0e1e064c0428007124a03b40d48b070bd209ac0c9805b016e0214023800701222d5c5198afb16a22cac28284cb01a20d9c5ac860d16a50246135819300b602dc0428007027602445358115168104ee52f8b3d022b0754021867a81db04b4140818d0fb90246282855f000e002402d80b70122160c34982d281231f4c3858c630eca1f2410b81d515f101f617f82008033006414b80b8803302e4135819300b60214023816d000e2b5c5a38a3f173a0bf400c81c10ea62c14076801b14f61ce45798a9a80330214003805b147e011c5a38193016e073453e8197034a01f400c8b2f172e02444968aea817302e40ca870f022a016a04ac07f012904560b68a5d0c82064c0048007054204ec301816901ea06146598114832b02e4004870f00b602140b6800705421a7456b888f06322bb40a9c603061205144bd87b6817305b40a9870f0326002402d80b7010a001c150813112160a6c05c8af51a3e2bb451286e3032a07d40b28abc832b00fc02181ff1581059602d80850382038a05cc70f010a016c0b681530c8202e40c9847b022b011c0b68d790656045205cc00902da0a8409088f7121613840c98047000e10cc4d98cb309261d446ca88ed093209d422284bf01c603a40a8857707f2027c2df8c3b0d91022e08782ab0229016e4148085000e016c06980b880b7016c0428007142e036453e405b8012070404580070daa1ca404287c702ca095435b8121027e124c68f8641032a0b540aa80c7104a016c50285290405065600386d5125e0c644474165801207043e3808b0e5204840c98641000e1b540b68169038e05644f289750da218c456f408b80121ca40c986410f8e001c04581690c05022e3e3813b00121ca40b6808b08f635e2045c08b00121ca40188c788117190432480090326234c39484e10d46070435a831518220cdc0b687c7014609b40908047000e022c502852d0b8a1b8419684850f16349411d408b8f8e002462540858012022c0ca89fd027a022c0da81651a421ca4014825501fa27d40428602836b068c0b280070daa071c0da81bb052e089c3018728837727f40dac08b032b0264037858915850596045813902da00244a0813908f613aa045c0470346022a0aac0070e361b520a4c0470117064c0e64047808e06ec04581a7072d022e045870f024204941054047811605240238121024b055c0fe89e6808f0494023808b036a002410f4125824a13bc0a481fb0bca003c0aa8194824b022c3208687000e00240a48165024a15c411e815513ce0c1a0aac2970115011e02381bb0012069c29a4047800e1904023819302d2180c0454047829215c43208687000e1ad42888c8d008d052600386410d0e1b9c0dd80090416069c0a48305053e038c3844149800e1904343808b0416069c3718d1f0c82001c00486870dce13a448c808b0416067c0d386e30cce11fc2418149099e1ee40838636829305b411481b5000e1b544bf81b30f261644372814903c221aa0a4c0070f021b52045c401000e05b404587570de1022e0458009080206ac36a82c1114e223c0a484e513b1022e045820b0a8621ac4268749114d022e20085e50016022c0aa863f0506279a105c193000e020630c88a30416302460385ef172d00860108080847b05b4003815307ed087e394806f0351082e4ed8b9d0bd617e45cf41ef89ee13cc669867e83db006c0f641bd96de25645ba418586120c2c1368a9e82d312bc35c416382721c020a8c6490c9e13ea0a7c5711065044608885fb04e104465e885f916dd) (ReplayFast.packedGroup 6 0x7fc0f080dd074e185400d85e9035603bc22781bb0a0a08f202bc1ad0372072c0c684ff00ad008e44b8c69084e08cc0ff83db0ab2037401181ad031a07844e1877f0e99008e03b82f503d6064a002c4510c2a006c3078047000a20a401180d9019a06d20ddc55909fe010c62683470e8e1b143e88363078d008e41481ad01a606ea002c5e9016e10842118c69112e08cc0ff8103035a06ec124836d00460012081c04302060724280824682070784178810288a303a404b8828889f06b40dc81cb0fae0632130c26304c1038e07187051051084e10985fb0bda0802109c2130381111664683c6842717bc10140df82421092064c0c904260702064c0df019205b221dc00f084910d66748424872f09fc134439186d2091a1bdc6a500b5084e063821284170dec1cb41ff83fe082c1b481f4846706e4119836904e90a1e1c88287112d10b62118896884b11ec66e40b5816a295a20ac1730de1104e02388e30259019e0338896869f0d3c44b43f18b720fc2205c59d0b4a0102076c2ef0769002600480ec819700240654037801200da11dc00904751026004864c838700240e1424d801209320afc00902bd0bae00482ea852b002414a440780121ba21fcc00918cd0fde0048c86834300240d043f18012256a1f7c00918a10f9e0048c2c87cb002443d43dd80121bf2186c00906190c260048308860f0024183430b80120c2a1ecc0f512cd0f1e00486f88787138420042a98c520f0c31082a90c390f0e004869f0df1030e21980c318c90ed600488568763002444a43af80e2225a15cc5030571095e2b8825703650eb61c88896842f12ac25e8216856701d444b40b18012166c2e6891d0fee33341598851016219ac25582a109f606c423b43ab81a604ea1d4c8a508be21fa1d2c00908290e5e0b88615050d0e3e3cd87970fca26a21c5c00911150e260048848870f103c475437b8c22184c1214379838206b41b3824686db09241d781ba86cb0024432434980121b3a1a1c029005a011a122c0091116101c44841df833a08120a6c1df048a0532120c24103d90cf600484a0848709540a7836702c90906120823f15ed07b659481ed04862af2027c123009d0a4e244829285bb002416e888e85df00243d64237846e2e020f7c67305de028a003c00703dd06f600381bc850f001c1434337800e1322088c007022108de0038236865b001c322432b800e1eaa0a1c00702850c96003878e8647001c1b2408d800e023204bc007012d05ee003817a863f001c3474315800e35420b8c00702e10c4e00386788623001c465430f800e19fa181c0070e610bee00383ac85f3001c1c440ab800e02aa167c007059d0bde003869a85d3001c390404b800e012a062c0070189060e003818285b7001c23242d9800e143206ec00701b90b4e0038cd082ff001c0bf42d1800e104a166c0070d79097e003825e839f001c0e742cb800e0c3a160c0070ba50af600389ec8577001c4f142b7800e1e8a159c0070b150ac60038d8a8557001c16542a1800e34c214dc00718790a2e00389548507001c6a14281800e270213ec007122509e600389c484eb001c59b4271800e2c5a137c007177d09b60038aa084d7001c5de4255800e2f3a124c0071491091e0038b6c847b001c5e44233800e2cd2113c0070d81087e00386ba842f001c35f4213800e2a8a105c0071799080e0038bd48403001c5ba41ff800e29420fac00717b507ce0038be283db001c58e41e9800e2c4a0f1c007144d077e0038ae883b3001c5ae41d5800e291a0e8c00717a1072e0038a4c8393001c5b841c7800e2cb20e0c00716dd06ee0038a108373001c51541b5800e29da0d6c0071469066e0038aa48333001c5374195800e2d220c9c007168906360038a2e830b001c50d416d800e2a5a0b4c007150505960038bd682ab001c5ee4153800e2cea0a7c00714a505360038be48293001c555413b800e2dda098c00719a6163c65e412d800e0722076ca2d01d90466003839d07e205442cc4101800e040421d8ae2822b027c3e3410182022adc11a8b08820308fc66d40ed991a1ba2073c5d11315034604f81d68173169401f40b18d1a16da057c04503e5010600486f68037006c020882880ff01ec02281df16fa2fd2020c00716e6031c553402786ba0aca00dc007004e2c6400d804101ce07445ef8b730bea2f4c4a78bcb154e067c59c828f06221d1a020c0411145009e00380271672001c00d80b9000e2a9c00d8bdf0a562dcc05b825a804f0664003801b034a039c003801b17be2dcc55380b7036e0f745a5401b800e009c00d81971671009e003801b167204640e5401b800e2dcc553807f015e2c640e581d1013e02c4271801b004e293c6c88bca8163001c18c8be1178207f40a740af834a01fa048c5110ee101fe0038aa716e6077c0228bd917ea1d2c39280b7015e2d2c03f80b107b6149c0f481cf039600cc642875b0e2a1d1c6358041070e2f0406880e1149e2f8436d809f042606b40ae855700021774277809081a3001c5b9804101d902be0038b7317b201040688a4f015e0384076cbd30bfa228a057c00716e62a9c5fa874b0e4a077c0228041016e2a0403d81e3015e0f6c0a68bc103fa178c36d8be081a3001c0298b73154e2fd43a3873b01c606dc45f8b1881730694073400583c21c6410b80050336))) (q (ReplayFast.packedGroup 6 0x16941e28046802711ac234862b09a2169418f80ab0b3e31840088013001a08a428882b10a3a0cdc05c809f036602040fd80b68453169432c8297088e045419b418f89a216940038043043e08a41f083bd00ca0f7423686170c1e063a1f0c5a5043e010c1f083e980460f721f0c4d10b4a0bec5318007045a003411483bd06660c4404f83db852e0cf21e1c38b07620fa41b240b783520a5c05b43bd8b4a087c02183bd0c2e0f721dec1770b4a0ba429041df938e3184008835b03bd084e109801a875f11ec074805f00290e9e6748c250fba019c10c4397835e23221b1c4ab097a089a152c12306c502c637680b080ef20dc40a876f054a01dc34c4395880a226a1c9c1c5060d0e461df80b2871b00fc1e6812c870b18844514087810e2322172c2e511450b9e173861b11450e0e0948362869f0e741a74381982a232204acc8d0129042e085830519d90dfe04e80e286fb0d544514377813e024a1bac09f067d01a62ce88a280bb017403480de86e7146c1994363838e1212180c12b06a604fa17cc35107b905fe26781210f7231dc249843308ae2bbc52e817f0d0e010c53482f901660d8c032417f82fe180a146c66d060225240c3862b051908666748015038e08621b6c1d704fe1152115c62f04550d8e0e280b4869f0d3c1f940b7816e0f82054c0b701510d7605b8506867702dc19d4359816e10a2074c0e9105109d613a882884c309844144355885a20a2039c07310510186030882886a70ebc414409f813e20a21a8c42110510b9620d882881c30384414406b80d620a202fc05f1051026604c8828813b0274414405d80ba20a2034c0691051094e17285f080fb01f40e0422f85ae094a0b3c397045d02f60b3813a80ff02f403f433789a20cda1a3c6290ac906d625481b4867f169427e433b86ba10aa19ac35d092d0cce1ae833e86630d7419d4307872a225a17ec38d112d0bde19a889685eb104444b42f1882e225a15ac37f112d0a3e1c0889684ff0cc444b4275883e225a130c419112d09061c18896847b0ddc44b423986ea225a11bc373112d08ce2a9889680e701cc44b42258a9a225a100c549112d07b6199889683d70df444b41e1870a225a030c061112d01b6036889683af124444b41c786a6225a0e2c351112d06ee27c83f4826f11ec31b407b86aa2642022c04500f61f0463640e58bd2016a037c06f105101de2a1817d0351010e26885a50085019666981c480b301941e18065082a00ec28f8d8f032e31a40618071038e334c072869700e200ec06188fb18d2147c6c7806504c2069420a81c719a606ec40781510c92308407282cf0922075c23f837301b6305409b801500b221740a280fd0ade0fbc30d807683af12441ca848507ee108c414853f0e09071e47d806518d212440618239080106ee47d803b0a3e363c130806518d212440618707054e0bf40dd893319a608940e2cc21044d0446088801a82bf08d45b141378a7e1b4434f8d6481cb11f40948c1501c5036e06d809381ca20a2032c071007623ec6348093092201943a8813f002a0484071812f8132075a05ac4df0cd61212049c8fb18ee31a40388093032e04ba049c8fb18ee00ec28f8d8f18d20a5c383835d018601c434980a3034a065c09b80e3038a06dc04c843b0f220bec10f82271052015c0af84b30d12334c1a88beb131202d443b80d9046d01d60d0866880e3024c038807518d101c6049802f00e201d46194019886611f400c811f06b20732038c09300e22dfc09c845680e3024c01781c700e20bda0e3c0930de633c2049c1c7034600bc04982f683bf09fc49041c78c7601cc3e341bb99aa203a0dac4b701860f4202bc0570615064e1df8638831b101c1ee418989ae2c3423340f3836203ca097c353025e1b1c378414d83da09040a640c181b2030454d416d8b3605cc2a5816d0ca1059605b81d68257125444b410997220c6c0b240f3825a00fc27884f509f2050c09580f30212165c3be8c21192e0634070805b031106360a181df01d204aa0c4c2b51a3e1002084c12b028604b410281890326050c23d818c81e704b40da8109002200c40798193028610940c6c30b040d042601f812d036a03d42b384370ad2137c26184f509f20ef42cb8c2109a604240c683488373113415141b5828604b40958205031306243a9412b807e164c01f858d09f213d4610805b007e1634414856902861f6c0958195955e031c5c841938286127a0c6c4f909ea3084399416d836200fa0aec28f165d024e0238093007e021c0428ac2824b32ec200410399d20492049c047013e00fc043809281bb122444e409583f2129a03bc6eb07b9015e54c830680ab0e4c44b4023883a225a000c1a9036e071400d8023000206a40e2801b105217e406c81ca8003001400081a880871a1c1134001816e06dc0e2809f0036228c00080238392071c0c9877902d900062fc81cb04ea06540cd80430abe36c404a84e702ba1c44000805506ba0074634823c800b17a4228860f000a02dc2108423112e06a4634823303fe037408181ad04b60612002c1a9000a20a40da802300ee03640db818c804706d42288829000a185400d860f0bd206dc011835d01b2015a0dac451000a185400d860f0bd206b40e481c7040206dc0c981eb037503be0d68391039101de00284510782107444b82330c1e) (q (ReplayFast.packedGroup 6 0xde2d28001006e228c08880c310ed00de0d285a50646228c0118037011e21dc00084d1008e01ec04d840f056e268403e89a303822bfc288862b016a08fc6c686590a661124566408f8422083c1b2407b806e026c26885a5056e0004112807b0f260aaa03dc4d10b4a05442ad8cf8806f169407c85a5064618d4011887711460004268807b08860f441ce839f0742023c2a1851108ba1fcc47a80ab034a084c161838b048a2ebc1d8828d006e271c01e40ab8a220c542978cc30ee20a3436d85af04be21fa047c5a509a20f441ce863511460b9c2d4808f019e0eb2047c5450b2a117410887f30ff60e3c1c5407b8b4a0c8c01188a30002146c03d82e7011e0ccc3248a2d07ba0e1a047c5a5064602ac00082e70a36008c13f867319a60c5407380b9011e068c06c824503b9039e0d781fd074e03b2047c51b04fe19cc669831503421e4c3b885a500020b9c4518111150a008c43b84d1039e023c1dd84c3057e0364122815f14e903662ed83dc8157169400088a30222022e161887680f7146c2d2802310ee228c00081a5034e03cc03d85af0586084a03dc52f1b1a1dc404b834f058609142ee80370079008e2d2809f0046015e0d18046804700041bb401385660e4a000c00100ae13441818351004618d41ed81308003022c43b80570002004c26885a51146036418f8315097212cc34482bb0156009c2a284a3013e026c14c833b00f621dc32c85af0a220b0c0aa407b842e193c03d82ce81570364009808b10ee0aec18a86890972015c2d282f5015609fc3278449059e128c11281c50252028404082b3021e14dc36940d981161694023809f01b20f741ed808b0b4a011c1db809b013e0ba402b8001002613443788c8b0f26039c236812b067634540d940e79a420bbc4fa80fd10b903662688057011616940238323013e026c1db82e903421a7c43b80011396130c15f89b10c92193c22480a3052e04e41ee8635035600dc451873501ce0cec0e380550a8611743f9875901b2084417040d9871607dc1b240cf85660cf2045c001036e068c07140758256124c199405780ae010c2d283e9043d015e2d2821f00860be443b830f096612e42d282d30086001c000801309a2015c15e807505320ba4191808b0022087c1ee86170a4201940c580b7047501d617480ce80af16941b18043000213440db832f02ee0c441998057035e01d422b833c80eb0a5415382970612058a02bc00709a205dc032830f0966000425c85a505a60a640c58877043e010c1ee861700e900062d280010086087c43b83dd0c2e036405c400183be041c19e887701721474091867319a60c5432c8627150a000402b861701b104c62458bb50b5e19dc3f985bd114d03660cb8075834616bc161800480af02e40ba84d119a6251418a810700ea06841ee833b078a12141f683570dd627d40cb8297028a015a000c5a509a202e403a81230262147431a867319a6048c03a8315066a11ac23481070172004c2d281cf078a21dc15f818f1146151409e8197000206ec11a8a4301b22d920ddca2301b22b3a0c7c33509a20c0c18a8487017204f40cb8297000a2ed433b87f311ea0bac1618cf5076104c628e8673039e363430b82828247048c249818e82471694091883f0782073a091c123032e02e2091c43301721474324818f00ea13440ef809b07821154051806302621a7c09181070c6a0fec02881ef06ae05440dd85a90c1e228c2a2846308ba1e743f187fb0caa1e5c10889a9071504c60918315026212cc29e81ee83bf16940e7418f867a041e2d2809f039d01d605c8275004601d40eb827f107e147432481070262068c094410787ba068419e81d704fe20fc34f84d106da10cc2d282b3020e04a40a881bb073e1b5c1eb82a513e904a60e2822500a903ee690833c81f3010c1ee821e80eb008c03a88a3017216940e78877032e06940d1800101870b0c2d740758172169418a8d3f043d004e26885a500260bec1b6818f00ea19f4009802305ea18ac055c31509660b642d2831f09a219643398511186e020203ac01300ea04ac19e827480eb063c34f8013004601d405581a10cfa0f1203ac5a500ea011a05ac0f90252366a03ac013031e13442d28075016a0f5c13f8a40816b01d4061818f0a3a004c011862b09a20ecc1cf83a109f607141ee8a41016a35b422a812904b1030e26885a5096e030c1eb4075831e1a7c0098023076e02ac03a8a408157028404d84bb096a03ec6cd89f507ee0e0a009c18f195e004c0c784d10b4a02ac25c84b30d161a1c1a382fb138e318407c887704520cdc22a809f05620b4433981de8563228c19d89430ec2024428e854502aa2bc411f8b2484531694055818f18c203e44e3868b0d0e0d1c009862b0a3604c4163866f191214e404040ab831e02ac1d982290cd2138413cc773138d08a60c7851b1a5d02ae009818f09a208a40c7872d056221dc4518315031e06843c986731482151404880ab129609e411f895e8563004c1a882b107b62632158c18f0b4a0ac45208047078a138438742b189a208a639684548027063c31583fb09a211a4009869f0452196424982b101f6230c4bb8399077a0cf41a843bd8c6a228c1ee854508ba1fcc3cd889b077a0fc44e343bd91460d141f185b310d50ac6630818e8453063c009869f08d611a428e8caf0157) (ReplayFast.packedGroup 6 0x640fc8305025a0e3402d81470132022403e81f9001e0e34065803f060a138433485a7033e0f1c30f407d8316061c0be8cd3114a067404b8733058a0a7403e405b806a02cc00688c9012100660068c79006a00bc380809280270034007805901e60b540c3818b05d632343f8400f8a32144c173400d80260324006804f012a0bc41bd804f03d60a3c009809505e2016c17b8019001a08dc06d843309ba31e4007844d024e0f9c242405b877e0d8400c8013009e0a3c0f5800f8cba0cf2006c01302ca0efc007836103260a8c0278095051e1374009823703d6016403d805b001a121202dc927019a240a006c00d067a0a7414b887704560aea007c04f05ee10cc04a83bf00b6004c15a8237051e07ac02c80a509ba06a44648285001e0e8c48240a5809e004c147829e812b013c1478013077e029a046c32b02ce18bc116405b80b2016c0d88013009e0ad414781a9011a025428c80c8811b016c027828f056a01640d481f91256004c06482eb037e1c0202dc01300b2016c05b80c106b213742ec803f025a032c28c808d006a10cc6c780a4819700fc151812c8183182401f40b780b2016c009804f046e0a3c01f812d006a23243d080a786b2185405340a599a60e02046c5190b8d01ee090833c80b70efc1e081cc80330594009c04f04c209d41aa82b5046e0a3c0f580590352004c28d8707019e0d04219844b00f600fc4ce808100b6194c34f81a1050a1bc41808d21003101ee027828f00b20ad40d4827500261c1c1aa80cf06f6012c28d834100f621dc15d827b138d01ee32983a48027013c14780cf00b202340098269009e0a3c15a829d03520d540f580e300f614641518a631b1e02161d2834880f700fc052807a8027013c1478059056a0234127829d03520d5407180990026012c042803912ce00540f68191059e0e92009c03900b60f740098687016e03d41ec8015032225c205bc03902490236027828f00b20ad40d4835504c209d411b81eb064e21dc07180350132023405b89cb018200fc4ce80810196016c16981a100b60f7434380ff17d6197c17686691139032e200847b021d030601a89cb10ee0a8c0dc80c105360a2c065840108f63592065c26700b6004c61040c1854600d44e5862304f6361438f88bb17d6068416640b7806a053415e80b7007e0a8c53186ab00b502de4ce80a518f2100468f818c809f016417480d901be032c0608059016e0324059851b06560cc42198809016e011c07081a9014a31e42008493042a347c3a8804f0029037e02c80df006a04b206fc0b7007d036e14e833c81b300bc067c03501c502d6005800f019e0cf2021c05b07ba02d402140cb8016032a067c0df02c903060608039019702dc02c80cb0132011a065c0b70191030601c80b70182032602c82e9010d030601c80b700b203041e0894f01c20cc4059803f035213c40d981f9122a005405180ca818300e405b80b980b2011a05bc519072102d628d83730166194c0004087808e00fc01a8086815308941c94027804e06f42fe85f503e901660d180a902e6016402d8197034a1ccc00240ab932e0c8445140a982e60164399804a814f03040ad403d890a130c36e803c80b3000402c40918ec6026423d80e900c2005203ec38907620fac1f2407b98f2100203ac09f0ec50196451805b064100f63168572807707541b4826a806f02a430b8054804f06f40e885f30405004e53483dc802305dc0234001806e00442a580010026169419f803700220e8427b84ef039e329c1734013800200dc008898f09de13442d2809f0142009c100803d07a200ec009833c807b00440008037131e009c0e282010b4a0d8c1dd867303ae0bf2013c037000200442d280a1013e13bc2688303072a01943398a8505520cf44a28493004e172429b8539007a1212032c037013e0e54050809b002213bc26883030002169418784430a960b9c2e4853700fa076c01dc0750679009e2a582e6802321dc00084d10b4a0044003830f06c60b4c03284a508860dd419c851f0a26026c05c82e704ae0bbc06482c30769004600085a500f600442d0833f073e05441b9803b008d004603d803709a20c0c43b80010b4a027c01382e70022050c2e085c307860b0c0d1809680fb070c053830d155900f627080a7127500462d28001004e0b9c050809f00f6134401b830302a20dcc00881170bcd004643b891b072a00f45208c61138e004413d80b6807b0dcc2d782c3050e068c19e81390079009e01b851119a60c54305802700fa16940d8899480fb00dc2888cd3062a182c03d80a1013e134418180010b4a02440a8811909f60ccc31383d109da12c403e80a1013632ea03ec511150a21dc0d2833d052e0934185810115b60d6c5f54027806e144466983150c1601ec2d2807d0156134401b8303061a070c43b80010b4a0e7c4ca83d1036e009c13c810080fb1444542807b0b4a01f4055c1a5055501f6270809f000213442d28793073e167c1e88145004e111c07d89f480f700dc11980370002169403d82e70b86054403e809f0b4a000417380ab017207ec06781a8815701f4050809f006e169400086210d3e13440da833d056604ac4a283ad060e0eec23c84c3057e04fa03ec0010b4a011c0d180da80f7134401b830300021694173807b069e179a03dc00109a216943c9827f19f1)))) (q (q (ReplayFast.packedGroup 6 0x140078017005a31e200bc047025a15ac0208c9f021606ca002c00506fa03a2002c01d000a005c00d802f04a9006e000801a802f0004002801d002e006e0278513003e02ca00bc5af0636005c0074005803a003c2d780050636008c00bc035170d001600e8005048e07240d6804f06d60702002c5af000a05c40aa814f009e0dac08440058b5e0c6400e800f000a008c12480b7002e006c0cb81ff03d229ec39d826d0eba0bca011c04f01d1007600786c5064e008c01f804301de005c0b880b703fe006c2ac8505008a072c00e819b03ce0134002875f032e318c0b78270808b0c9c0b880ef0a4a0da40028197030a078c0f3893c808700fc193800f0b5e0c6c013803580da00d201fc5af0a8600bc01f831b147e0d9c084804300ea2e7c2828559058a160c3e78a9b033e32140ae403f805e0c9c00786c5048602dc021801b03e605240cf80af02a500be03380e8804716bc18b831902760de403380ee803f0274049400f914e00042d784d911321c3c16e800f11360e6c01184e510fe20dc3328813102a205c40c87950e561dbc3cf802f07f60df46798345129a16a42da803f00b2014c070805d109a046c24689bd06be1ecc09a8221121e007c02240598002008c2d784e510fe20dc4098819102a1e543b784d90cca00bc1be88170f3e2264007889b07360fec679894d0b5216d401f881b0f121a1416e847b01c602740038099197600542578141122e217c44e8877021a213408d89bd063a05f41d287a90ca620fa01fc00106fa327434285af09ca21fc007889b05ba226401f80e3013a001c04c8cbb095e050448b822f113a21dc086884d0236096c4de403f868a0fec43f86650296136402980e100ba213408d848d137a1ecc1b7807f063609f2017c00109ca21fc007889b113216bc074805d109a046c017874f068a12343d982810636267a017c0e90ec600a4048402390d6198400085af113200bc171889b001f0b94007806b00be008a017c37d00e603a2011c9a5084900660378400801f0b940744003875216ba000c03f00ca003c000800700b2000c1c68019035e00bc081400180460004001806507a60394034402380ca000c01189f900c60302007c08f00060194007408f800203940018023012e023c5c8409780ca025c04d8a890bfa29f204dc0d5004501960018097013601a41c280650002028436d83c68137026c050c03f014231e204dc0650002000c01180c9013612b40ca409b807e026c0508003073a231421a40c98db61bd2032c003012e0b9c034800100c9025e011833d034e0004452800300460a7443b85af0592025a060c001074a04ea031c00301ae008a02ac1c700a9000e00080230182000c399818280070324001809b0142018c00a811f004610940b240c9822a000a000c0010183036c011400f801e228a032c5e900c902fe2f4818c816302c445140bb8bd20d7201bc037114502e62f48d8c800b001445140b78416228a05ac2c1114502ae15c88a2815317a41a440a7864a228a052c17b1145027e18988a2812b24e4451408990ea228a043c5e907f102162cb88a280fb0f3c45140758df6228a038ca55114501b637688a280cf185c451405b8c2a228a021c60d1145010630388a28077173445140118c3a228a004c5e907b9000e00185a30021000e00180090692008c19e8165001a167412e86028013008c19e8003053a1cca001c003001a169426883d70512073a001c00d004600ec2d2800106220cb412e8cf70006192c2cf804107ba002418281648083003401d85a509a2349c12e8001004605e465d8164807f0594011403b80460594011803f01c6011c2ce80410676010c672803a8083120401dc0410075010e036833c807f00340118173007e167412e81cf035e1ccc65d802d05b500fe0ba8ce500821ccc01ec3ab02d100ee01d8a9b017629f201dc0d3018e29ca011c0750076008c2d2809f001a0c441318046807701d41a88084806b0b14452401782e21b6c00b4027970e28fc1b48b96802f00ec1374013802616ba007c59d001d004e106886a801f02e41e940078026082401382ff060a004c006800f00b203cc00b81a900fa00d401e83cd01360f2c1dd8563007e010c2a584090c7a00040b680068087228c02185ce807f33a42708241015208e410c8145186900f600b807d006a003410281af11920eba00bc305001a003c02c80f3005e005c219803d1b2201c401f80b3082604b40eb823d0c3e06bc22283de807b069c00682e7081602aa00bc02f09c20034007805901e6032c6cc8333068206bc173801703c208f403383c9077216946748015028a00f2013c013001a003c0138087005e0ccc02d408780b206a403e80d111a901f60068059008e01f4096402780260034013808701a20062043c059004e0034102807d010e03a203ec1bf0031009e006800f005e009c059805b85661002013c05900b6011c006832704fe16742d28981114622940d380270e660b14148838b07ca0d1420186630495016e006803f079a069c173403f805e003400780b300e60e5c1024013801a003c02c805b007e07e4096838d0166004c03980b51191004e01f8013001a016c0fc800d00b204b4097838d030204b202dc035005e006201fc00d007e081c0df819f05cd00fe006819d003302fc049401380260034007805901e6) (q (ReplayFast.packedGroup 5 0x1cfc3938105006a01cc0998a3e8043007410f8ba1037e23e42858a7d00f2008200dc00b003a0ff409680cb013a02f407b82510baa227200ac84d00170bbc014885d0016226c019803b114e242c435400b8242002c23d81570c0612fc00e8001001a006c03780e3013a00541ab88b900a200fc29d80270542011a014c29d003a006c1a9812b10ee030c03484cf052e2174005812102fe0c043dc80290146071c021819f026d01ae130800080d3012c00380dd10ba227414b890b0c861cd443f800300cd009e01385ae800b0624002404f809e1a0a033cc430b5d019648b80048077001401d85ae806b00d40024063887e0012019c033000900c6018800480c31fb4002402f805e001202fc329000901761cd800480b7131c002405985be16ba02bc2d70b5d01560b085ae801300242d740018b5e00043b182ef10ba027404c847b002a358465d40539002120c333815918420b2a020c6850081002e00581210875013e349801c8087018402a402782e20c6c013401d8b5e22941628042803716bc000c001067a229c00e81f112c500060b28c95067a007443f801b000204ac14e82b310ee275c10e82c303b1006e19e8005003600740e0829d0115004e10d857d10ed000e0098002809b02fc0014001800202ec00140478172000a022c00300020ffa021c0a9000501065438002807f021c001403d8862000a01dc7e9000500de0568002806b15b400140338a46000a018c371000500be2bd8002805b15fc001402980021c1a011c5ad0005007e2d58002803b0844001401b881a000a00cc5ff0005005e2a28002802316cc001400f8c02000a004c20d0005001e0048002800b000444c40038b5e00140018007074a003c1e3803d0009003e0008165067a048447b88c90052060a003c001000a059419e812111ee000c4538743000e23241a18031027e124c44e829312c5001e00188a7000a027c003817310ed001e0f882c301a6031c0cc4003801e001c09080eb0006001c2d78011016a21fc435889d04a6258a008c0070b5e0ea44b14007867a0012001c00502ca02c40038877012a000a003c005000e01ec00b400780020c142408011000a00ec2608147028a1bac237847f0cce19ac00380a5010a23240148033006200dc079808d05ce144427d4017860a0562008c00f00e202241828bf6801f0594002c00f00320012007c005001e16bc00b801b058a0b0c45288770e8601f405580110102068c07080a68037005c002819d034e04ec0a981551b46052200bc005001e01b42d788a5058a005c18286db00361d8c02d8056803700a423d805f10d60f540624017800a005c0148c78802f) (ReplayFast.packedGroup 4 0x7400a8027004a123c343887f0236198c02b800100ce306c3f987f50ed61e9c13980c3055e0ab443b8005001a227401880650041003600e8653001d001600e8025064e00340318b8f0ca62272000c02710fe006c3878057004a007c002800d007200045bc8ce511361b6c43580111719001600e800b002a007c013887f091e015c00986350cc60094343800f113a044c217805b00620014035899b048e110444d824f0f4a01740418b60801f00742678a61044e075c2bc80170059001600a800b091e009c43f870f004a10bc21c805f0226360c035889b000a21ac1828c2519ca259c01580e2800b0054331811b03a60044002800f069a150c0b980730352306451e81e51601007e005801d004e21fc00d870f00ae004c31a8025159a2b2400684150de21b6c182845915962ac41188ad310d62274284877b0046007c08e4013802a18d443f802501fe04cc009876b0fe600f4039804f147610f40068a388027005407f86350cc6046c1398a290025009e0058c950801003e00787e10fc61e6c3e687f900c100961fd800100890086035889a80370074010801b0e1e14a4182866b00a5008600e800b0d0e1d14200401b8e6a002c378801b00062e0a00dc01d001600540b982310d0e000c582801b004218d41f7826516d22b5c078802502d6))) (q (ReplayFast.packedGroup 2 0x1600e80150036001402686670cd6197c000802710fe000c610811b00ae00dc2a187990fe61dac13b817d0411001600085a9000a005c00185db002a00040048027004a123c43f889b0236198c02b8cc90fe61fec3b5879b0fca09cc13b806100320d2c0248747044600ba002c073001610041bf8c788003) (q (ReplayFast.packedGroup 1 0x8c43784001802a0154000800310ee229c43f801500b201040b9807300ed000e148887701860004003804a8003005402a800b0002001400183050801) (ReplayFast.packedGroup 0 0x580030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21704 : (runProg 6 (evenMask 217) (s21704,get4 s21704 0) p21704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h64 h71 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4169 u14 14) u48 48) u78 78) u112 112)
  have u81 := (R (R (R (R Z4170 u14 14) u48 48) u78 78) u112 112)
  have u33 := (R (R (R (R Z4171 u14 14) u48 48) u78 78) u112 112)
  have u97 := (R (R (R (R Z4172 u14 14) u48 48) u78 78) u112 112)
  have u86 := (R (R (R (R (R Z5097 u14 14) u22 22) u48 48) u78 78) u112 112)
  have u29 := (R (R (R (R (R Z5143 u14 14) u48 48) u78 78) u93 93) u112 112)
  have u60 := (R (R (R (R (R Z5184 u14 14) u48 48) u78 78) u112 112) u124 124)
  have good : Claims4 f s21704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1195 u71 71) u88 88),Z6696,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2053,(R Z7841 u64 64),Z2053,Z2053⟩,(R Z2865 u64 64)⟩,⟨⟨(R u1 Z211 1),(R (R Z5134 u14 14) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1391 92),Z7005,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u107 Z2239 107),(R u45 Z3108 45)⟩,⟨⟨Z475,Z6024,Z475,Z475⟩,⟨Z1616,(R Z7431 u88 88),Z1616,Z1616⟩,(R u49 Z2525 49),Z3317⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6416,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1876,(R Z7665 u88 88),Z1876,Z1876⟩,Z2748,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4754 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1266 29),Z6758,(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2091,(R Z2892 u88 88)⟩,⟨⟨(R u86 Z292 86),(R (R Z5182 u14 14) u78 78),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z7138 u71 71),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u45 Z2308 45),Z3188⟩,⟨⟨(R u107 Z545 107),Z6092,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1658 92),(R Z7467 u64 64),(R u92 Z1658 92),(R u92 Z1658 92)⟩,Z2574,Z3380⟩,⟨⟨(R u84 Z1025 84),(R Z6470 u88 88),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1925 109),(R (R Z7687 u64 64) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u86 Z2778 86),Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4894 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1325,Z6833,Z1325,Z1325⟩,Z2177,(R u60 Z2959 60)⟩,⟨⟨(R u16 Z358 16),Z5550,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1519,(R Z7214 u64 64),Z1519,Z1519⟩,(R u109 Z2327 109),Z3209⟩,⟨⟨Z618,(R Z6160 u71 71),Z618,Z618⟩,⟨(R Z1782 u97 97),(R Z7563 u64 64),(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2626,Z3495⟩,⟨⟨(R u86 Z1138 86),Z6577,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1982,Z7772,Z1982,Z1982⟩,Z2816,Z3767⟩⟩,⟨⟨⟨Z174,(R (R Z5102 u14 14) u78 78),Z174,Z174⟩,⟨(R u92 Z1347 92),Z6869,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u43 Z2216 43),(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z392,Z5956,Z392,Z392⟩,⟨Z1580,(R Z7247 u64 64),Z1580,Z1580⟩,(R u109 (R u107 Z2421 107) 109),Z3255⟩,⟨⟨(R u16 Z794 16),Z6332,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1841,(R Z7636 u88 88),Z1841,Z1841⟩,(R u49 Z2694 49),Z3548⟩,⟨⟨Z1155,Z6632,Z1155,Z1155⟩,⟨Z2012,(R Z7793 u64 64),Z2012,Z2012⟩,Z2836,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z6710 u64 64),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2061,(R Z7847 u64 64),Z2061,Z2061⟩,Z2869⟩,⟨⟨(R u65 Z227 65),(R (R Z5149 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1397,(R Z7030 u64 64),Z1397,Z1397⟩,(R u60 (R u43 Z2245 43) 60),(R u109 Z3137 109)⟩,⟨⟨Z495,Z6044,Z495,Z495⟩,⟨(R Z1620 u93 93),Z7436,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u49 Z2530 49),Z3322⟩,⟨⟨(R u84 Z968 84),Z6432,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1880,(R Z7673 u88 88),Z1880,Z1880⟩,(R Z2760 u22 22),Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4763 u14 14) u48 48) u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z6787,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R Z2099 u112 112),(R u113 Z2924 113)⟩,⟨⟨Z309,(R (R Z5192 u14 14) u78 78),Z309,Z309⟩,⟨(R u29 Z1470 29),(R Z7142 u71 71),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2314 109),Z3197⟩,⟨⟨(R u107 Z554 107),(R Z6100 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,(R Z7488 u64 64),Z1742,Z1742⟩,(R u49 Z2587 49),Z3432⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z6488 u88 88),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1955,Z7702,Z1955,Z1955⟩,Z2787,Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4911 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1329 u28 28),Z6849,(R Z1329 u28 28),(R Z1329 u28 28)⟩,Z2197,Z2978⟩,⟨⟨(R u16 Z362 16),Z5692,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1532,(R Z7230 u88 88),Z1532,Z1532⟩,(R u45 Z2335 45),(R Z3232 u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6208,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u43 Z1793 43),Z7600,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2660,Z3501⟩,⟨⟨(R (R u86 Z1142 86) u88 88),Z6588,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1986,Z7777,Z1986,Z1986⟩,Z2820,Z3795⟩⟩,⟨⟨⟨Z178,(R (R Z5109 u14 14) u78 78),Z178,Z178⟩,⟨Z1358,(R Z6873 u64 64),Z1358,Z1358⟩,(R u107 Z2226 107),(R u107 Z3041 107)⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z5976,(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨(R u29 Z1585 29),(R Z7264 u64 64),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u49 Z2496 49),Z3262⟩,⟨⟨Z883,(R Z6346 u64 64),Z883,Z883⟩,⟨Z1853,(R (R Z7642 u64 64) u88 88),Z1853,Z1853⟩,(R u113 Z2713 113),Z3564⟩,⟨⟨Z1160,Z6648,Z1160,Z1160⟩,⟨Z2021,Z7809,Z2021,Z2021⟩,Z2840,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1221,Z6722,Z1221,Z1221⟩,Z2076,Z2877⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5153 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z7052 u64 64) u71 71),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,(R u107 Z2270 107),(R Z3153 u93 93)⟩,⟨⟨(R Z507 u78 78),(R Z6056 u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1624 u93 93),Z7453,(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u113 Z2550 113),Z3351⟩,⟨⟨(R u84 Z972 84),(R Z6448 u64 64),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1886,(R (R Z7677 u64 64) u88 88),Z1886,Z1886⟩,(R u86 Z2769 86),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4779 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z6812,Z1307,Z1307⟩,(R u45 (R u43 Z2114 43) 45),(R u113 Z2937 113)⟩,⟨⟨Z323,Z5235,Z323,Z323⟩,⟨(R u29 Z1474 29),(R Z7190 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2319 109),Z3201⟩,⟨⟨Z565,(R (R Z6124 u71 71) u88 88),Z565,Z565⟩,⟨Z1768,Z7520,Z1768,Z1768⟩,(R u113 Z2603 113),Z3464⟩,⟨⟨(R u86 Z1072 86),Z6520,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1967,Z7710,Z1967,Z1967⟩,Z2796,Z3721⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z5042 u48 48) u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u92 Z1337 92),Z6853,(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2201,Z2990⟩,⟨⟨Z366,(R (R Z5779 u48 48) u112 112),Z366,Z366⟩,⟨(R u86 Z1563 86),(R Z7234 u88 88),(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u109 Z2363 109),Z3238⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z6296,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u107 Z1818 107),(R Z7617 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u84 Z2670 84),Z3519⟩,⟨⟨(R (R u86 Z1147 86) u88 88),(R Z6598 u64 64),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z1990,Z7782,Z1990,Z1990⟩,Z2827,Z3811⟩⟩,⟨⟨⟨Z185,(R (R Z5114 u14 14) u78 78),Z185,Z185⟩,⟨(R Z1382 u28 28),(R Z6895 u71 71),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2230 107),(R Z3047 u124 124)⟩,⟨⟨(R u1 Z414 1),Z6000,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1591,(R Z7286 u64 64),Z1591,Z1591⟩,(R u113 Z2507 113),Z3299⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6368,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1863,(R Z7655 u88 88),Z1863,Z1863⟩,(R u113 Z2720 113),Z3578⟩,⟨⟨Z1166,(R Z6672 u64 64),Z1166,Z1166⟩,⟨Z2043,(R Z7817 u64 64),Z2043,Z2043⟩,Z2846,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R Z6736 u71 71) u88 88),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,Z2082,(R Z2888 u88 88)⟩,⟨⟨(R u86 Z276 86),(R (R (R (R Z5167 u14 14) u48 48) u78 78) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (R Z7112 u71 71) u88 88),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,(R u45 Z2297 45),(R Z3181 u64 64)⟩,⟨⟨(R u43 Z519 43),Z6072,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u16 Z1633 16),Z7457,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2554 113),Z3373⟩,⟨⟨(R u84 Z1018 84),(R Z6466 u88 88),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1890,(R Z7682 u88 88),Z1890,Z1890⟩,Z2774,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4863 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,(R Z6822 u88 88),Z1315,Z1315⟩,Z2155,(R u60 Z2949 60)⟩,⟨⟨Z354,Z5254,Z354,Z354⟩,⟨(R u29 Z1488 29),Z7196,(R u29 Z1488 29),(R u29 Z1488 29)⟩,(R u109 Z2323 109),Z3205⟩,⟨⟨(R u92 Z605 92),(R Z6144 u71 71),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1776,Z7535,Z1776,Z1776⟩,(R u113 Z2613 113),Z3488⟩,⟨⟨(R u86 Z1128 86),(R Z6530 u64 64),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1975,(R Z7731 u64 64),Z1975,Z1975⟩,Z2809,Z3737⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5066 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1343,Z6859,Z1343,Z1343⟩,Z2206,(R Z2996 u124 124)⟩,⟨⟨(R u16 Z370 16),(R (R Z5818 u48 48) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1574 29),Z7239,(R u29 Z1574 29),(R u29 Z1574 29)⟩,(R u45 (R u43 Z2394 43) 45),Z3244⟩,⟨⟨(R Z776 u71 71),Z6320,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u107 Z1830 107),(R Z7631 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2682 49),Z3536⟩,⟨⟨Z1151,Z6612,Z1151,Z1151⟩,⟨Z1995,Z7787,Z1995,Z1995⟩,Z2832,Z3818⟩⟩,⟨⟨⟨Z194,(R (R Z5125 u14 14) u78 78),Z194,Z194⟩,⟨(R u92 Z1387 92),(R Z6974 u88 88),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u107 Z2235 107),(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R u65 Z446 65),Z6008,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,(R Z7410 u64 64),Z1606,Z1606⟩,(R u113 Z2515 113),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u86 Z926 86),Z6384,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1869,(R Z7661 u88 88),Z1869,Z1869⟩,Z2734,Z3593⟩,⟨⟨Z1185,Z6684,Z1185,Z1185⟩,⟨(R Z2048 u71 71),Z7834,(R Z2048 u71 71),(R Z2048 u71 71)⟩,Z2853,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1196 u88 88),(R Z6698 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2055,(R Z7842 u64 64),Z2055,Z2055⟩,(R Z2866 u64 64)⟩,⟨⟨(R u1 Z213 1),(R (R Z5136 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1392 92),(R Z7008 u64 64),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u107 Z2240 107),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z480 u14 14),(R Z6026 u64 64),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1617,(R Z7432 u88 88),Z1617,Z1617⟩,(R u49 Z2526 49),Z3318⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6420,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1877,(R (R Z7666 u64 64) u88 88),Z1877,Z1877⟩,(R Z2756 u22 22),Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4756 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1267 29),Z6759,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2094,Z2893⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5183 u14 14) u48 48) u78 78) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1467 29),(R Z7139 u71 71),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R u45 Z2311 45),Z3191⟩,⟨⟨(R u107 Z547 107),Z6094,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1664 92),(R Z7478 u64 64),(R u92 Z1664 92),(R u92 Z1664 92)⟩,Z2575,Z3382⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z6472 u88 88),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u109 Z1931 109),Z7697,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u86 Z2779 86),Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4899,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1326,Z6834,Z1326,Z1326⟩,Z2178,(R u60 Z2962 60)⟩,⟨⟨Z359,Z5571,Z359,Z359⟩,⟨(R u29 Z1520 29),Z7225,(R u29 Z1520 29),(R u29 Z1520 29)⟩,(R u109 Z2328 109),Z3210⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6168 u64 64) u71 71),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1784,(R Z7566 u64 64),Z1784,Z1784⟩,Z2628,Z3496⟩,⟨⟨(R u86 Z1139 86),Z6580,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1983,Z7773,Z1983,Z1983⟩,Z2817,Z3774⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5103 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u92 Z1348 92),Z6870,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u43 Z2222 43),(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R Z5960 u71 71),(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1581,Z7257,Z1581,Z1581⟩,(R u49 Z2490 49),Z3258⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z6336,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1847,(R Z7637 u88 88),Z1847,Z1847⟩,(R u49 Z2700 49),Z3550⟩,⟨⟨Z1156,Z6636,Z1156,Z1156⟩,⟨Z2017,(R Z7795 u64 64),Z2017,Z2017⟩,Z2837,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1209,(R Z6712 u64 64),Z1209,Z1209⟩,⟨Z2062,Z7849,Z2062,Z2062⟩,Z2871⟩,⟨⟨(R u65 Z237 65),(R (R Z5150 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1398,Z7032,Z1398,Z1398⟩,(R u60 (R u43 Z2250 43) 60),(R u109 Z3139 109)⟩,⟨⟨Z500,Z6048,Z500,Z500⟩,⟨(R Z1621 u93 93),Z7438,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2531 49),Z3328⟩,⟨⟨(R u84 Z969 84),Z6436,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1882,(R Z7674 u88 88),Z1882,Z1882⟩,Z2762,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4764 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1304 u81 81),Z6797,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2100 u112 112),(R u113 Z2928 113)⟩,⟨⟨Z310,Z5223,Z310,Z310⟩,⟨(R u29 Z1471 29),(R (R Z7144 u64 64) u71 71),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2315 109),Z3198⟩,⟨⟨(R u107 Z556 107),(R Z6112 u71 71),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1754 u33 33),(R Z7500 u64 64),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2588 49),Z3434⟩,⟨⟨Z1042,(R (R Z6490 u64 64) u88 88),Z1042,Z1042⟩,⟨Z1956,Z7703,Z1956,Z1956⟩,Z2791,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4915 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1330 u28 28),Z6850,(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2198,Z2979⟩,⟨⟨Z363,(R (R Z5756 u48 48) u112 112),Z363,Z363⟩,⟨(R (R Z1545 u14 14) u22 22),(R Z7231 u88 88),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,(R u45 Z2337 45),(R Z3234 u64 64)⟩,⟨⟨Z724,Z6214,Z724,Z724⟩,⟨(R u43 Z1801 43),Z7601,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u84 Z2661 84),Z3505⟩,⟨⟨(R (R u86 Z1143 86) u88 88),Z6592,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z1987,Z7778,Z1987,Z1987⟩,Z2821,Z3799⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R (R Z5110 u14 14) u48 48) u78 78) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1360,(R Z6880 u64 64),Z1360,Z1360⟩,(R u107 Z2227 107),(R u107 Z3042 107)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5980,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1586 29),Z7267,(R u29 Z1586 29),(R u29 Z1586 29)⟩,(R u49 Z2499 49),Z3263⟩,⟨⟨(R (R (R Z904 u17 17) u20 20) u22 22),(R Z6348 u64 64),(R (R (R Z904 u17 17) u20 20) u22 22),(R (R (R Z904 u17 17) u20 20) u22 22)⟩,⟨Z1856,(R Z7652 u88 88),Z1856,Z1856⟩,(R u113 Z2714 113),Z3572⟩,⟨⟨Z1161,Z6656,Z1161,Z1161⟩,⟨Z2025,Z7810,Z2025,Z2025⟩,Z2841,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1222 u20 20) u22 22),Z6723,(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,Z2078,Z2878⟩,⟨⟨(R Z270 u22 22),(R (R Z5155 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R Z7081 u64 64) u71 71),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,(R u107 Z2272 107),Z3158⟩,⟨⟨(R Z508 u78 78),Z6065,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1625,Z7454,Z1625,Z1625⟩,(R u113 Z2551 113),Z3353⟩,⟨⟨Z980,(R Z6452 u88 88),Z980,Z980⟩,⟨Z1887,(R Z7678 u88 88),Z1887,Z1887⟩,(R u86 Z2770 86),Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1312,(R Z6817 u64 64),Z1312,Z1312⟩,(R u109 (R u107 Z2129 107) 109),Z2942⟩,⟨⟨Z325,Z5237,Z325,Z325⟩,⟨(R u29 Z1475 29),Z7191,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2320 109),Z3202⟩,⟨⟨(R u16 Z576 16),(R Z6128 u71 71),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1771,(R Z7521 u64 64),Z1771,Z1771⟩,(R u113 Z2604 113),Z3465⟩,⟨⟨(R (R Z1094 u81 81) u93 93),Z6524,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1970,(R Z7711 u64 64),Z1970,Z1970⟩,Z2797,Z3722⟩⟩,⟨⟨⟨Z141,(R (R Z5059 u14 14) u78 78),Z141,Z141⟩,⟨Z1339,(R Z6855 u64 64),Z1339,Z1339⟩,Z2202,Z2991⟩,⟨⟨(R u16 Z367 16),(R (R Z5791 u48 48) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7235 u88 88),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R (R Z2381 u78 78) u112 112),Z3239⟩,⟨⟨(R Z773 u80 80),(R Z6304 u88 88),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z1819 107),(R Z7622 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u84 Z2673 84),Z3521⟩,⟨⟨Z1148,(R Z6599 u64 64),Z1148,Z1148⟩,⟨Z1992,Z7783,Z1992,Z1992⟩,Z2828,Z3813⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5115 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1383 u28 28),(R (R Z6900 u64 64) u71 71),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2232 107),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z6005,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1603,Z7288,Z1603,Z1603⟩,(R u113 Z2508 113),Z3305⟩,⟨⟨(R u86 (R u84 Z920 84) 86),Z6372,(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨Z1864,(R Z7656 u88 88),Z1864,Z1864⟩,(R u113 Z2725 113),Z3579⟩,⟨⟨Z1167,Z6676,Z1167,Z1167⟩,⟨(R Z2044 u71 71),(R Z7822 u64 64),(R Z2044 u71 71),(R Z2044 u71 71)⟩,Z2847,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,(R Z6739 u71 71),Z1254,Z1254⟩,Z2085,(R Z2889 u88 88)⟩,⟨⟨(R u86 Z283 86),(R (R (R (R Z5173 u14 14) u48 48) u78 78) u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u92 Z1451 92),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u45 Z2298 45),(R Z3182 u64 64)⟩,⟨⟨(R u43 Z522 43),Z6076,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u16 Z1639 16),Z7459,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2556 113),Z3375⟩,⟨⟨(R u84 Z1019 84),(R Z6467 u88 88),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1892 45),(R Z7683 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u86 Z2775 86),Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4871 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,(R Z6823 u88 88),Z1316,Z1316⟩,Z2174,(R u60 Z2950 60)⟩,⟨⟨(R u16 Z355 16),Z5257,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1489 29),Z7200,(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u109 Z2324 109),Z3206⟩,⟨⟨(R u92 Z607 92),(R Z6148 u71 71),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1779 u97 97),(R Z7538 u64 64),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2614 113),Z3489⟩,⟨⟨(R u86 Z1129 86),(R Z6532 u64 64),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1976,(R Z7732 u64 64),Z1976,Z1976⟩,Z2810,Z3756⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5067 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u92 Z1344 92),Z6860,(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u43 Z2211 43),Z2997⟩,⟨⟨(R u16 Z371 16),(R (R Z5828 u48 48) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1575 29),Z7240,(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u45 (R u43 Z2395 43) 45),Z3246⟩,⟨⟨(R u16 Z782 16),Z6324,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1833 u97 97),(R Z7632 u64 64),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2686 49),Z3545⟩,⟨⟨Z1152,Z6616,Z1152,Z1152⟩,⟨Z1996,Z7788,Z1996,Z1996⟩,Z2833,Z3821⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5128 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1388 92),(R Z6976 u88 88),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u107 Z2236 107),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z449 65),Z6016,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1607,(R Z7422 u64 64),Z1607,Z1607⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z3314 u112 112)⟩,⟨⟨(R u86 Z927 86),Z6388,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1873,(R Z7662 u88 88),Z1873,Z1873⟩,Z2737,Z3596⟩,⟨⟨Z1187,(R Z6686 u64 64),Z1187,Z1187⟩,⟨Z2049,(R Z7836 u64 64),Z2049,Z2049⟩,Z2856,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z6700 u64 64),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2056,Z7843,Z2056,Z2056⟩,Z2867⟩,⟨⟨(R u65 Z225 65),(R (R Z5137 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1394 92),(R Z7021 u64 64),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u107 Z2241 107),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z484 u14 14),(R Z6032 u71 71),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1618,(R (R Z7433 u64 64) u88 88),Z1618,Z1618⟩,(R u49 Z2528 49),Z3319⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6424,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1878,(R Z7669 u88 88),Z1878,Z1878⟩,(R Z2757 u22 22),Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4758 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R Z6763 u64 64),Z1296,Z1296⟩,(R Z2096 u112 112),Z2916⟩,⟨⟨Z305,(R (R (R (R Z5185 u14 14) u48 48) u78 78) u112 112),Z305,Z305⟩,⟨(R u29 Z1468 29),(R Z7140 u71 71),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2312 45),Z3195⟩,⟨⟨(R u107 Z548 107),Z6096,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z7482 u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R u49 Z2576 49),Z3388⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z6480 u88 88),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R Z1939 u97 97),Z7699,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u86 Z2780 86),Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4904 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,Z6837,Z1327,Z1327⟩,Z2179,Z2965⟩,⟨⟨Z360,(R (R Z5579 u48 48) u112 112),Z360,Z360⟩,⟨(R u29 Z1523 29),(R Z7226 u64 64),(R u29 Z1523 29),(R u29 Z1523 29)⟩,Z2329,Z3211⟩,⟨⟨(R u109 Z657 109),Z6184,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),(R Z7569 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2645 60),Z3498⟩,⟨⟨(R u86 Z1140 86),Z6582,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1984,(R Z7775 u64 64),Z1984,Z1984⟩,Z2818,Z3793⟩⟩,⟨⟨⟨Z176,(R (R Z5105 u14 14) u78 78),Z176,Z176⟩,⟨(R u92 Z1349 92),Z6871,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u43 Z2224 43),(R u43 Z3018 43)⟩,⟨⟨(R (R Z402 u71 71) u88 88),Z5964,(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,⟨(R u29 Z1583 29),Z7259,(R u29 Z1583 29),(R u29 Z1583 29)⟩,(R u49 Z2491 49),Z3260⟩,⟨⟨(R (R u16 (R Z799 u14 14) 16) u48 48),Z6340,(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R u16 (R Z799 u14 14) 16) u48 48)⟩,⟨Z1849,(R Z7638 u88 88),Z1849,Z1849⟩,(R u113 Z2708 113),Z3551⟩,⟨⟨Z1157,Z6640,Z1157,Z1157⟩,⟨Z2018,(R Z7796 u64 64),Z2018,Z2018⟩,Z2838,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,(R Z6713 u71 71),Z1210,Z1210⟩,⟨Z2065,(R Z7850 u64 64),Z2065,Z2065⟩,Z2872⟩,⟨⟨(R u65 Z239 65),(R (R Z5151 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,(R Z7033 u64 64),Z1412,Z1412⟩,(R u43 Z2251 43),(R u109 Z3143 109)⟩,⟨⟨Z501,Z6052,Z501,Z501⟩,⟨(R Z1622 u93 93),Z7442,(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u49 Z2532 49),Z3337⟩,⟨⟨(R u84 Z970 84),Z6440,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1884,(R Z7675 u88 88),Z1884,Z1884⟩,(R u86 Z2764 86),Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4766 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1305 u81 81) u93 93),Z6800,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R Z2101 u112 112),(R u113 Z2930 113)⟩,⟨⟨Z320,Z5225,Z320,Z320⟩,⟨(R u29 Z1472 29),(R Z7146 u71 71),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2316 109),Z3199⟩,⟨⟨(R u107 Z557 107),(R Z6116 u71 71),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1755 u33 33),(R Z7503 u88 88),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2591 49),Z3439⟩,⟨⟨(R (R Z1065 u17 17) u22 22),Z6500,(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,⟨Z1959,(R Z7704 u64 64),Z1959,Z1959⟩,Z2794,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4916 u14 14) u48 48) u78 78) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1334 92),Z6851,(R u92 Z1334 92),(R u92 Z1334 92)⟩,Z2199,Z2982⟩,⟨⟨(R u16 Z364 16),(R (R Z5763 u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u86 Z1556 86),(R Z7232 u88 88),(R u86 Z1556 86),(R u86 Z1556 86)⟩,(R u109 Z2360 109),(R Z3235 u64 64)⟩,⟨⟨(R u16 Z732 16),Z6216,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u43 Z1802 43),Z7602,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u84 Z2664 84),Z3506⟩,⟨⟨(R (R u86 Z1144 86) u88 88),Z6596,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1988,Z7779,Z1988,Z1988⟩,Z2822,Z3800⟩⟩,⟨⟨⟨Z182,(R (R Z5111 u14 14) u78 78),Z182,Z182⟩,⟨Z1371,(R (R Z6889 u71 71) u88 88),Z1371,Z1371⟩,(R u107 Z2228 107),(R u107 Z3044 107)⟩,⟨⟨Z406,(R Z5984 u88 88),Z406,Z406⟩,⟨(R u29 Z1587 29),(R Z7271 u64 64),(R u29 Z1587 29),(R u29 Z1587 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3292⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u22 22),Z6352,(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,⟨Z1858,(R Z7653 u88 88),Z1858,Z1858⟩,(R u113 Z2718 113),Z3574⟩,⟨⟨Z1162,Z6660,Z1162,Z1162⟩,⟨Z2028,Z7812,Z2028,Z2028⟩,Z2843,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3883,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1223 u20 20) u22 22),Z6725,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,Z2079,Z2880⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5156 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u92 Z1445 92),(R Z7098 u71 71),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u107 Z2277 107),Z3176⟩,⟨⟨(R Z510 u78 78),Z6068,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1627,Z7455,Z1627,Z1627⟩,(R u113 Z2552 113),Z3357⟩,⟨⟨(R Z988 u81 81),(R Z6460 u88 88),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1888,(R Z7679 u88 88),Z1888,Z1888⟩,Z2771,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4822,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1313,(R Z6820 u88 88),Z1313,Z1313⟩,(R u109 (R u107 Z2140 107) 109),Z2946⟩,⟨⟨Z326,Z5248,Z326,Z326⟩,⟨(R u29 Z1477 29),Z7193,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2321 109),Z3203⟩,⟨⟨(R Z589 u28 28),(R Z6136 u71 71),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1772,Z7532,Z1772,Z1772⟩,(R u113 Z2605 113),Z3471⟩,⟨⟨(R u86 Z1126 86),Z6528,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1972,(R Z7722 u64 64),Z1972,Z1972⟩,Z2804,Z3733⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5061 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1340,Z6857,Z1340,Z1340⟩,Z2203,(R Z2994 u124 124)⟩,⟨⟨(R u16 Z368 16),(R (R Z5797 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1572,(R Z7236 u88 88),Z1572,Z1572⟩,Z2382,Z3241⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z6308,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u107 Z1827 107),Z7628,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2675 u124 124),Z3524⟩,⟨⟨Z1149,Z6604,Z1149,Z1149⟩,⟨Z1993,Z7784,Z1993,Z1993⟩,Z2830,Z3816⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5117 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1384 u28 28),(R Z6905 u88 88),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u107 Z2233 107),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z437 65),Z6006,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1604,(R Z7289 u64 64),Z1604,Z1604⟩,(R u113 Z2511 113),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u86 (R u84 Z921 84) 86),Z6376,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨Z1866,(R Z7657 u88 88),Z1866,Z1866⟩,(R u113 Z2726 113),Z3589⟩,⟨⟨Z1168,Z6680,Z1168,Z1168⟩,⟨(R Z2046 u71 71),(R Z7829 u64 64),(R Z2046 u71 71),(R Z2046 u71 71)⟩,Z2850,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4733 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z6742 u71 71),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2087,(R Z2890 u88 88)⟩,⟨⟨(R u86 Z285 86),(R (R (R (R Z5178 u14 14) u48 48) u78 78) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z7127 u64 64) u71 71),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u45 Z2300 45),(R Z3184 u64 64)⟩,⟨⟨(R u43 Z531 43),Z6080,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z7460 u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 Z2557 113),Z3376⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z6468 u88 88),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u109 Z1918 109),(R (R Z7684 u64 64) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u86 Z2776 86),Z3683⟩⟩,⟨⟨⟨Z87,(R (R Z4878 u48 48) u112 112),Z87,Z87⟩,⟨Z1317,(R Z6826 u88 88),Z1317,Z1317⟩,Z2175,(R u60 Z2957 60)⟩,⟨⟨Z356,Z5276,Z356,Z356⟩,⟨(R u29 Z1490 29),(R Z7201 u64 64),(R u29 Z1490 29),(R u29 Z1490 29)⟩,(R u109 Z2325 109),Z3207⟩,⟨⟨(R u92 Z611 92),(R Z6152 u71 71),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1780 u97 97),(R Z7551 u64 64),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2616 113),Z3491⟩,⟨⟨(R u86 Z1130 86),Z6572,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1979,Z7769,Z1979,Z1979⟩,Z2811,Z3763⟩⟩,⟨⟨⟨Z172,(R (R (R (R Z5068 u14 14) u48 48) u78 78) u112 112),Z172,Z172⟩,⟨(R u92 Z1345 92),Z6863,(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u43 Z2213 43),(R Z2998 u124 124)⟩,⟨⟨Z372,(R (R Z5843 u48 48) u112 112),Z372,Z372⟩,⟨(R u29 Z1576 29),Z7242,(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u109 (R u107 Z2419 107) 109),Z3250⟩,⟨⟨(R u16 Z783 16),Z6328,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1837,(R Z7634 u88 88),Z1837,Z1837⟩,(R u49 Z2687 49),Z3546⟩,⟨⟨Z1153,Z6620,Z1153,Z1153⟩,⟨Z2006,(R Z7790 u64 64),Z2006,Z2006⟩,Z2834,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5132 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1389 92),(R (R Z6981 u64 64) u88 88),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u107 Z2237 107),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z455,Z6020,Z455,Z455⟩,⟨Z1608,(R Z7423 u88 88),Z1608,Z1608⟩,Z2522,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z936,Z6392,Z936,Z936⟩,⟨Z1874,(R Z7663 u88 88),Z1874,Z1874⟩,Z2742,Z3599⟩,⟨⟨Z1189,Z6692,Z1189,Z1189⟩,⟨Z2050,Z7837,Z2050,Z2050⟩,Z2859,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3874,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z6708 u64 64),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2059,(R Z7845 u64 64),Z2059,Z2059⟩,Z2868⟩,⟨⟨(R u65 Z226 65),(R (R Z5148 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1395 92),(R Z7026 u64 64),(R u92 Z1395 92),(R u92 Z1395 92)⟩,Z2242,(R u109 Z3134 109)⟩,⟨⟨Z489,Z6036,Z489,Z489⟩,⟨(R Z1619 u93 93),Z7435,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u49 Z2529 49),Z3320⟩,⟨⟨(R u84 Z967 84),Z6428,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1879,(R (R Z7672 u64 64) u88 88),Z1879,Z1879⟩,(R Z2759 u22 22),Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4762 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1301 u81 81) u93 93),Z6784,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R Z2097 u112 112),(R u113 Z2921 113)⟩,⟨⟨Z308,(R (R (R (R Z5186 u14 14) u48 48) u78 78) u112 112),Z308,Z308⟩,⟨(R u29 Z1469 29),(R Z7141 u71 71),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2313 109),Z3196⟩,⟨⟨(R u107 Z551 107),(R Z6098 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z7487 u64 64),Z1731,Z1731⟩,(R u49 Z2579 49),Z3417⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R Z6484 u88 88),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1943,Z7701,Z1943,Z1943⟩,Z2781,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4907 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1328 u28 28),Z6848,(R Z1328 u28 28),(R Z1328 u28 28)⟩,Z2195,Z2971⟩,⟨⟨(R u16 Z361 16),Z5671,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1526 29),(R Z7227 u88 88),(R u29 Z1526 29),(R u29 Z1526 29)⟩,(R u45 Z2334 45),Z3229⟩,⟨⟨(R u109 Z659 109),(R Z6188 u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1792 43),(R (R Z7577 u64 64) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R Z2651 u20 20),Z3500⟩,⟨⟨(R u86 Z1141 86),Z6584,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1985,Z7776,Z1985,Z1985⟩,Z2819,Z3794⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5108 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1352,Z6872,Z1352,Z1352⟩,(R u43 Z2225 43),(R u107 Z3037 107)⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z5972,(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨(R u29 Z1584 29),Z7263,(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u49 Z2495 49),Z3261⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),Z6344,(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨Z1850,(R Z7641 u88 88),Z1850,Z1850⟩,(R u113 Z2712 113),Z3563⟩,⟨⟨Z1158,Z6644,Z1158,Z1158⟩,⟨Z2020,Z7808,Z2020,Z2020⟩,Z2839,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1211,(R Z6719 u88 88),Z1211,Z1211⟩,⟨Z2068,(R Z7852 u64 64),Z2068,Z2068⟩,Z2874⟩,⟨⟨Z247,(R (R (R (R Z5152 u14 14) u48 48) u78 78) u112 112),Z247,Z247⟩,⟨(R u92 Z1440 92),(R Z7042 u71 71),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u60 (R u43 Z2252 43) 60),(R u109 Z3145 109)⟩,⟨⟨(R Z506 u78 78),(R Z6053 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1623,(R Z7443 u64 64),Z1623,Z1623⟩,(R u113 Z2549 113),Z3339⟩,⟨⟨(R u84 Z971 84),Z6444,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1885,(R Z7676 u88 88),Z1885,Z1885⟩,Z2768,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4767 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1306 u81 81) u93 93),Z6809,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u45 (R u43 Z2103 43) 45),(R u113 Z2934 113)⟩,⟨⟨Z321,Z5234,Z321,Z321⟩,⟨(R u29 Z1473 29),(R (R Z7162 u64 64) u71 71),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2317 109),Z3200⟩,⟨⟨(R u107 Z558 107),(R Z6120 u71 71),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1756 u33 33),(R (R Z7511 u64 64) u88 88),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2602 113),Z3460⟩,⟨⟨(R u86 Z1071 86),Z6508,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1962,Z7707,Z1962,Z1962⟩,Z2795,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4919 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1336 92),Z6852,(R u92 Z1336 92),(R u92 Z1336 92)⟩,Z2200,Z2989⟩,⟨⟨Z365,(R (R Z5769 u48 48) u112 112),Z365,Z365⟩,⟨(R u86 Z1560 86),(R Z7233 u88 88),(R u86 Z1560 86),(R u86 Z1560 86)⟩,(R u109 Z2361 109),(R Z3236 u64 64)⟩,⟨⟨Z750,Z6220,Z750,Z750⟩,⟨(R u107 Z1815 107),(R Z7604 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u84 Z2667 84),Z3517⟩,⟨⟨(R (R u86 Z1145 86) u88 88),(R Z6597 u64 64),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1989,(R Z7781 u64 64),Z1989,Z1989⟩,Z2823,Z3810⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5113 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1381 u28 28),(R Z6892 u71 71),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2229 107),(R u107 Z3045 107)⟩,⟨⟨(R u1 Z411 1),Z5996,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u29 Z1588 29),Z7285,(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2506 113),Z3294⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R Z6356 u88 88),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨Z1862,(R Z7654 u88 88),Z1862,Z1862⟩,(R u113 Z2719 113),Z3575⟩,⟨⟨Z1164,Z6664,Z1164,Z1164⟩,⟨Z2034,Z7813,Z2034,Z2034⟩,Z2844,Z3847⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R (R Z1224 u20 20) u22 22),(R Z6730 u64 64),(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,Z2081,Z2883⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R (R Z5160 u14 14) u48 48) u78 78) u112 112),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z7109 u71 71) u88 88),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,(R (R Z2294 u112 112) u124 124),(R Z3180 u64 64)⟩,⟨⟨(R Z511 u78 78),Z6070,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u16 Z1628 16),Z7456,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2553 113),Z3372⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z6464 u88 88),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1889,(R (R Z7681 u64 64) u88 88),Z1889,Z1889⟩,(R u86 Z2773 86),Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4834,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1314,(R Z6821 u88 88),Z1314,Z1314⟩,(R u109 (R u107 Z2141 107) 109),(R u60 Z2947 60)⟩,⟨⟨Z353,Z5251,Z353,Z353⟩,⟨(R u29 Z1487 29),Z7194,(R u29 Z1487 29),(R u29 Z1487 29)⟩,(R u109 Z2322 109),Z3204⟩,⟨⟨(R u92 Z594 92),(R Z6140 u71 71),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1774,Z7534,Z1774,Z1774⟩,(R u113 Z2612 113),Z3472⟩,⟨⟨(R u86 Z1127 86),(R Z6529 u64 64),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1973,Z7728,Z1973,Z1973⟩,Z2807,Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5063 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1342,Z6858,Z1342,Z1342⟩,Z2204,(R Z2995 u124 124)⟩,⟨⟨Z369,(R (R Z5807 u48 48) u112 112),Z369,Z369⟩,⟨(R u29 Z1573 29),(R (R Z7237 u64 64) u88 88),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u45 (R u43 Z2393 43) 45),Z3242⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z6316,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u107 Z1828 107),(R Z7629 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2681,Z3525⟩,⟨⟨Z1150,Z6608,Z1150,Z1150⟩,⟨Z1994,(R Z7786 u64 64),Z1994,Z1994⟩,Z2831,Z3817⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5122 u14 14) u48 48) u78 78) u112 112),Z189,Z189⟩,⟨(R Z1385 u28 28),(R Z6973 u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2234 107),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u65 Z440 65),Z6007,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1605,(R Z7292 u64 64),Z1605,Z1605⟩,(R u113 Z2512 113),(R Z3312 u124 124)⟩,⟨⟨(R u86 (R u84 Z922 84) 86),Z6380,(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨Z1867,(R (R Z7659 u64 64) u88 88),Z1867,Z1867⟩,Z2731,Z3591⟩,⟨⟨Z1172,Z6682,Z1172,Z1172⟩,⟨(R Z2047 u71 71),Z7833,(R Z2047 u71 71),(R Z2047 u71 71)⟩,Z2852,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4751 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1258,(R (R Z6747 u64 64) u71 71),Z1258,Z1258⟩,Z2088,(R Z2891 u88 88)⟩,⟨⟨(R u86 Z289 86),(R (R Z5179 u14 14) u78 78),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R Z7137 u71 71),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,(R u45 Z2301 45),Z3185⟩,⟨⟨(R u107 Z542 107),Z6084,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1652 92),Z7466,(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2558 113),Z3378⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z6469 u88 88),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u109 Z1924 109),(R (R Z7686 u64 64) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2777,Z3684⟩⟩,⟨⟨⟨Z88,(R (R Z4884 u48 48) u112 112),Z88,Z88⟩,⟨Z1324,(R (R Z6828 u64 64) u88 88),Z1324,Z1324⟩,Z2176,(R u60 Z2958 60)⟩,⟨⟨Z357,Z5297,Z357,Z357⟩,⟨(R u29 Z1491 29),Z7213,(R u29 Z1491 29),(R u29 Z1491 29)⟩,(R u109 Z2326 109),Z3208⟩,⟨⟨(R Z613 u80 80),(R Z6156 u71 71),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1781 u97 97),(R Z7556 u64 64),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2617 113),Z3493⟩,⟨⟨(R u86 Z1131 86),Z6576,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1981,Z7771,Z1981,Z1981⟩,Z2815,Z3765⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5071 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u92 Z1346 92),(R Z6868 u64 64),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u43 Z2214 43),Z2999⟩,⟨⟨(R u16 Z373 16),(R Z5906 u88 88),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1579,Z7246,Z1579,Z1579⟩,(R u109 (R u107 Z2420 107) 109),Z3252⟩,⟨⟨(R u16 Z785 16),Z6330,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1840,(R Z7635 u88 88),Z1840,Z1840⟩,(R u49 Z2688 49),Z3547⟩,⟨⟨Z1154,(R Z6628 u64 64),Z1154,Z1154⟩,⟨Z2009,Z7791,Z2009,Z2009⟩,Z2835,Z3825⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R (R Z5133 u14 14) u48 48) u78 78) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1390 92),Z6983,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u107 Z2238 107),Z3105⟩,⟨⟨Z459,Z6022,Z459,Z459⟩,⟨Z1615,(R Z7428 u88 88),Z1615,Z1615⟩,(R u49 Z2523 49),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6404 u88 88),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1875,(R Z7664 u88 88),Z1875,Z1875⟩,Z2746,Z3613⟩,⟨⟨Z1192,Z6694,Z1192,Z1192⟩,⟨Z2052,(R Z7839 u64 64),Z2052,Z2052⟩,(R Z2861 u64 64),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21704 ok21704)
