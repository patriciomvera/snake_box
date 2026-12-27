import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s32721 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3244397) (lf 2113540) (lf 2113540)) (node (lf 31338833174565) (lf 7895963151853741735960) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 9372026971011221946454) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941739) (lf 8707908115977032499214) (lf 1941739) (lf 1941739))) (node (node (lf 112160656195722) (lf 1116982327987077144) (lf 112160656195722) (lf 112160656195722)) (node (lf 3288719405) (lf 9150512885654113337368) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 111061479538708) (lf 5436465169) (lf 5436465169)) (node (lf 139654621610166) (lf 8560036930209727168534) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 1252047979033067543) (lf 1135002774548742190) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 9150341752166807830558) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 909835987185123398) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 6346382602065745772560) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 1044909887320375304) (lf 14967070935) (lf 14967070935)) (lf 3506477))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 7895990173451506008088) (lf 128104447402121) (lf 128104447402121)) (node (lf 129206509478091) (lf 74770146402312) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057627309) (lf 1044919782924828692) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 756694358199435294) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686381) (lf 7600770212876601507868) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1062938032812687382) (lf 16174948497) (lf 16174948497)) (node (lf 16980467931) (lf 6125057707475405668378) (lf 16980467931) (lf 16980467931))) (node (node (lf 7896026205551489900678) (lf 1144014371850010678) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094124085) (lf 8043600158137004769310) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 639585917232857096) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 891820483057057842) (lf 3277077) (lf 3277077))) (node (node (lf 7010483411371519295630) (lf 9371657637358869921808) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 8855364992568851546158) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 78068681179150) (lf 729121) (lf 729121)) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 19998916652) (lf 7600878297068635340824) (lf 19998916652) (lf 19998916652)) (node (lf 15906480331) (lf 725162012908371982) (lf 15906480331) (lf 15906480331)) (node (lf 1974385) (lf 108856349179924) (lf 1974385) (lf 1974385))) (node (node (lf 10035244966473436872712) (lf 783718705078321192) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11363464596172608667668) (lf 6862999529118679597084) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544200349672429617172) (lf 1157532867380150308) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2072797) (lf 1044919782925025306) (lf 2072797) (lf 2072797))) (node (node (lf 50031738724379) (lf 1117004868713644108) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 8043708244528061857822) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 6051207670890045292552) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 8560199086184591867974) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 9371909859828724056118) (lf 179226167279687) (lf 179226167279687)) (node (lf 9445732885817342951584) (lf 693632411296284686) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539273))) (node (node (node (lf 1171595) (lf 927831143100301328) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 7527172385566955733016) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 1044913187533422606) (lf 114912858300559) (lf 114912858300559)) (node (lf 16711852213) (lf 7231817313704694988822) (lf 16711852213) (lf 16711852213))) (node (node (lf 15944596496389) (lf 927836092177694764) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655861) (lf 8043699236229295472668) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 1157552658723962918) (lf 14564384967) (lf 14564384967)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 6862900449933387776138) (lf 1135024764781297750) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 9371765736944066543656) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 6125057697579801018376) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 1324087980348211239) (lf 7822131139562495524888) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57730333745221) (lf 9298077857433082495048) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361844068098120) (lf 8560036925811680657422) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 88521021857818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 82466727706644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 8043744270026546003992) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 141302814277652) (lf 7583965257) (lf 7583965257)) (node (lf 139653413519542) (lf 909809593067388950) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 100615985504407) (lf 954862087988478004) (lf 100615985504407) (lf 100615985504407)) (node (lf 9150418326558640242840) (lf 6862972508620426952734) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973286937) (lf 1062958374515998790) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 1044926379994791974) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 7822122127965194256400) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 9298086849239174463532) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 8560172030501967134728) (lf 14967038159) (lf 14967038159)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 9297942723055982067736) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 891801246032773128) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 882795691481792532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 113810124955783) (lf 819744752982736926) (lf 113810124955783) (lf 113810124955783)) (node (lf 32439284441139) (lf 8855148809891132719132) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602643) (lf 88521021210650) (lf 14698602643) (lf 14698602643)) (node (lf 15772377275) (lf 7453223280784909303834) (lf 15772377275) (lf 15772377275))) (node (node (lf 48929945346057) (lf 1080966176089964602) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 7822257243650597011486) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955624935450) (lf 8559928836122088685576) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227927) (lf 909835981346619442) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843072142) (lf 7600842263873569800208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953868503918762827780) (lf 9150666020136072118318) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827025) (lf 1044913185855012878) (lf 1827025) (lf 1827025)) (lf 3195205))) (node (node (node (lf 9740205152083120300036) (lf 3441023) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4094009381) (lf 8855256894083166552088) (lf 4094009381) (lf 4094009381)) (node (lf 15906480325) (lf 747686058359308302) (lf 15906480325) (lf 15906480325)) (node (lf 111225898279994892218925104) (lf 891820483057057812) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956873) (lf 900812295390167080) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 1157554857613033508) (lf 1810645) (lf 1810645)) (node (lf 1720445434923302974) (lf 8560172040397571784730) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1270064576834289691) (lf 981897979403911246) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564735) (lf 8043744273325080887326) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7305586267904576503816) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 10773132750418941878276) (lf 7379400274593406222360) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 113812943986823) (lf 9372080996614564446262) (lf 113812943986823) (lf 113812943986823)) (node (lf 15705358498) (lf 8559982882616152113166) (lf 15705358498) (lf 15705358498)) (lf 3293515))) (node (node (node (lf 13624270987) (lf 1134996725959720976) (lf 13624270987) (lf 13624270987)) (node (lf 516143) (lf 8043681219631762702360) (lf 516143) (lf 516143)) (node (lf 122609439694991) (lf 88521021014036) (lf 122609439694991) (lf 122609439694991)) (node (lf 16644735156) (lf 8707556839604143472662) (lf 16644735156) (lf 16644735156))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 129749620244513) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 909817289648783396) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 1135026963804553306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 9298154428528259072156) (lf 7453223270889304653832) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424553)) (node (node (lf 100617059377319) (lf 9150296712871999160344) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 9150666034429723279432) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 909805195020877838) (lf 132506789404873) (lf 132506789404873)) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 7600833261072361553944) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443753096) (lf 88519813005320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639378441600868428) (lf 1044917583901540372) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43433863667727) (lf 927831143905607708) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 9372062965723380514840) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 882794047717539862) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070709319761976) (lf 7453367393773962166294) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 118209782161559) (lf 1135006073083625524) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124059) (lf 8855220868584682405918) (lf 4094124059) (lf 4094124059)) (node (lf 16711885015) (lf 1062960573539254346) (lf 16711885015) (lf 16711885015)) (node (lf 3326223) (lf 8560172046994641551398) (lf 3326223) (lf 3326223))) (node (node (lf 52228882882575) (lf 9150287701274697891856) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 8043618181331607306286) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 8707754990291166740488) (lf 14966972575) (lf 14966972575)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 7527082313574408159256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59929625468997) (lf 1044909887320236040) (lf 59929625468997) (lf 59929625468997)) (node (lf 7583948847) (lf 1062939679260966932) (lf 7583948847) (lf 7583948847))) (node (node (lf 7600770206283894702214) (lf 927831144039825438) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1378133375436881971) (lf 6420223628153316507676) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14631469202) (lf 1157536165243994138) (lf 14631469202) (lf 14631469202)) (node (lf 138554170359994) (lf 7231871359099246788634) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 828750302635278472) (lf 963880282359513160) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107757) (lf 9150422816960100646942) (lf 8389107757) (lf 8389107757)) (node (lf 1827035) (lf 738665108095533064) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 1062960569982206002) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 8043618164838932889616) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 9371864822732938641460) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 6124994650483552600078) (lf 1810641) (lf 1810641)) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 734170311808974864) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686309) (lf 7379535382582227583000) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 882794047180668942) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597586640) (lf 909835981346619412) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114910844559503) (lf 963862690173468712) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307581975) (lf 7896044218846057807900) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1157532867514368038) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 8707755000186771390490) (lf 1056895) (lf 1056895))) (node (node (lf 120407194837147) (lf 1144027565989544014) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9371927861033094037534) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 6051225685288554807304) (lf 6241755165) (lf 6241755165)) (lf 3522847)) (node (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583378350214) (lf 8043735281518988918842) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1892551) (lf 7305649321597894688782) (lf 1892551) (lf 1892551)) (lf 3490125))) (node (node (node (lf 11611119755) (lf 783715955561054232) (lf 11611119755) (lf 11611119755)) (node (lf 105015105872015) (lf 9371846792941266337816) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 141298250317844) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114800343) (lf 7305649325995941199894) (lf 17114800343) (lf 17114800343))) (node (node (lf 10182981059645553156100) (lf 900815593925050414) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639529) (lf 9371927859933582409756) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 1157533969039278148) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 7453367401470543560740) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069845) (lf 1135043456478969976) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 9371864816135868874792) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 7231871349203642138632) (lf 8523604059) (lf 8523604059)) (lf 3244331)) (node (node (lf 100617059360903) (lf 6420223625954293252120) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 8855365009061525962828) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 7453367389375915655182) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 7379481339386699038744) (lf 97318121824393) (lf 97318121824393)) (node (lf 181424653697099) (lf 738678858701897736) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507057873069) (lf 84665750994964) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1216014783430770703) (lf 1080953531236483100) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702673) (lf 6641539521041959993372) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 1157536164975558678) (lf 16174948557) (lf 16174948557)) (node (lf 16712016089) (lf 8560181045397803286550) (lf 16712016089) (lf 16712016089))) (node (node (lf 6715326495144419672198) (lf 927841589735833654) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107355) (lf 6862999530218191224862) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 5534662808028219293704) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 8707755006783841157158) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798350) (lf 7379409277394614468624) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9150485876150976970798) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 675618010907705358) (lf 761945) (lf 761945)) (lf 3375425))) (node (node (node (lf 40133315338245) (lf 3416479) (lf 40133315338245) (lf 40133315338245)) (node (lf 3959808045) (lf 9150395792063801491480) (lf 3959808045) (lf 3959808045)) (node (lf 121509793849541) (lf 1062938031873163272) (lf 121509793849541) (lf 121509793849541)) (node (lf 201218144714798) (lf 909818389160312852) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 7600842271574514024582) (lf 1116982328389730334) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638464533) (lf 8043555121041219354652) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 1157516374705487908) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711438235534327868) (lf 8707610884998695272474) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 972878685320454280) (lf 1144024267454660680) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 8043681222930297585694) (lf 12685107357) (lf 12685107357)) (node (lf 14698504347) (lf 891787497707831304) (lf 14698504347) (lf 14698504347)) (node (lf 3244315) (lf 8707755023276515573828) (lf 3244315) (lf 3244315))) (node (node (lf 1319065) (lf 8855419019271705673744) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 9371864823832450269238) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 7453160223793056235534) (lf 2105561) (lf 2105561)) (lf 3293511))) (node (node (node (lf 756688309946753158) (lf 819744752043212816) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 130304812884133) (lf 8043618169236979400728) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989323) (lf 909815644944941070) (lf 6375989323) (lf 6375989323)) (node (lf 9445818463007429755056) (lf 1062960569982205972) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252850312) (lf 1134999476013858856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 9297996768450533867548) (lf 12819292327) (lf 12819292327)) (node (lf 12617996333166656798742) (lf 909818394999078950) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105599) (lf 747687701452734500) (lf 2105599) (lf 2105599))) (node (node (lf 120407060603019) (lf 1144030864524427348) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228243487) (lf 7895990182247599030312) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 7305604282303086018568) (lf 16980353243) (lf 16980353243)) (lf 3309861)) (node (node (lf 98967322140834) (lf 6862900447727854010392) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 747675606824828942) (lf 66528037642313) (lf 66528037642313)) (lf 3359063))) (node (node (node (lf 13758603409) (lf 927831143637172248) (lf 13758603409) (lf 13758603409)) (node (lf 104465417232526) (lf 7822347312344609701912) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 17247387668) (lf 1712209) (lf 1712209)) (node (lf 17114652887) (lf 747680004871340054) (lf 17114652887) (lf 17114652887))) (node (node (lf 47832447000599) (lf 963865988708352046) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 6715371534432717832222) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 1044942876494856260) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 8560181053094384680996) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958036) (lf 6420151563962208682000) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516145) (lf 9297942734051098345516) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 8707610875103090622472) (lf 6376054815) (lf 6376054815)) (lf 3375405)) (node (node (lf 8486322021408760414342) (lf 7379454317788934766616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 9372026965513663807564) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465768) (lf 8560181040999756775438) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3228009))))) (node (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 8043537104443686584344) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 9372063014101892137072) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 693636807732150292) (lf 15906726091) (lf 15906726091))) (node (node (lf 112161729937546) (lf 734173611149213724) (lf 112161729937546) (lf 112161729937546)) (node (lf 3288719401) (lf 9298086838244058185752) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 111059332055060) (lf 5436448841) (lf 5436448841)) (node (lf 139654621479094) (lf 8707610882799672016918) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 1252047979033116695) (lf 1144009973803499566) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416524441) (lf 6641602572536254922782) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 1157536168196784198) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 882796790993535014) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 6715317483540607893520) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 9298059827641410191404) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 1062924286098292744) (lf 14967070927) (lf 14967070927)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 97318121808009) (lf 8043564126041450856472) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053955576194228362) (lf 74775448141832) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104127393965) (lf 1062934181702746132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198713999) (lf 774708756708950046) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653521) (lf 7822131141761518780444) (lf 11879653521) (lf 11879653521)) (node (lf 14698602709) (lf 1157554856673509398) (lf 14698602709) (lf 14698602709)) (node (lf 17114685659) (lf 738675004639838234) (lf 17114685659) (lf 17114685659))) (node (node (lf 7896026205551422750854) (lf 927843788759089210) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124077) (lf 9371765731446508404766) (lf 4094124077) (lf 4094124077)) (node (lf 51133398212635) (lf 7231763262812585050120) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326229) (lf 909834881834975282) (lf 3326229) (lf 3326229))) (node (node (lf 8191075032088930599054) (lf 6862963493724590800912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 9298086850338686091310) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 882783596853755918) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (node (lf 19998916654) (lf 7822239225953552613400) (lf 19998916654) (lf 19998916654)) (node (lf 14027432133) (lf 1157507577135939598) (lf 14027432133) (lf 14027432133)) (node (lf 7584194665) (lf 111055640870932) (lf 7584194665) (lf 7584194665))) (node (node (lf 10035389090458612408334) (lf 810740302842593320) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622757) (lf 8043591149838238384156) (lf 12416622757) (lf 12416622757)) (node (lf 14564368581) (lf 909817295487451172) (lf 14564368581) (lf 14564368581)) (node (lf 2072765) (lf 1062934181702942746) (lf 2072765) (lf 2072765))) (node (node (lf 50031738740763) (lf 1135019267223158860) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 8855364983772758523934) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 6124994647185017716744) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 8707773038774536716358) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 6641530511643681980440) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 9371927874227233570870) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925351) (lf 7231817309306648477710) (lf 1925351) (lf 1925351)) (lf 3162443))) (node (node (node (lf 1269899) (lf 963859940119330832) (lf 1269899) (lf 1269899)) (node (lf 3288719375) (lf 7600959361861928157208) (lf 3288719375) (lf 3288719375)) (node (lf 114912858267791) (lf 1157552657113350158) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980287669) (lf 7305604289999667413014) (lf 16980287669) (lf 16980287669))) (node (node (lf 29139004497941) (lf 954857689941966892) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655849) (lf 9298077833243826683932) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 1157554857747251238) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 1144031964036055126) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 8043618178033072422952) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 738665109035188232) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 161631296618535) (lf 7895918115857467949080) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 9371864833728054919240) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551554600) (lf 8707610878401625505806) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 9371702677753190219800) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 141303082745889) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 882787994900283412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 837759151358033948) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 9150548914451132366872) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 141303082745876) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1044917583901769750) (lf 2039929) (lf 2039929))) (node (node (lf 118208171548823) (lf 963869287243235380) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1157554859894734918) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 1062940778772709414) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915343) (lf 7895909104260166680592) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 9371873825534146887724) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 8707745983091911983112) (lf 17114587351) (lf 17114587351)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 9371729699350954491928) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 1157533965012746248) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399170220) (lf 891802890870751252) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113811198697607) (lf 837759151492251678) (lf 113811198697607) (lf 113811198697607)) (node (lf 3691421747) (lf 9150296715071022415900) (lf 3691421747) (lf 3691421747)) (node (lf 14631485652) (lf 882794047985975322) (lf 14631485652) (lf 14631485652)) (node (lf 139654890078426) (lf 8560027925209495666714) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 84628054252200188107210772) (lf 1116994973108994106) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 7896044219945569435678) (lf 4094074909) (lf 4094074909)) (node (lf 1810651) (lf 8707502788712033533960) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 1044943972181000242) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 1459208065542299652) (lf 9298239972726016966702) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105567) (lf 1062927584632930318) (lf 2105567) (lf 2105567)) (lf 3227973))) (node (node (node (lf 9740205152083657170948) (lf 3473791) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7315234853) (lf 9150404799263056248856) (lf 7315234853) (lf 7315234853)) (node (lf 15906611405) (lf 1157516373229092878) (lf 15906611405) (lf 15906611405)) (node (lf 132507057856721) (lf 909834881834975252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 918826693899681832) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796951) (lf 7379535384781250838556) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745093) (lf 91262820859937) (lf 1745093) (lf 1745093)) (node (lf 2089183) (lf 8707745992987516633114) (lf 2089183) (lf 2089183))) (node (node (lf 87421711769747) (lf 1080977171206242382) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 8855419026968287068190) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 7453160220494521352200) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 1315075283132653572) (lf 7600761203478323494936) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 118210990497927) (lf 8043681238323460374586) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 6125057700878335901710) (lf 1908967) (lf 1908967)) (lf 3342667))) (node (node (node (lf 13624369291) (lf 734172511369134104) (lf 13624369291) (lf 13624369291)) (node (lf 385039) (lf 8855337958876459368472) (lf 385039) (lf 385039)) (node (lf 122609439662223) (lf 84671052595220) (lf 122609439662223) (lf 122609439662223)) (node (lf 16913170612) (lf 6125057705276382412822) (lf 16913170612) (lf 16913170612))) (node (node (lf 46732801187861) (lf 810743601377476654) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 8855419025868775440412) (lf 3825639449) (lf 3825639449)) (node (lf 1761479) (lf 129751030005810) (lf 1761479) (lf 1761479)) (node (lf 3252619) (lf 1044925280483164196) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 1117024659922944112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 9150485872852442087464) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (lf 3522857)) (node (node (lf 96218610196615) (lf 9297870665461944008728) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125765) (lf 9298239987019668127816) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404841) (lf 1044913185855258638) (lf 132506789404841) (lf 132506789404841)) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 6641611576436974796824) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 141296371138568) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868396) (lf 1062931982679457812) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1215997190170869775) (lf 954852741669879836) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703057) (lf 6198817663272125448220) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 909809593067249686) (lf 16174948559) (lf 16174948559)) (node (lf 2040041) (lf 8560172038198548529174) (lf 2040041) (lf 2040041))) (node (node (lf 100615985488019) (lf 1144013272338382900) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341811) (lf 9150368773764572102686) (lf 4228341811) (lf 4228341811)) (node (lf 14564384921) (lf 1157554860163170378) (lf 14564384921) (lf 14564384921)) (node (lf 3375377) (lf 8707745999584586399782) (lf 3375377) (lf 3375377))) (node (node (lf 52231030431767) (lf 9297861653864642740240) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515697) (lf 8855274920576303972398) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 8560199052099731406856) (lf 17114587295) (lf 17114587295)) (lf 3473723))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 7600869289869380583448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285802504266) (lf 1044923633363648520) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8523472943) (lf 91262820859924) (lf 8523472943) (lf 8523472943))) (node (node (lf 7600842263877932630150) (lf 963859941058854942) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 6862945485923151052828) (lf 1482805) (lf 1482805)) (node (lf 14631485586) (lf 1044923634571608090) (lf 14631485586) (lf 14631485586)) (node (lf 139653681987770) (lf 7305658335394219212826) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 972865490711134344) (lf 1080973872671359048) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107741) (lf 9297996769550045495326) (lf 8389107741) (lf 8389107741)) (node (lf 14967070923) (lf 747672307484491784) (lf 14967070923) (lf 14967070923)) (node (lf 3490073) (lf 1062977062656868402) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 7600959357463881646096) (lf 270353) (lf 270353)) (node (lf 13691846853) (lf 9372026952319524274228) (lf 13691846853) (lf 13691846853)) (node (lf 2105565) (lf 675618012786769934) (lf 2105565) (lf 2105565)) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 734173610343907344) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 7527109335172172431384) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104534087) (lf 882783600947789838) (lf 52232104534087) (lf 52232104534087)) (node (lf 1153054011597586608) (lf 1044943972181000212) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11879456905) (lf 981877088682983464) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579666835947542) (lf 8043618171436002656284) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 48934106488855) (lf 891803996489564198) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056893) (lf 8560199061995336056858) (lf 1056893) (lf 1056893))) (node (node (lf 102814874558611) (lf 1080980469741125716) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 9372026940224896368670) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 6125012661583527231496) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 810742502202319010) (lf 6420178589958019465240) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035941177416278150) (lf 8855419042361449857082) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892519) (lf 7453223274187839537166) (lf 1892519) (lf 1892519)) (lf 3391829))) (node (node (node (lf 13758603403) (lf 810737553325326360) (lf 13758603403) (lf 13758603403)) (node (lf 855780697969049742) (lf 7600977376260437671960) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 3355713556) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114800311) (lf 7453223278585886048278) (lf 17114800311) (lf 17114800311))) (node (node (lf 1237015) (lf 918829992434565166) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9372026939125384740892) (lf 8120639513) (lf 8120639513)) (node (lf 14967038103) (lf 909834887673495620) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799962132) (lf 1144052854756982908) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9371806279240076607646) (lf 9372026945722454507560) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 7305658325498614562824) (lf 6376087583) (lf 6376087583)) (lf 3260715)) (node (node (lf 127005875364007) (lf 6641584554839210524696) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 9371873843126332932172) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 8560172033800502018062) (lf 132506789159081) (lf 132506789159081)) (lf 3539297)))) (node (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 7527055291976643887128) (lf 128104984289447) (lf 128104984289447)) (node (lf 181425459003467) (lf 747672307484598280) (lf 181425459003467) (lf 181425459003467)) (node (lf 130307900154029) (lf 882790193923571732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365063) (lf 1116982328255512604) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686383) (lf 6715326497336932417564) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1044923634303172630) (lf 14027432081) (lf 14027432081)) (node (lf 17114833131) (lf 8707754997987748134934) (lf 17114833131) (lf 17114833131))) (node (node (lf 7895918115861830975622) (lf 963870386754863158) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 8043591150937750011934) (lf 12819325083) (lf 12819325083)) (node (lf 16711885001) (lf 5682236760618164142088) (lf 16711885001) (lf 16711885001)) (node (lf 3490065) (lf 8560199068592405823526) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550765582) (lf 8043492064049366286352) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9371846805035894243374) (lf 2105521) (lf 2105521)) (node (lf 1056861) (lf 693632409685622798) (lf 1056861) (lf 1056861)) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 3441021) (lf 40133852209157) (lf 40133852209157)) (node (lf 163831125229612) (lf 6863008534118911098904) (lf 163831125229612) (lf 163831125229612)) (node (lf 130305886871749) (lf 1157554855733985288) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740366983214) (lf 1044926379994693652) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 6862972507520915324956) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544200349672429617172) (lf 882795691481792545) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020102025498287898684) (lf 882790193923768346) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1269787) (lf 927853684363739212) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8043699237328807100446) (lf 16980091067) (lf 16980091067)) (node (lf 1794203) (lf 909801896485748744) (lf 1794203) (lf 1794203)) (node (lf 3277083) (lf 8560199085085080240196) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 9372026932528314974224) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 7896134305132256542774) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 8559964868217642598414) (lf 1777825) (lf 1777825)) (lf 3342663))) (node (node (node (lf 900803498022609030) (lf 837759150552727568) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906218149) (lf 9150422813661565763608) (lf 15906218149) (lf 15906218149)) (node (lf 5302214671) (lf 1157536164438687758) (lf 5302214671) (lf 5302214671)) (node (lf 3031090) (lf 1062977062656868372) (lf 3031090) (lf 3031090))) (node (node (lf 10403111059) (lf 1144006675268616232) (lf 10403111059) (lf 10403111059)) (node (lf 12282290327) (lf 9371783744745506291740) (lf 12282290327) (lf 12282290327)) (node (lf 14564384967) (lf 909818392851595302) (lf 14564384967) (lf 14564384967)) (node (lf 2105597) (lf 7231871364596804927524) (lf 2105597) (lf 2105597))) (node (node (lf 120409073885339) (lf 981902377450422358) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 8855220874082240544808) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 7453178234893030866952) (lf 14832853149) (lf 14832853149)) (lf 3326245)) (node (node (lf 98967590576290) (lf 7379409281792660979736) (lf 98967590576290) (lf 98967590576290)) (node (lf 57729259987013) (lf 9372026955618059157562) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 7231871352502177021966) (lf 66528037642281) (lf 66528037642281)) (lf 3424599))) (node (node (node (lf 13758734481) (lf 954852741401444376) (lf 13758734481) (lf 13758734481)) (node (lf 855780697969049742) (lf 7896134288639582126104) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 107762944606228) (lf 5436465229) (lf 5436465229)) (node (lf 17114652855) (lf 7231871356900223533078) (lf 17114652855) (lf 17114652855))) (node (node (lf 47832447049751) (lf 981880387217866798) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 6862945487022662680606) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 1044942874347372612) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 8707755005684329529380) (lf 3449251) (lf 3449251))) (node (node (lf 12684861595) (lf 7600743184681767469072) (lf 12684861595) (lf 12684861595)) (node (lf 499761) (lf 9371729710346070769708) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 882780298319118344) (lf 8523604047) (lf 8523604047)) (lf 3391789)) (node (node (lf 8486322024707295297670) (lf 7527028270378879615000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 9372062994310682837068) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110232232) (lf 8707754993589701623822) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3309929))))) (node (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 8855193843688383250456) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 9372081028500401651824) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925323) (lf 738672804676943892) (lf 1925323) (lf 1925323))) (node (node (lf 112161730035850) (lf 756694358065217564) (lf 112161730035850) (lf 112161730035850)) (node (lf 3288719377) (lf 9371873814539030609944) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 141300800765972) (lf 7583965261) (lf 7583965261)) (node (lf 136354878636214) (lf 882787994900512790) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 100615582834835) (lf 819754099167117364) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 9371720695450234617886) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1044943976006484038) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 891803990382493734) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870935) (lf 6862891436130552741904) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 9371864818334892130348) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 7305793433487435923464) (lf 17114587355) (lf 17114587355)) (lf 3277107))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289445) (lf 8855220865286147522584) (lf 128104984289445) (lf 128104984289445)) (node (lf 1053962173263995018) (lf 882794046778015752) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1135039063399416012) (lf 747687700647411732) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 113811198697611) (lf 783715955963707422) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686377) (lf 7895918118056491204636) (lf 16174686377) (lf 16174686377)) (node (lf 14430150803) (lf 738678859909857306) (lf 14430150803) (lf 14430150803)) (node (lf 17114685627) (lf 7231862351899992031258) (lf 17114685627) (lf 17114685627))) (node (node (lf 1253401) (lf 963872585778118714) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 7379535385880762466334) (lf 4094124061) (lf 4094124061)) (node (lf 1558297154291458122) (lf 7305550239107557474312) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3162391) (lf 1044942872669356082) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 8043555114444149587984) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 8855401021365870575662) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827037) (lf 891790796242714638) (lf 1827037) (lf 1827037)) (lf 3547567))) (node (node (node (lf 9740061028098951421956) (lf 3383707) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 15906513101) (lf 725164211931660302) (lf 15906513101) (lf 15906513101)) (node (lf 7584194641) (lf 127550328553492) (lf 7584194641) (lf 7584194641))) (node (node (lf 82209907429036952849072136) (lf 819747502097350696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 6863008536317934354460) (lf 12685058213) (lf 12685058213)) (node (lf 1777877) (lf 1157536165915082788) (lf 1777877) (lf 1777877)) (node (lf 16980484285) (lf 7305793443383040573466) (lf 16980484285) (lf 16980484285))) (node (node (lf 1270046982769180699) (lf 1144026466477916236) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091053) (lf 9298086841542593069086) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 675614714251886600) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 8707908146763358076998) (lf 3490077) (lf 3490077))) (node (node (lf 24741763391493) (lf 6715317487938654404632) (lf 24741763391493) (lf 24741763391493)) (node (lf 118211393167559) (lf 9372026953419035902006) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 7305604285601620901902) (lf 1892515) (lf 1892515)) (lf 3195211))) (node (node (node (lf 1663115) (lf 1080953530431176720) (lf 1663115) (lf 1663115)) (node (lf 3154436111) (lf 7822320290746845429784) (lf 3154436111) (lf 3154436111)) (node (lf 122609439695047) (lf 1062938032275816462) (lf 122609439695047) (lf 122609439695047)) (node (lf 16913465556) (lf 7453178242589612261398) (lf 16913465556) (lf 16913465556))) (node (node (lf 46731190542357) (lf 963864889196724268) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 9371864809538799108124) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 111061479538738) (lf 14564384919) (lf 14564384919)) (node (lf 3195139) (lf 882795691481907236) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263826) (lf 1080983768276009050) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 7527172394363048755240) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 7231862342004387381256) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 161631833489447) (lf 8043492068447412797464) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135164195684672269221896) (lf 8855365006862502707272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598065704) (lf 882783596854001678) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 6420241640352802766872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262138234951729288) (lf 725157614459142152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 891795194289242132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789811215) (lf 900809546141335580) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 9371909843336049639448) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 725164212468531222) (lf 7583965201) (lf 7583965201)) (node (lf 1693423836756377656) (lf 1062931982679687190) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 100615582834823) (lf 981883685752750132) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124083) (lf 7600842271570151194654) (lf 4094124083) (lf 4094124083)) (node (lf 14564384981) (lf 1044946175029739594) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 7305793449980110340134) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 8043483056850111528976) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 9372026947921477763116) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 7453376393276635529224) (lf 14967038111) (lf 14967038111)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 6715425574329711493144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51132458688581) (lf 909815644542287880) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751503) (lf 909817289648668692) (lf 8523751503) (lf 8523751503))) (node (node (lf 113811198828687) (lf 900809546275553310) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959857203) (lf 9297870667660967264284) (lf 3959857203) (lf 3959857203)) (node (lf 119861130461330) (lf 891801247240732698) (lf 119861130461330) (lf 119861130461330)) (node (lf 139654890078394) (lf 8707601877799440515098) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 84628054252200188107210760) (lf 1135009371618508858) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 8043618172535514284062) (lf 8389107765) (lf 8389107765)) (node (lf 14832853195) (lf 675614712372822024) (lf 14832853195) (lf 14832853195)) (node (lf 3375385) (lf 1062958370958917682) (lf 3375385) (lf 3375385))) (node (node (lf 270367) (lf 7527109330774125920272) (lf 270367) (lf 270367)) (node (lf 1459212463588810756) (lf 9372026949020989390894) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826977) (lf 5682272792713718054926) (lf 1826977) (lf 1826977)) (lf 3293509))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365933) (lf 9297978751853001097240) (lf 7315365933) (lf 7315365933)) (node (lf 8707854109071898132676) (lf 88520215904270) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 1044942872669356052) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940559) (lf 927833893154439208) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 7527109337371195686940) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368581) (lf 91268122558502) (lf 14564368581) (lf 14564368581)) (node (lf 2089151) (lf 7453376403172240179226) (lf 2089151) (lf 2089151))) (node (node (lf 87421711769739) (lf 1117005968225271886) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341807) (lf 9150566932148176764958) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 8559964864919107715080) (lf 6241820701) (lf 6241820701)) (lf 3473695)) (node (node (lf 1315079681179164676) (lf 8043483061248158040088) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118211393151111) (lf 8043699252721969889338) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 738668407570071566) (lf 15638257863) (lf 15638257863)) (lf 3391821))) (node (node (node (lf 11611021451) (lf 734173610880778264) (lf 11611021451) (lf 11611021451)) (node (lf 3154436111) (lf 9150485864056349065240) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728646) (lf 141297579147284) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 138555109834932) (lf 738672805616582678) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 10182836931263069331460) (lf 819750800632234030) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639541) (lf 9150566931048665137180) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 141303082745906) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 1062939679261081636) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 1135039058432458864) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 8707601867903835865096) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 127005338443943) (lf 9371657641756916432920) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 9372026963314640552008) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1062927584633176078) (lf 128108608430249) (lf 128108608430249)) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 6715398552731947221016) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 725162012505718792) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639371844329504812) (lf 738675003700232212) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1216014782356914191) (lf 963859940924637212) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879702701) (lf 6346391615862070296604) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 909815645481811990) (lf 14027448465) (lf 14027448465)) (node (lf 2040025) (lf 8707745990788493377558) (lf 2040025) (lf 2040025))) (node (node (lf 118209782210711) (lf 900819991971561526) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840795) (lf 9297942726354516951070) (lf 3959840795) (lf 3959840795)) (node (lf 14564368585) (lf 1157554862176436328) (lf 14564368585) (lf 14564368585)) (node (lf 3408145) (lf 7453376409769309945894) (lf 3408145) (lf 3408145))) (node (node (lf 86441664234464075638292494) (lf 6198817656675055681552) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 7600959373956556062766) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 8707773004689676255240) (lf 778333) (lf 778333)) (lf 3506491))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560118009301034123400) (lf 7896017195049270280216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124504285802504260) (lf 1044909888998539272) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 201219084517454) (lf 882796790993436692) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 7600842271574581174410) (lf 981874339568369694) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661834789) (lf 7379454319987958022172) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 1062938033081122842) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 7453232287984164061210) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454294) (lf 1117002669690388552) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 9371783745845017919518) (lf 12685107381) (lf 12685107381)) (node (lf 14967070875) (lf 74770146295816) (lf 14967070875) (lf 14967070875)) (node (lf 3522841) (lf 7453376426261984362564) (lf 3522841) (lf 3522841))) (node (node (lf 1319071) (lf 8043699229632225706000) (lf 1319071) (lf 1319071)) (node (lf 14228717765) (lf 8043618185729653817398) (lf 14228717765) (lf 14228717765)) (node (lf 1810593) (lf 7231799294908138962958) (lf 1810593) (lf 1810593)) (lf 3227975))) (node (node (node (lf 110512261177481) (lf 756694357259911184) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 7600896311467144855576) (lf 15906250925) (lf 15906250925)) (node (lf 5302214727) (lf 891801246435426318) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011597390000) (lf 1062958370958917652) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14026940553) (lf 1080956280485314600) (lf 14026940553) (lf 14026940553)) (node (lf 12416639143) (lf 8855274910680699322396) (lf 12416639143) (lf 12416639143)) (node (lf 52232641372183) (lf 1157533967026012198) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056889) (lf 8707773014585280905242) (lf 1056889) (lf 1056889))) (node (node (lf 120407060603027) (lf 1117009266760155220) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 6641611585233067819048) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 693629112761401352) (lf 14832853205) (lf 14832853205)) (lf 3195173)) (node (node (lf 810742502202319010) (lf 6641539518842936737816) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035945575462789254) (lf 9150566947541339553850) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 8560027918612425900046) (lf 15503777959) (lf 15503777959)) (lf 3424597))) (node (node (node (lf 13758734475) (lf 819744752580083736) (lf 13758734475) (lf 13758734475)) (node (lf 104465417232550) (lf 8043699234030272217112) (lf 104465417232550) (lf 104465417232550)) (node (lf 999913480378695822) (lf 10804936724) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16711999703) (lf 8560027923010472411158) (lf 16711999703) (lf 16711999703))) (node (node (lf 30238650343447) (lf 927837191689322542) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 6420223629252828135454) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 1157536168062566468) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 8707745998485074772004) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875818004) (lf 5756068777307456864272) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516157) (lf 7600842279266732589100) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 7453232278088559411208) (lf 6376054863) (lf 6376054863)) (lf 3309867)) (node (node (lf 8486322024707362447522) (lf 6715371531134182948888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906183) (lf 9298113888429124780108) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 8707745986390446866446) (lf 136904835670185) (lf 136904835670185)) (lf 3178857)))) (node (node (node (node (lf 9597689991) (lf 3359091) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 7600842268271616311320) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459019851) (lf 747672313591545864) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104396091597) (lf 891797393312530452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387271) (lf 1134996726765027356) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686313) (lf 6862900449926877265948) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1044917585579933718) (lf 16174948553) (lf 16174948553)) (node (lf 17114833115) (lf 8560199059796312801302) (lf 17114833115) (lf 17114833115))) (node (node (lf 7896026205551489900690) (lf 1080963977066709046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 104466222637210) (lf 6863008537417445982238) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 6051171642093026263048) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 8707773021182350671910) (lf 3522833) (lf 3522833))) (node (node (lf 87421577519247) (lf 8855148803294062952464) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 9371864819434403758126) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 738668406630416398) (lf 729169) (lf 729169)) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 163831125229612) (lf 7379517368183718068248) (lf 163831125229612) (lf 163831125229612)) (node (lf 13758980293) (lf 88520215658510) (lf 13758980293) (lf 13758980293)) (node (lf 1648386740366983214) (lf 1062940778772611092) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 26939175854089) (lf 1144003926154002462) (lf 26939175854089) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 7600842270470639566876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531274456747122708) (lf 882795697723179044) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 14020102025498287898684) (lf 891797393312727066) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 32437673631771) (lf 981896879892283468) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 9371864810638310735902) (lf 12685058221) (lf 12685058221)) (node (lf 14698504347) (lf 1044909887320129544) (lf 14698504347) (lf 14698504347)) (node (lf 3375389) (lf 8707773037675025088580) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 5829873772398985314328) (lf 1351843) (lf 1351843)) (node (lf 1468220762757857351) (lf 9371873831031705026614) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 8707538820807587446798) (lf 2105553) (lf 2105553)) (lf 3424585))) (node (node (node (lf 900812294115631238) (lf 900809545336029200) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15906349229) (lf 9297996766251510611992) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 1044913185855119374) (lf 6375989319) (lf 6375989319)) (node (lf 16980582613) (lf 6051225692985136201750) (lf 16980582613) (lf 16980582613))) (node (node (lf 1237139) (lf 783720904101576748) (lf 1237139) (lf 1237139)) (node (lf 855785096552431766) (lf 8043681221830785957916) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777879) (lf 1157536166049300518) (lf 1777879) (lf 1777879)) (node (lf 2105593) (lf 7305658340891777351716) (lf 2105593) (lf 2105593))) (node (node (lf 102815008776331) (lf 1080981569252753494) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 9150368779262130241576) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 8559982879317617229832) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 1368103) (lf 7526983234382605828120) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8855355999663247949896) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 7305658328797149446158) (lf 62129453998121) (lf 62129453998121)) (lf 3359067))) (node (node (node (lf 13758734493) (lf 963859940656201752) (lf 13758734493) (lf 13758734493)) (node (lf 104465350049934) (lf 8043708241229526974488) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465225) (lf 141300398063636) (lf 5436465225) (lf 5436465225)) (node (lf 17114521783) (lf 7305658333195195957270) (lf 17114521783) (lf 17114521783))) (node (node (lf 1252030385236410391) (lf 1080959579020197934) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 7379454321087469649950) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 1157552660737228868) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 8560199067492894195748) (lf 3482023) (lf 3482023))) (node (node (lf 14832345243) (lf 7895891089861657165840) (lf 14832345243) (lf 14832345243)) (node (lf 1056829) (lf 9371765739143089799212) (lf 1056829) (lf 1056829)) (node (lf 6375989279) (lf 891787497708077064) (lf 6375989279) (lf 6375989279)) (lf 3440941)) (node (node (lf 1384489) (lf 7600815246673852039192) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 9372081008709192351820) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129196200) (lf 8560199055398266290190) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342697))))) (node (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 9150341748868272947224) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 10805583892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 747680004065902612) (lf 1941613) (lf 1941613))) (node (node (lf 112161730035856) (lf 783715955829489692) (lf 112161730035856) (lf 112161730035856)) (node (lf 7583703087) (lf 7896161310237346398232) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 127554154201108) (lf 5436448785) (lf 5436448785)) (node (lf 1144050660230742198) (lf 891795194289471510) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 118207768879251) (lf 927840490224205876) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 6641611579735509680158) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 1157552660871446598) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 909818389160411174) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915351) (lf 7526974222785304559632) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 8855364991469339918380) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 7453367386077380771848) (lf 14967070879) (lf 14967070879)) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 9150368770466037219352) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398212746) (lf 1157532865501102088) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135039063399415980) (lf 90163309215764) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686353) (lf 8043492070646436053020) (lf 16174686353) (lf 16174686353)) (node (lf 14698586259) (lf 747686059164614682) (lf 14698586259) (lf 14698586259)) (node (lf 17114554555) (lf 7305649328194964455450) (lf 17114554555) (lf 17114554555))) (node (node (lf 13745439023113) (lf 981886984287633466) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 7600896314765679738910) (lf 8389107771) (lf 8389107771)) (node (lf 1558297154291458074) (lf 7453124191697502322696) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3211543) (lf 1062957271447273522) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104910) (lf 7379481334988652527632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459212463857270853) (lf 9150548926545760272430) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 909805195020632078) (lf 1827033) (lf 1827033)) (lf 3178821))) (node (node (node (lf 9740205143287027277828) (lf 3408255) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315267629) (lf 8043600154838469885976) (lf 7315267629) (lf 7315267629)) (node (lf 14832738501) (lf 738678859104550926) (lf 14832738501) (lf 14832738501)) (node (lf 7584194609) (lf 129749620244500) (lf 7584194609) (lf 7584194609))) (node (node (lf 10035389090458612408328) (lf 837761900606865448) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 103366442524836) (lf 8043600157037493141532) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804037) (lf 1157552658589745188) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 7453367395972985421850) (lf 2089087) (lf 2089087))) (node (node (lf 1270064574955225115) (lf 963883580894396494) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091037) (lf 8043735266125826129950) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 7231799291609604079624) (lf 6241869853) (lf 6241869853)) (lf 3359007)) (node (node (lf 29140078338053) (lf 6862891440528599253016) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007486189767) (lf 9372062982216054931510) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925283) (lf 7453178238191565750286) (lf 1925283) (lf 1925283)) (lf 3244363))) (node (node (node (lf 10403045515) (lf 1116982327450206224) (lf 10403045515) (lf 10403045515)) (node (lf 385063) (lf 7896107267041817853976) (lf 385063) (lf 385063)) (node (lf 113813078204559) (lf 1157554856136638478) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913465524) (lf 8559982887014198624278) (lf 16913465524) (lf 16913465524))) (node (node (lf 29138736029701) (lf 1080958479508570156) (lf 29138736029701) (lf 29138736029701)) (node (lf 8120639543) (lf 8043735265026314502172) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 127554154201138) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 891802890870865956) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 1117012565295038554) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 7305649318299359805448) (lf 16980353181) (lf 16980353181)) (lf 3326247)) (node (node (lf 161631833538599) (lf 8855148807692109463576) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 9371873840927309676616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 891790796242960398) (lf 136905372803303) (lf 136905372803303)) (lf 3375457)))) (node (node (node (node (lf 89070240874630) (lf 3309935) (lf 89070240874630) (lf 89070240874630)) (node (lf 89464347826477860678565896) (lf 7379472332187444281368) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 1157503178686709768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 909809593067159572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 918823944650850332) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 9372026936926361485336) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 1157516373765963798) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070709319761976) (lf 7305793441184017317910) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 118207768879239) (lf 1116991674574110772) (lf 118207768879239) (lf 118207768879239)) (node (lf 33539064487963) (lf 8043564129339985739806) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384969) (lf 1157552661139882058) (lf 14564384969) (lf 14564384969)) (node (lf 3293455) (lf 7453367402570055188518) (lf 3293455) (lf 3293455))) (node (node (lf 34636696838159) (lf 8855139796094808195088) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 9372080991117006307372) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 8560181037701221892104) (lf 17114587343) (lf 17114587343)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 7379508360984463310872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710789) (lf 1157536164036034568) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523751471) (lf 1044925280483049492) (lf 8523751471) (lf 8523751471))) (node (node (lf 6420178585566483398790) (lf 918823944785068062) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 9371657643955939688476) (lf 3959873587) (lf 3959873587)) (node (lf 14363033746) (lf 909815645750247450) (lf 14363033746) (lf 14363033746)) (node (lf 139654889947322) (lf 747682203894595610) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 84628054252200188107194376) (lf 927851485340483656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 8855274911780210950174) (lf 4094009373) (lf 4094009373)) (node (lf 14967070923) (lf 693629111150739464) (lf 14967070923) (lf 14967070923)) (node (lf 3408153) (lf 1044946171204288562) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 7600896307069098344464) (lf 270365) (lf 270365)) (node (lf 1459212463857246212) (lf 8043618184630142189620) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810649) (lf 6051207674188580175886) (lf 1810649) (lf 1810649)) (lf 3342661))) (node (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865974057410596) (lf 9371765728147973521432) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695823) (lf 882783596853862414) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 1062957271447273492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059465) (lf 954855490918711336) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 882796797234806822) (lf 14832804037) (lf 14832804037)) (node (lf 2105473) (lf 8560181047596826542106) (lf 2105473) (lf 2105473))) (node (node (lf 102815008792731) (lf 1135020366734786638) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 9298140884738121613342) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 8707538817509052563464) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 1315079681447600132) (lf 6198817661073102192664) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1035945575865450695) (lf 9371864826031473524794) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 13758505099) (lf 756694357796782104) (lf 13758505099) (lf 13758505099)) (node (lf 97318524477583) (lf 9298059816646293913624) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 90170758299668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114800359) (lf 7231862349700968775702) (lf 17114800359) (lf 17114800359))) (node (node (lf 10182981059645284720644) (lf 837765199141748782) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825541145) (lf 9298140883638609985564) (lf 3825541145) (lf 3825541145)) (node (lf 1761431) (lf 891820489163980868) (lf 1761431) (lf 1761431)) (node (lf 3285391) (lf 7305793448880598712356) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025429) (lf 1144046257687216240) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 747672308289945608) (lf 6376087631) (lf 6376087631)) (lf 3195179)) (node (node (lf 100616656707719) (lf 6346436649659320827928) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 9298276015816687157320) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 7305793436785970806798) (lf 136905372803273) (lf 136905372803273)) (lf 3490145)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 6862972505321892069400) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486237360290627659) (lf 725164211529007112) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441399271468) (lf 747682203089190932) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1216014783430656015) (lf 981874339434151964) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879702697) (lf 6420178592157042720796) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 909809596758573078) (lf 14027432137) (lf 14027432137)) (node (lf 2039993) (lf 7453376400973216923670) (lf 2039993) (lf 2039993))) (node (node (lf 118209782145159) (lf 918834390481076278) (lf 118209782145159) (lf 118209782145159)) (node (lf 11584834534455804051482) (lf 9371729702649489375262) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 639585915219591176) (lf 16711885013) (lf 16711885013)) (node (lf 3440913) (lf 8560181054193896308774) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798358) (lf 6862900443329807499280) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 8855337970971087274030) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 8707908112678497615880) (lf 778321) (lf 778321)) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (node (lf 8560118009301034107016) (lf 8043591147639215128600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432139) (lf 1157552656710696968) (lf 14027432139) (lf 14027432139)) (node (lf 201219084517422) (lf 891803990382395412) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 7600842271574581174406) (lf 1080953531370700830) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 29140480991253) (lf 8043537106642709839900) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1157554856941944858) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711438235534458940) (lf 8560036932408750424090) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 7969822190145161576584) (lf 1135017068199903304) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 7600959365160463040542) (lf 12685107373) (lf 12685107373)) (node (lf 1794251) (lf 882780298318872584) (lf 1794251) (lf 1794251)) (node (lf 3195163) (lf 8560181070686570725444) (lf 3195163) (lf 3195163))) (node (node (lf 1319069) (lf 9371864802941729341456) (lf 1319069) (lf 1319069)) (node (lf 14228750533) (lf 9371846809433940754486) (lf 14228750533) (lf 14228750533)) (node (lf 1777873) (lf 7305586271203111387150) (lf 1777873) (lf 1777873)) (lf 3260743))) (node (node (node (lf 110512261243017) (lf 783715955024183312) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 7896044216647034552344) (lf 12684992677) (lf 12684992677)) (node (lf 43435743043599) (lf 1157533965415399438) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011328954544) (lf 1044946171204288532) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 114910844559497) (lf 1116985077504344104) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639127) (lf 9150422815860589019164) (lf 12416639127) (lf 12416639127)) (node (lf 1540282755513507862) (lf 909818389160312865) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1056881) (lf 8707908122574102265882) (lf 1056881) (lf 1056881))) (node (node (lf 102814874558603) (lf 1135023665269669972) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 7231817306008113594376) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 94569275629730) (lf 6715326495137909162008) (lf 94569275629730) (lf 94569275629730)) (node (lf 1035945575865442438) (lf 9298140900131284402234) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 8707601871202370748430) (lf 1908841) (lf 1908841)) (lf 3539285))) (node (node (node (lf 11611119761) (lf 900809545872900120) (lf 11611119761) (lf 11611119761)) (node (lf 96768768655502) (lf 9371864807339775852568) (lf 96768768655502) (lf 96768768655502)) (node (lf 999912930287337614) (lf 8657453076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16711868599) (lf 8707601875600417259542) (lf 16711868599) (lf 16711868599))) (node (node (lf 47830836387863) (lf 954858789453594670) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 6641584558137745408030) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1044942872669356065) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7453376408669798318116) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958042) (lf 5829855753602429288464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 8855220876281263800364) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 8560036922513145774088) (lf 8523604055) (lf 8523604055)) (lf 3326251)) (node (node (lf 8486285992611741450374) (lf 6862945483724127797272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125705) (lf 9371927886321861476428) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621465800) (lf 7453376396575170412558) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211625)))) (node (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 7822203197156533583896) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 1157516372826439688) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091565) (lf 909811792090447892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938927759) (lf 1144003926019784732) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 7526983236581629083676) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 1157552657650221078) (lf 14027399313) (lf 14027399313)) (node (lf 17114833083) (lf 8707773012386257649686) (lf 17114833083) (lf 17114833083))) (node (node (lf 7896026202252887867526) (lf 1135007172595253302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 7600878300367170224158) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 6124958618387998687240) (lf 16711884953) (lf 16711884953)) (node (lf 3178773) (lf 8707908129171172032550) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076311) (lf 9297870661063897497616) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 8043708253324154880046) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 747675606019375118) (lf 1056857) (lf 1056857)) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 19998818348) (lf 7527091320773662916632) (lf 19998818348) (lf 19998818348)) (node (lf 14832738507) (lf 141296773791758) (lf 14832738507) (lf 14832738507)) (node (lf 201219084238894) (lf 107756703334420) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 44531361898505) (lf 774711505823563816) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363464594523139899412) (lf 8855220867485170778140) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531274456545656852) (lf 882795695575695396) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2072813) (lf 909811792090644506) (lf 2072813) (lf 2072813))) (node (node (lf 50029859676187) (lf 1080976071694614604) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 7896134291938117009438) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1062924286098046984) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 6198808653873847435288) (lf 1368227) (lf 1368227)) (node (lf 179225630408775) (lf 9371900852629469298742) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 6125012664882062114830) (lf 1712289) (lf 1712289)) (lf 3457353))) (node (node (node (lf 900812294652502150) (lf 918823943845543952) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062952877965025444) (lf 9371783742546483036184) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302181903) (lf 1044923633766301710) (lf 5302181903) (lf 5302181903)) (node (lf 16980582581) (lf 6125012669280108625942) (lf 16980582581) (lf 16980582581))) (node (node (lf 1269907) (lf 900814494413422636) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 7822338307344378200092) (lf 1515577) (lf 1515577)) (node (lf 14564384919) (lf 1044926379994693665) (lf 14564384919) (lf 14564384919)) (node (lf 2105585) (lf 7453232293481722200100) (lf 2105585) (lf 2105585))) (node (node (lf 120409073901723) (lf 1117010366271782998) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 7379517376979811090472) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 8707556831907562078216) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 30239724216359) (lf 7600770210677578252312) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 9150503904843137646664) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 7453232281387094294542) (lf 66527500509225) (lf 66527500509225)) (lf 3391835))) (node (node (node (lf 94568470151306) (lf 1080953530968047640) (lf 94568470151306) (lf 94568470151306)) (node (lf 1450033) (lf 8855364980474223640600) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 108862456250388) (lf 7583965263) (lf 7583965263)) (node (lf 139654621610198) (lf 7453232285785140805654) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 1252047977422454807) (lf 1116988376039227438) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622745) (lf 8043537107742221467678) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 1157554859760517188) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 8707773020082839044132) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224602) (lf 5829873768000938803216) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 8043618180232095678508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 909801896485994504) (lf 8523603999) (lf 8523603999)) (lf 3457325)) (node (node (lf 26940786663461) (lf 7822176175558769311768) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 9372026966613175435342) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621220008) (lf 8707773007988211138574) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p32721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec432c89e113ce153436b81790e821d1437d86ff0faa20fc26086b90a0627ac32f89e8a06703cc81881830276408c4ec836104d6404a817d031037a04ec814902f064a406c4e889cf13b6085c108849718ea0e440ed834113d6154c0bc87430dfa1dfc12786070c1619644f35031837204c2817d029037a40641c7813113b20cd40ed502d870e02240d1836d0b4e161c2c890091446023c53e502b842e1042814c1b50341409e28a849707621042812c6010b91408e1c3808903460d8c1b685a70b22402480bca55011e285a80ac31d202e0684807c9d9026e2c92292c2cd030604ec0798039006a00dc04480110066095c2928383072a0c740d08a532036084c4e7900b95fa29d628e813294a72bec18189d88a4b094412b8183027603cc01a8037011200cc29281d12016403c09889cf03460d8c2c389f70282280a292c0110a4a094412b81bd059a05b40c1813b01e600e401a81b301760224009803314a60c2c192814118ea0e1c098901b202a02040018a750aa205e43a086fb0f160c5481182bf13a9408e1c381a306d20db41b8858703f640862e186b29907116c20e4a7593ba320c53a5015848a10a403a841b202a1f2437987750f8a1b9c3d98315047e390404783bea03f115c1df501b862a38ca63ac31518ea31e41cf4a5384ae04ec01a80bd03660224008803320320d241c381312036294c4ec89dd13aa0d7c1b285510656275c4f6817905c21b4480ec74506fe1bfc3d04a53870e068c1b185870b22294c52c841514a9406e122842908b63e2a80cc31d202e068409889d8a02f06d40dc89d89413282409b8b6ca01f402c0d0839f139e16e4804500b836a06e44e74c838b0e068a292c24502da060c05d8011002a14948058065010210f46418e3ea017390c641c3150292403c120452584a209140de82cd030600d404480110282149400180651c7209043b786e70e4e03fc07e84d10592174c34481fb06de09e2292c54702820b340b680bb0a4a0202385c35f0639149629082450306149421e826b201514960088245037a00d405f81b31c72320c1358241001e1dbc01786e71ca21c2c393809901fe15bc2925015805e003a809cb0b026e274a808c4cb0961403e39d880d0ee54036214841a9f1710647c58240a017004400a8e4b047618143b784270dce113c3858098826f06e428e8136a01306e409b50078e16401641987c4a007174c2e890018062003a7ffcf510f893ff63b08ffb90421c327fcc3bf1fef1ecc37387c508313fd6422878e9fe717441eb4ff18da6154c1bf81790f363fbe41c873e9fdb0dfc40b88190f3d166e2cd87c29fd720e4409452589a614942d187dd108a1f9a3ecc8450fb11ffe41887fe859b0b3401b8fe984ca3e467c8876f047d166e37187ff0c2d0b3601b8035030609947f282d1059a05b405e81b3017600440098245065e166c0bc873f0e861be437e879b0efe0dfc12786d30dae021c21486110ffe1b8c3ae81e2903b1b8c3ff86108b37060c01a803704ca3f9416782cd05a20cbc0d980bd0b360dfc3cc8703103a196a7f3c7890f161be437d879b0e820dfc2cd81789fcb078407e8fe38ec61cae406872a9fc33eec1df47b98fca1ee27efcf9908393f767e782428dd31ba40004fdb84ca090a7ecc01d01613f5e0f181cd1fab1d4c3ae4fd39f2e1ce237bc6f70eed3f4637b87ae9f9f1dd47e6c0010de31bcc3784fcb883a3f267c582429f8f10747c283be9f8b1bdc3b34fc38ece0f0c7e0c6f70f753efe419870a9f7b1b7c36e85f70bf20f640fe83bf03c63eee3dc87e50ec91f1e41087c69f73006c0e747718ee2072c37587569f6f1bdc3ad4fb5887a0eda7d9c24b1f63073c7d7c7530ed93dde0008f77039d1c7e418871e9f5b007c0074fab87da17da7d4c267047d3e9e268867e9f4b09b40f34fa387b60efa7b1c6dd0db20e5c1c4867f0d0213bc16e403b80761b6c36c8f630d593e8636f86dd0b7a16e42e684090bfd3e7e26586648ea720c43a94f9d8dba1b6c1cb8391058e199a3c2c80d0f093e6e20d8f9980021f1c7cbc8210dd13e56064801d1f2701840594f919ea2078a7c7c01b03951bbe03086ee96f332dc20e44a98dbe1b6c2548b789f1b3e041d54f8b8eea32de3f287c88ddf00a4007403b8db61b6430086051ec61abc01d85210b861bbc65b8f8b083a1f2437987751e9a0c546764f8b88aa3dd46854f89883a3e1e1e18f859ec21f127c1c41b075e3e063e18f7f90621e9a377c03b03ba0e241cd82750ddd3dd636e86d909d619fa658c4cb076d1bbe29085c30dba1b6437786809933091411f4bab87621132377c2670dde1b9c3af82c903cd1bbe3b787c5047e106c254c6df0db618343078baa8077170c36e86d91962099c33f868109de13ac26884a90592326468181e70ebe1d8c3b286e70dde1bcc372872b0f72000408081030782060c01d8c5b1eea30ba5bccb790c122dda7bec025001d3dee0e68f7980023dde3a988310dc13dd62e38f7380c23dc600e800e9edf01840074f6d885e0eba7b5cf5304853da636e86db0ccd3d9e373875f03cd3d963ba82429ec70e441c4831c9ec320cc3d94f5f90421dc27aec1e70dd61d827adc4ed09653d661338f579e9a3d560f38f538ede3d46419875e9e9f11541e14f4d84ce090a7a5c5d30d013d260df82729e8f16f42dc83c5080d) (ReplayFast.packedGroup 6 0x272c825817306ae0b2c80e4a5d80c601fa52dc5f5081e29362e88688946f1b2482a873c938b27148254a11941a023c50849c38bea103c2e88ff30d1200bc16e415d81e602240da81a90b2616342c3856b0e6e068401c8035006e02f405f81b30022004c019907d147205744f989bf140e280c500832b20a5057601a873701e602240da81a90b2600cc0098011017e02f401b8039034241f451c858d0b0e16ac2b59029036602ec0ae9075146e270a51cc6d10daa2a4251bc0f3011206d40d485930b1a271616e85d30cfd270e51b9015063e270c1a28a39057a293c52589c5149a0d4481d4a39938e296c51d8a5f14ba0bb41ab8ff0946f002403f49c3946e270c51a8a3920a7151c0b984fd20a5420e38087f2a0eb02ec04480f3205206d40d485ab02ba161c83a508184e6085c0f683d7081d28c651b8a33082a28c283ec0f3011206d40d485870ad606cc83e89f3137e280c19581730a8e41fe39e87030fba149a83ec089036a06a42c985910b1a161c2d585a90b4e40a40d980bb02ba41d40028ff3208229c483c907b8da241da83cc1e905b93fce2fa8ff3081d41de51e8a2f057a294283ac06302d105760da815d00fe0a7419b839e8e6f06d4079808900661cdc1c181a90b4e04ca839c4fd06f941c6347906f8df6209a835c17520a7168c39f88390fd11cde0da81308a4b150482942cda03a05ca0d0c0f3007200d401b80bd017e06cc0448011002a004c09d8183059a06841c1838b072a40a429289bd139e0bf417b830513aa275c4f486d5057a051439b86e70e4e03fc0bf853f8a7e156c2b089e513c2414e2b6906aa0670ec404142bd86960af23e8c1eb04e514961ca80f3006640ca1bec6d5058240f43c441a1859a060c09d8039006a00dc05e80bf0022005400980330a4a06844de89cf13b606dc8298381070a0e241be817f0ac215942b389e113ba27ac83681d113a20cc43e8506d876e38a23e8c54920be279c24e85f30cb2181c3e844bf8c5a279a1bed0530702060c01a8033002a004409d82cd0a4a06844de81b713aa05fc29f85610aca159c4f089dd13d60df436986b9097e20ea835c4f90977168c25d87e920d320e43e947ef8dfe1fbc2d1506586c241944ec437d8a92414c1a481a1006606cc05f803503060b34292837d064227640a283650e6e27b4373872701fe13e42bb90678b461f9c38188430d9141961a4836706de275c4f690638da20af2829c183006a00cc0098015017e02f401b813b059a14940d089bd036e273c829833f02fe15842b28567198227744f589d10662416282fc5490c1a1f4282ec5a708dd1f561e480308efb1b6c36e86df13d627a44f3854b0662140c30584c1049e1f54414877c99830cfc14e81d100fa0edc66050538066004c00a8011036602fc05e8037006a00e409d8183059a14940d089db139e21b44de89d520a6417c18f838d06860d1c4e889eb20b2277482e90618762076c714505f836e05fc1cf85650ace0a744ee89eb13a20cb482c505d83b608dc2fa866ca0b713dc28d851513d22784176854b207d41662a7860f0fa3093c21a87810fe21f4282bc79920ab211442150538022004c36786d90db61b744f689eb13d20cb417682c10f121be43cd837f06a20d5c0a280fd0e6e20cc39350518d9e1b6436d86dd13da27ac4f4835b209f0cb41769042834300cc01a813b059a14940798089036a06840d1836d070216942c8817f1395410650c808f14c50af619082e105520dfc82082bca09b28ac0478a84a09728540478a40a09306f40079001208f08d4017840ea00306f410b83ed20014116509808f1465272e4e0808f1395410e160837f20831e2441c879aa07f1b5426087d3207b1be4412868c8e73208439c503b85da3fc2660ccc1197a0e7a819c303201540be3008628a00b4014393500f8c0231d62e985c8826303cc0984a538e8a1bfc41f86b88a4b03cc81842cd859a060c09d80f3007200d401b80bd036602240088015002600cc2928c7505be0e0c1c59029201e273c17e82f713aa275c815831d14a540ae195902ea01f0e2c1c1830320660c7457d4c75817605b4004808100fe06cc044900f18ea0e1c09889cf13b640ec0e8902b13a940ee1c283812073097c2248e28a0570cac81589e10a9a05e43a084bf8df61f5425f502b892e14541d8902b1c6940b60dc90090b720e7a63ad03118ea273a811c17905821d0480cc8290f15403e09d8089036a068409d9023028240b263ac13b201e0a7463a8257062a389a292c183027603cc01a8037017a06cc04480110026149480c8383071640a418e8a532066273c17e82f713aa275c1548e26a0670c9416f82ff06060be457b8af9205f0aa41a58fe79fce0af280cc525059a05b40c1813b01e600e401a8037017602240088015002600cc7138e291c4a40c418a902f010e40cc814901913b627641d88335067619aa817c1bf0112403c1c083852046097c4e78601205d40de2e785c8a06b17542e4502f8b92173c11b501b867a405614e839ea01f40a480a8337201d14961668183027603cc01c8035006e02f40448011002a004c01981bd0a4a40bc1c1838b20520c74529901b0426074c17f89cea05f05b405d8087037a060c09d80f303660224818902f070a0e2481983250282406c81689cf13b6085c0ed9035062a38fa81ac4970892)) (q (ReplayFast.packedGroup 6 0x782379c035017a06cc008801304c208fc3ba86f30f921064046906513a92cde3cd837e942305ec00481a101760044009807f053a1e3e6348e1518da2cda0bdcb0b029a068401c8035017a06cc0089003069205ec4ed808b143212b61b7836106ce1e3a0bdd00307120e1c0d080bb0112004400a801302f6385470d81d100fe021c0328447076212b40d08011002a386c05d817b002638540e880870892388c03f80651c3e125c0199003070a0e24585814d007200d401b80bd142209841b38e191fca385c10b86571c42116c3218a7e9fcb0b3c7f2808d148128460e88c6b01e6272c5089017065e0d7c1b28a5f1c311c9e4e19001001e07ac11a417b8066400c1c289c307120e1c58581a101e6022400880150026385470d81db048a096c0bd84910e4e0edc7da844700ea40ac2d390488e4f06840088e23002a386c01c872704c208fc3b786e70f66202480f844f077e387280fc44f07da38847f9c6430c711c9e01980890022068400a8e1b0a2a03cc24880131c2a0e14824800300ca1c9c01a84cf0a2a12441c48387011240ac2c48a31081e17b42fa867e946312447118389070a0fb4710865904d6190c5124373889e004400a8e1b00660e144e1837315220c2c1f682411c3a1dde3bb8fc1077d1c9e24883851386163c1b7836b08de0fb4548417b8066068400880131c2a400c1c289c303b6005470d80f3011205ec1db849700ea40ec824417b8026004405e80351616400c0bd81a10176385401983851386076c1228c6b002a386c01c85150762020400180651c3e40a4130836106ce08fc3b786e70e4e1ecc82a8a3107d2407c70e4a31834200446358389070e00d405e81b3002617047f984d10b0203fc0808a31011a0af452a4ff380663fcc34150558022068400a84c71c35412e07d8a40a0530e141a481b31396411419581730e7e1be43cd837f05c20bb482590550bea0b6411a417b86de0dac1b2817aa0072c2c0a68039006a022480189db0116286480dc29704f1400e585814d034200e401a80bb0112004400a80130066400c8148c6918da386c80d807f010e019422383b1095b40ac2c185890959410613281e2a057124481585c0942b275c0458a14a05302ec80180f3011231a470a8c6d1c36406c043807f092e111c1d8800320761704814839f066a405c1399081042e13c42075029852e084470b8265205140ee28784aea02f284480b82392053404c0468a1ca00731a470a8c6d037a076c14e8b3784ae0e7a585c0f3006640c24e2c3670d051cde0e8807e8d0f1a1c047808d16151a1e59b808b17290b2e2898519095d057611682370b9e07ea0a6c1a101e600d401b80bd036602240088013036a1cdc0ae82df070640a40d4856b0b1a16442c982cb029e052c0a68687141627dc3688351138a0bd44f989c986421b2482b837e938b282c36889f5057a27cc18086828d0f0e4c1c1808905fa0bdc1828a390d0e3d243e8800e8d0f06cc822904b057a405a165c0f3011206d41c181a90b0e15ac0d982cb137e280c2a3907f02e90b2e0798089036a0e0c0d485930b1a0bdc182868282bb1cdc0da80f3007200d401b808902ba0db4165868713f221bc4f8808f13fa164424881a3029605344e24687859605741b8836d06d20e241c283490e6e06d40798039006a02fc0d980890022005401989c30d0e16440d1814b029a05444e48a71143228f453486d10ae205f480185c109ee40ec53682e70d92210c38188230d1940ee28b851114ca14945335003892618bc53549c98922271680a84748d0f05741b8836d06d21cdc01c80350066410434385a70b5216344e24687806a1cdc0ae836d002600440d980bd06c6405c1b4904b06e2413436882bd208a00cc1c282cb036a03cc04481a3029605340a889c301121a1c3ca49c3837a06fc1164795a0061a02343c66109610b2e0ae837106d20d8c1a48737034200d401b80bd0366004434389bf141627dc16589f48d0f05741b8836d06d20d8c1c4838506921cdc0da81a101e600e401a80bd03660224008878f0f2a164434381a28f2b0dc41b6836906c60d240d9904d202e272c368832502e6297c3a283170dfe1e523c7c9c914e2294451e82cb8da20c940b9873d0e7e1c0c37c878f0f360dfc16583168d0f1a1c287903a8d0f124405d80330b821a1c4e18005001a2a442f685f50d011a1e2488003001601ac548846f0bda17d41e28686a0ab2a040478a26a0a741ec538503b8a361a0a815c3eb08dd407620f8080a02b0f240074a918922103c1e381fb0469270e0b48557010105ee0d9904b202e272c82282e12055057639b81b501e600e401a8037017a02240088013006640a40d485a70b5216ac2c685910b2605740a5814d029e05ec19f839f1386282c4fe808f13e20a6c3168a0493870cfc1cf80f301120a5c82089c513860b740df90030cfd271652d868282f706cc0bd886f13e6282c4fe89f7001e1b4404782bd13e227d40f882dc82f740540d9817b208241e483b417b8366270c0bd8297208a405c15e89c482f705ec1cf415d81e602240da81a90b2616342c3856b0e6e068401a8037017e06cc008801502ba2a444df8a0b1406280436885470a4a05d44ff873f0df21fa42d184fd0cc2281a80ac6d11472270c5384a9181e605740449029036a06a42d5901b0176297252fc1b3209a) (ReplayFast.packedGroup 6 0x15942e040ff8066004c00a8011017e02f401a8039029a04dc09881a101e606cc04480ff031e0644046835b13ba13dc2dc850f0a36145450d8a0d02c20a5c0db878b148a2a2c17086d5057a0df452b831f09591e2e07d8a4b14861b541768525207e291c2a4878b147d283653d8a132095277614b8a2513ba28343758a13036e285c5228a8b0daa0af452b833906c228b41cf4a1781f6292c50b8a2b145b1b643414a2b836e0e7c1b78361149e1ca451d4a118ab6284250bc2ed0daa0c7c82149dd852e270c0db8a1314820b8451589dd15021b5415e8a5506720e7c36d8a17150528ae1b78361150a418c52a4a2594661bac50dca3501f628b4509c36715f12836248829713861b742fa89dd1562103c1b7836714990d6e04581b701e606cc044817310e2284c1ad84f70b4e16bc2dc850f0a3614545108a27143e1b541768525207e288c2a48a1b083e40ac039807d057e076c4ebc1551d490d6e248808b0322063c0d9808906b6289c36a82ed0dd6288407d8a15141a275c36d8a29142f0cb482149d7836e275c2e04a0d8ab615845118525143d275e27e82ed0daa163c5158729142e2ad414e82a5141a2894194837f0f361e7437c86fb0ef6209c12789c98c861a3a394c2ed0daa2722375c4910b120f1423a435b8922022c0c8818f036e06cc04486dd0bea2ac42088a2101f61cdc50a8a230ce628ac3688525143e197457b8a2881ff00cc0098015002202fc05e80350072053409b81310366022443689d506b6098414b906515f2275c07f89dd13d103fe09b81b7029a00d405e81b30022004c36a82ed057a297c4ec809906721c341cf86eb0db61ca44f580ff065a41ca57cc29703d209ca52fc6d5036e0af44ec8339073e279e36c86df097e27b24eec1b70dba17d41cf82370686076a1adc9d510da06dc07981b3011205cc809835b09ee16bc287851b0a2a416c4f189e913c227ac36a82ed0a4a0d1c81f89e502fe15240aa8159057e27721adc9d520a212440db8ab113c6297c1ad89e90daa279a1adc4910bea1044339873713da2794368857106b614944f0865d13d62bde196854515231b2435c88439086211441a4a5f9562278c4368a910a7f27a436a853f092206dc52f4a91892217d420783c9078e2a440fd829d03b608ca57ac07d13b9279e4f3853f0b81279e17686d50ad6163c4f6835b13ce2ad44e489d8956b06dc19c835f073d279e152862f13cd2ac624881b70b120f142e084090ac22a4e2b283b694bf1704166c58f0d0504c60db813082c30d9c83c4137826e0e4c1c1814d034200d401b80bd011200440b082cd139e022c13c89f0946f12441cb83930daa1b5c5038a05138317bc32b42cd85be022417f82f9060e0b344dfc393070609e2168c39307063d22166c1b3059a022c0c78b5515620b445ae42cd95262bdc5808af915ea0cac36a83530599058609b82df029a068401a80bd0022005400982fd05ee0c0c1828161137e02ec044806314ba02041c9838b070609cc1099038937f06cc50a89bf01160d4c4de89d505a227a24dfc9d31382284c513818f05a30cac36a82cc82eb023c04689d282c30c0c17b82fd07260e0c16f81b3011238541098e1704e6099450a89c114260b3c168832b1fcd04de0a681a101e600e401a8037017e06cc008803302c204dc4fc8afd156a40240c884f70a32147c5b38b6b0a9a1b54835413782c205340d080f3006a00dc0d980bb011200cc09b89cf0116063c0c8808d02ea27c2256c361073d05d60098015002200cc0798137139e26fc4fe81750922018c04084ad070e0e241b0836702ca27d42c1855701f617042878a00895b297414a827882eb21bc6348e1518da386c63581d903ae1cdc14a833d14060e7c2a3836f02ea28dc505417b866a0c720b3c3b1081105860a681a1007200d405e81b301120044585816113b6022c0c78a19095a406a0b0c17b017605840b3838114ba28c60e882c69423160c2e0417382e61bca4e5c29d1395059e0b0817b017600440098167053a29720b3c9cb14b905960b3800902c91cde24885830e6e40ac2e0841f0a2a0eda4e5c1d1067a0dca3e4c5810b811e3e2f685c88f17160c2488727883e11ca32cc6df0cb105860bd80df02c105ce047808d20250586585817b029a068401a80bd002200cc0b9872706c2018c0b0472780c60e144e180bb0112058c0b083650e4e124480a8583203a11ba393d0290da241320b9cb0b02f605340d080f3006a02f405d808900220054009803302e6018c14b816100fe0cdc1b9872718fa31ec1cf417380c605ca39bc5550aae0eda0b9c0bb02c6058403f8337053a05cc1b9cc7118de0e7a0b9c089053a270c05d8081057e096c0b942bf892e40542c1841f08dd05ce2ab8497138603cc0d980891396411419581730e821bec3c582bf0a7a1a9c226904d20021b44007823503de297a0bdcb0b029a068401c8035017a06cc05d8011002605ec004837313b6022c50c8737052e002403f878f0ebf0dbc1b0836720a50dce0bd8009034202ec008801306e61cde39b8e148de7277c0458a1c86e728441c4838702f600240028b0b029a068401c8035006e02f405d808900220054009803300fe091470a8e1b18d6096c0408429092e10f42238e1f0de640a4227902b146210642d3858f081e1f141b982170dce0b2470b875f04ca))) (q (q (ReplayFast.packedGroup 6 0x181c36785b9073a0e5c1ad86910b3a142c3248a4f102a04e437d80330ed2083a292cfa10bf10d6e36c86df178a0a4436d835b0c4a189c1be86070d9e209c37d88150c92123403d89aa83931b7c36d835b0c4a10a4313824506fa1b6449086dd03fa199433385c9096a132c15981d10b960722256cfd503c907266638cfd1912005c25681c8897f1d6425dc7e50f5912b63ad8fd1075d0df61ad86d90dba2f1c36f8bc512421b6c2de85b90bae176c2ec8b61176e189c312866506fa0ec4203441f811209e21e2c7010e690df636e86db07360e5c2e486670baa0744117435b8dba170c194c6d90d010c165de857d16450b9e7f78824859b099c67142bf824e07b6000804b03421b820e9c75d034320c438241918ece3f041e0416787360e24017802904e505861cd838900560094139415d89da0f5a0abc0df00ce003a0a6c6d90b1e170209bc9c302b904c614e81d1045903fe1bf868f20de1e7205fc49702cd02f62d5847480730e242d581a6806f00e401a8037017a02fc0d980890022005400980330342053409b81b701fe0b7c1cb813102ae273c4fc886f0116063c0c8808d13e227f451b816113fe0b9c27b85a70b5e143c28d8a01140e03ec29289f514060bd481f854913f6107c815807d00e6074c4eb82be82c312444378397036e03cc2b085150b82163c2c48a0b140203ec4fa82fb05ea281c4f9872913ee0f140a9838b0e15055e04489bf02c1054e0ab8153001d058617b8131011205d450a86f302c2022c07d8a190dd628820b0c131060a0bf416f89db13aa27a40b089e10a060df419489d1207e152457a416182ea1bcc24882f7060a0e5c0db85610a2a170455882cc826306dc079830305f205840988b5f01f62da4289813282c30c0c0db80f3201504c60db80f314e903fe09b814d034203cc01c8035006e02f405f81b3017602240088015002600cc07f8131139e27e4045818f032202344f889fd02c207b436786db0dba2824503835b095a27fa1adc6df140a21bc6388c7d0762075c4fd825b0c12322a0f6c1ed06b627fc17385af0a1e2804292853f14050f160f887d486b70cfc248886f036e158428a85c102fe16240318a0101f627d41b3839f052a020c1d881d71c51058607989f302c21b3c36d86dd1412413c503416193e627e424881ed02c227fc17384f70b4e143c28d8a01140e14941768a03207e152439389fa85cf27fc248835b05ce280c2928a0082c327e428a816083db1b540f68a0685cf12440db8589078a1704549840883db124436b8a05053627020b0c9f9092221bc0db80f30ac217042c48a0101f627d41b38161073e0a540e98e1520c205ce031808282c321bc4fc831f06860d1c4f78a0920b241844fd40ff826e06dc0a681a101e600e401a80bd017e06cc05d8089002200540098033026203fc4ed808b031e06440468a1914c60a5c0b0833f03da0e7c0b98367147a03ec53385b70b4e0af6270847483db1b7c53586db14de0e246368c7d1396018c50780830c1611246454173867e0a5c0db839f06de0d841b38a7114a228f407d8a670b1205cc53682bd14ca140c5088a6903da0d6a15ec33f036e15842e0817f091e018c04181d1076638a20b9ca51036e1984532817302fa17040f6c493091e29ac53081ed141e074483641ed8646417a0b9c3b51c35058614b81b7145e1d7c0b0839f0d9e1b6c36e8a6f209e29b20b0c339068e29bc369816120ed03fe0198013002a004405f80bd006a00e40a68137026206dc0d080f301fe0cfc15e81730b5e16e4287851b0a2a07b414b839f06de27120f6c08b036628845138a1f0daa149429f8a2282e702340c8818f036602ec044817303da1b3c36d86dd05ce12ec3758a81150629e4256c503095912ee50986dd14590b9e1c48c6d18fa272c031903283db0a5c4e1833f036e03cc1cf836f06c20d9c0f68a3909761bac5428a4115020b9c3ca8a790a06284453e855b0b02170424b849d14e629fc2a485a30fd21fac37c86fb0f9a209c4e4843489770cfc0db8297073e0dbc1b0836703da28e4506849106b612ec25f8a8b151a2a1c5448503142112fe07d8a430a4a291a25dc33f036e15840bf80630693037c0b541ed8cc207b432f86eb15062a1452a8a790da627720b9c191011603cc0d9808902e621c43758a2101f628543c58a1f09f20d2436786db145212b62a584ba869312441ad8a230a4a1b4c36a8a290cbe289a15ec33f036e06cc04484ad052e284c15e85b90a1e146c25f42bd94260d244ef86eb057a28b414b833f036e12fe1cf836f0d050d264f38a13052e21b419f81b7073e0d241b7836113da27642bd877d13d627a43ca89e10a0612fc50889e50ab61f22508c6d10a82419a3cac33f036e15840bf8063094a1e524f5c6d10cc2197c4f089eb13bb0c9c2a58a908efb0cfc0db8297073e0dbc50981ed0d0512fe24e84be83db0a5c2fa823503da1a22256c1b3011205cc25685af0a1e146c28a89e313d2278436a852513ca14fe2578155867e06dc0aa817e895b124443686eb13c612b429f89e90daa1e2c4f0852513ca0d6c1c4877d198227423c5c33f036e15840bf806301be405400781ef006114fe24886dd0cc20d6c32f89e113ca27ac3698524895b1bac15e8a2d0dd6278c15e853e86b706dc50842bd892206dc36e85f514b61984208858f076e) (ReplayFast.packedGroup 6 0x4e4645817f0d7a29dc093813b0b2a328c0ca819d1679107e2d9839d072202ec20f81d1010e020c210c06302fd107e36c85b9073a0e5c5d883a902a71b7436c8bfb05da1b6c5fe832d0dbe2fe414981b30d9e16cc1ce83910a16107c0718ae502fe018c21086f9106e054c219c37f0f3a058637d88270d19054e36c86db17fa1b3c0a98b3d02a22fdc2a286b882a71b644a2839707120d3c1ac8355179e2e74024815303d6058416e44218dba1b645fd82ed0db62ff419686df17f20a4c0d989450d9e1e6c412837f0d22175c1e48153001e2f3c0a5834f1679107e36e86d917f6142c17686db17fa0cb436f8bf9091a0a4c0d981c10d9e16ac1ce838905821e2437c87150e5e1e6c061812b06fe0224079818f03522cf21e4c5bd0b720e6c1cb8051208d0ea609c8a7686f71b7c36e85cf042e17e2182c3ab097e072a0e4c6db0dbe180431241938dfa205a0acc39b0722097a0aacc2b184e0f6c61b40a39056027e40c87be80fb0e6c1cb8f71046901ce380876a80931b6436f8bc50dba2f1c0248bb70bb2141c24486db1792248436785b90b660e741cb83910cce01cc5be828d0c160cc43248813102a1be437d8837104e1af434885530a8a0bcc5648bc3149e05fc0aa8139026a05647d6407380e61b7436d86df0092199c2ff8397072228c2039c6d90dbe2f1436d8bc903921b745e38049176e176468a86091772182c5be8507072e0e4403d807d13562b2422c866705e228c45b040498b7a064c01985b900e6103c2eb83a907421b6436f8bc500922ee424286db179218242a786cf086a1f343e786f90dfa204c41e864906f61af2039c3a90742072436c86df178a1b6c5e480491772182460584850a9e064c01986dd178e2484367839b072e0e241f680731a2a176c5b082350baa07ec21a85030f9a1be438a87e90b46027c4d58293083e030a04fc6d90b7a0e741cd80d90146027c18243a9832600cc2dc85bd081201cc36c86df178a1b6c5e48049177218240e4839d072e322c09c8a4f024e328c06e81e189da047a039c6d90dbe2f1436d8bc900922ee43048193006607242d5839d07360e5c1c88389005200b41e581a9205a328c5e08b2301ee293a024c19300661b7c36e85bd0b7201243b483b10a4a1042024c1930066072436c89210b7a16e42d9839d07360e5c1c884330092175c208840f046a0ec40178bbf191604e452780e5024e2b24651807302fe036c00740498ed207242198d150bda07f4214819300660f6436c89210b7a16e42d9839d072e12d41d880bf19fe113400a83a90f4e1ea437186e70eba1c1c0248c8b0272293c09385c9194610840ae404983260f640e486d9005200bc1e4804918ce338c5de808f03c110ce0c980330db21b7c5e286db179216f42dc860b0faa2df403d89ab0866104403e85d715921164281c19300661b6436e8bc70b720e741cb850b0ef9116636d86d917920ccc2a986df178a123414981b30dba2f1c367839d0d22209441386f90df61cfc38b87eb02ee030c2d1813b0316022401c8b2288671b6436f8bc50db62f243058b7d0faa064c01986dd178e1b3c2dc839d072e0e841d88bbf0a06152c21985d70d22209437c87d3098204e452780e50ac110ce36d86d917920ec436e86df178a064c019860b16fa0e6c1cb86b7046d064e0e486d90dba2f1c36f8bc50db62f242de85b907360e5c38285d70bb62d840c98c3b082208dc305860916fa2ee40e883b10cd9064e36c86df178a1b745e387050bb62d842eb86db17921b3c3af805700aa293c4d581b10a1612340c98bb90a9e182406387150e321be437e87cd0fda10d421985a3074211645de8f470d05064e36c86df178a1b745e387050bb62d8402a89ab00ae293c3c5875f03251ade0e8866c83271b6436f8bc5091a1b745e3850b03621b6c5e486cf018e1c5438b87190df21bec37e873f106e1cc43cf87ed025a064c564807d16fa182c19886b6832703cc36d86d917921b3c2d5839d0712154c19985a302ee0dfc0c9813b034a2c8a382c1c90db21b745e386df178a1b6c5e489210b7a16e42d9839d072e1d9c305860916fa2ee43ea87690e521134032807b00fa26ac56481b30526154c19987050e2a1be439f81770e4e13f42858bc1149e12943ad8fad02691f5636c86dd178e16e41ce839705e61e2c3bec139149d1da636e86db0cc91c1603d89ab03661c123b3c1c90db21b745e386df178a1b3c61d8d1507f21d7c3b388150df6209c3c58769177e140c34847698db21b745e381c918761e2c68a83f908061b7c5e2875f0ece205437d876919fe342c1ec84b50efa13f42858a4f00ae2d84107801b0f930f043d6c3ad0f2b3dfc3d8478b85e20bcc5b08057149d1df60e48c3b1a2a0fe436c86df178a1d7c3b388150df6209c36e8bc70d9e1a423b3c6d90dbe2f1436785bd0b56192423f848d177a26ac06484748ebf0a441498b6100aa26aa3adc5b9073a0e5c09c472983921b6436f8bc50db62f241d88bb90c1230ec2018d148e4f04ec36c86dd178e1b7c5e286db17921b3c2d9839d072205fc56486910a7e209c30586090df62df45dc871700f626ac1498705891a031a375c293091a19222cec32d0d79158603e8ac88a7f0ccc2a986910d7a0df6412835b907220da0e4c1c903823e720e4c6d90dbe2f140e48b6105221b745e382f106fa)) (q (ReplayFast.packedGroup 6 0x1b8c2ff8b530842327a028c6d90dbe0e6c1c489bb02c201f4019801d004201445f6848b014e175c05480ab84f62eb2054c6d90dbe1b74601810d151e0bcc28581b10d9e0a1437d80c6814f1b7c36c807d00420e6c1c4801d137605840288bed091609cc5d680230b7a02f4292876880fb058436c86df1376043454783cd014e2fb401f807d181e30ac36f86d90b7a16ac23a845f17fd01f600280030dbe1b644b786dd004e01f42e585f6814f05840c786d90dbe26ec36e8c03021a2a3c179850b03621b3c2d9839d072e0e441e485d7021e022401380a917fe12040608bad014e2d4c2be80ab06f20a2c5c681311766038c3488af3104605fc381813b0eb502ae36c86df021a2a3c0d880aa81831b6436f810d151e06c414280ab8dfa030a054c10f011205841e485d70db21b7c0868a8f1376063c36e8c0305e6142c0d886cf015202ac5a98bad06b20a1437e80c30182165c093819b0e8e1c0c41186908dfb1b6436e86df18060bcc28586cf0df741c438b410f8db21b7c0868a8f137605841e685b90b7a102408780bd0a4b058436c86df13761b74601810d151e142c0d886db180a1b3c5ff8525175a023c1428c570186117422a871918b61bf421e87ed02a6153c2d1452587360e243e843cd800a000c36f86d912de1b742d5839d07360e5c1c4802d005200bc0d4823516a617341e685f71802405407b8bff011a310a0b0c6d90dbe26ec0028003021a2a3c0d8896f16e600f414781610a06149437d8717018e0304240808917fe40540874525807a1b6436e86df18060bcc28581b10d9e16f42dc8731104e04b407985250f36103a292c00500061b7c36c896f0b560e741c4901500522ffc60781a9011a2d4a0b0c6d90dbe26ec5b9828f021a2a3c01e86dd18060bcc28581b10d9e0074011852502c2031a292c6d90dbe16f42d5848108ea2ffa0c7c6d90dbe26ec00280030dba300c0868a8f05e6142c0d8896f0d9e16f42dc85ab0a4a063c24384810916054c5ff8bed202a1e9c5b9803d025e304c399801d0dfe11bc416843d0f36101a3d3c6df0db225bc0018005202a1b6c36e85b900a202fc33245258db21b7c0868a8f07360e24142828f05162eb45b98b8d03d61494609801d04e51e6e2eb868e831f1b6436f89bb00061b74601810d151e0bcc285878d007e00f45f68b730792175c2928b8d00fe0e442d9839d02fe1b6c36c86df180a0cc436e8c03021a2a3c179850b03621b3c3488827031e31e437d8b530f3a053c1bf831317b51496019839707361b6436f803d16e61e9c11681c1007e2fb41e485d70dba300c179850b0d9e1e6c0988bb30a4a0b023d3c6df0db216ac1ce8389004e00ac0f58c3f03522eb40458b528f371b6c36c86df180a16cc1ce839707220ccc196832715e62ecc5ed817f0262053c01381eb16a630fc0458bac8f1b06c409780c70f171cc44148716831f06c4413882d0df61bfc38b879d0e66030c1bf818f02551dfe5a9842181ea0b7402443cd8dbe1b642de839d07360f3401183cb17fe03645f689bb007e0234607410f8db21b7c2de839b073a03644dd85b90b561204245848717fe2fb40a9846f087a1022086c6d90dba1dfc210810d021e1a0a210c77f08421b6436e8107020a1a0a210c6df0db225bc1ce83910712003c0308063084200e45798b530f161b6c36c86df180a0ccc2a981af0d9e294c0bb478b827a0c745ed4789908a1e32210c5b3073a0e44210477f8b720e741cb81348efb20b43bdc7f10e651da63b4876b07b61de61338ce08ed7099c66a476984ce33422b0cd0708aa343a0aac56102aa33c41ef8cfc8dcf17dc02885f88dc71b7c36c86e30bb21b9a371c6df0db21b8c5f647678e7e1f9a3afc6fd0e311d6e3a381988e7f21143a3472f842a0762393c7270dba1b642e886808e53018c01c47278dba1b641cb838905ba174427a867e8e0b17dc117466d80da003a2b0c15507c615820e4c6df0db61b640e4866d18091be625f83ac8dcf177c5b941d9837a0762371c5db16dd1ade2d1869120de1faa336c60d171d072636f86d9039115861ee8d068a071b7c36e85ff0db2300c5478b7317da177c0218c36839318243078b8c82b31b7c36e85bd0b720e6c1cb822d0812173c2fb415382a6072436c86df17f21b6c5fe85030c1605645c245258d221e2441c88248a070724676815319921b642818bb1056e322a281c39707220b1a22cc403076510d625f81cc883f1b7c36e85cf044217e20cec7010e3905860b0871682a7054c36e86df033a172c2fc419d8db21b6c1c88389033a170c1d4c6ad0d560a3629d831c833b1b7436c8bfb0dbe2fe40a98b710bb625142de85ab0b9218146878f751a0e11b422a8bf282a7070436c86dd17f61b6c5fe86df17f21b3c0a98be3091217640ce8b8503a23da20cec28d0c160cc412786491fd61dea0a9c1c10db21b6c5fe86df17f206740198055136e06cc149848d018e1c5437c877b02a62ec40e88b850c160cc412741538db2067402b8a7700aa054c4db419d83821b7436c8bfb0db62ff42de85b9073a0e6c1cb841f136e0364030819d15ca02142a9833303a22ec4176843501c60ea221ac1af204506762de839b073a036404481c103921b6436d8bfd0dbe2fe436785b90b660e5c1c88077170a0a343058331181630ec12787790efe1c0c37e8747107a) (ReplayFast.packedGroup 6 0x92c4e849d787ba0f024eacd41002a39ba414c82907a5274610489cf8026072a4e5c2c903f520e641c81ca8ee307ec0fc826103fa1dc24e4c261047d1dc63b8823e908b08fc41cc1fd04c207da419c2b3048a076a381c3590e0520c635a86410c2120a622784189043019c06d8f7c903f1064406c3d908520eca400c6e51ec20f023fbc1bd0b911fd61f7802300b51fc622b83c28fcb0d44508404d8da6013229fc6d30a7d1bce0d78ff082eb05d437947e1851a3ef239ac5050e69043e36a810e87cb120c1f246ff83621bfa2cec6d50b391a3e36a868e82ef06bc0bb4179835e05e2364c6d10d911a3636a868c818f06cc06340c38366030a097c1b1025d04ae0d8812a825b06c409646b98da61ae235dc6d30d751e5e3f887e08e9f1fc43a746f58f2e1bd2391c7970e451c263f287088cb720a432d47db90521f6a3dec8290f791f7e41c87de8f2320e43c847dd908a1f7239dc80d0e751c8640687208fe7208440047ed90661fda383c8330e0d1fae41887f48cb7207c32d45a38fe6168a3f4c7ed0b451f9e3f585a28f431fa42d1479f8fce168a1bfc7a106fd1b863cf837e80031b8400046f58dea0002372c6e5000106560d68194832f06b40cb4199835a0662062c1b30189066e0d6819a8dc706e437146bd865a1af21cec1b307391bae36b86ea82bb00b40ae40bf8a2a02fa098c2fd026103660dd80d882ff06dc0bf41a9836a06a20d2c1b50349195e36f86568cab1b7c32a46538dbe194a328c6df0ca104e60dc8138826706e40994135837204d20fbc1bf03ed07e60df81f883f706fc0fd41f5837e07d20ebc1bd03ad07560de81d483b706f40ed41a3836a068a0d3c1b5034d10360dd840c822306e4088409d851a02724e2c6b50d611e8e1bf85a321061e8a3ccc37f062e3fd43cc47a58f320dfa23bc37f0f4a1e8a238c0610192020a13ec4770b5211c213bc277070a09f20acc37b051a1b7c36e85f9083e05624e0cf610ea90ca614683288ddb1bb400049bf8056048a3d6c7ad077d26ee00d83ac936f0f7c36749b3851a3d8a388c7970e211c3e3f2870e9357074433343a98db61b641c883890751248610381e4906f14e421347cf80360eba3e6c6dd0f9a1f3c5ae85d916ad209e36f86db1742182c5d1481b84ca326240cc3c3102f3d843b7481588b6117c6814813878618e4405c7d50f69202636f86d90ea11f463e887b48fab208440547a99ea21ea23e6c6df0dba1f323e9c1e70de3000437887648fa32084405863e851b0e2436c85c30db61ab4355839105191f0636f86dd0f811f3e2ed85dd17311f365d48b5b0bbe2e5a3e0cba716b2176c5d247bf9eba202a3d9c3c30f4f00043d988330dc91e7641988088f373f0c0f3477f88aa342a3b4cb770c5a2dd23b3c3db075500e6319863100711d6e20783b284f7174c13d43c7878e0eca3a8cb9517ce18bc5f247478d0e26ca3a2c1830e1b02640008f970e191cd60d780e505de04ba210c4210e691cce31c8419196e203a398cf530479103625082a701b1102e20585b708191ca624b85570b81044608882f90dc51c7628785890922170238dc5ef0be2017238cc025015d1c0e0d6847b01221c062d1876703350f9628083a307c91bfe27f80f702551bf60d9855102f11af6369854b0d791bee0008fd302891b8e28981348d9f06440f246918dbe1b742e68faa841f0bc410746498ba23dd2292c43d00ca0202281c71d08431e943e0407d81be01f21e6c81b07931fc438d439d8526123406143298db21b7433f42e780da1022140c6dd0db2172c33f41c980da101a0c7c24b198d0586276811a82970fbc1d9410f83620bcc285812b0efa1a42086c83f01831fc43a240a7814e2bc456d8143155d029e0538b35027e2f6205ec0dd1eb502ae380875081533fb432440a7828204f45a840518db61b6429b86050d55013619985530d7240f441b403b8b96172201cc6db0dba199c01c86df0dba00ec02685cf0bf10136036803b00a21b6436f8039009a04344b785bd0b720e6c1c48411080e01642ea80c904f207da028c04d021a017c281403b8db21b7c1cb8391058e07445c6803b00a1027636e832880db1b7436d8f9e80771b6c36c86df180a0cc401d8b5300721b74601810d151e0bcc28581b10d9e01b204dc0db00fb018c007406d83d22eb41ac82810865012641487308077012402686d90dbe25bc00786d90dbe0e242d5839d00a200e416d81a502761b74601810d151e0bcc28581b10db63014367803b15e6154c199817705ce1a32028c0390db21b747a5404f8f3a0dfa024c39d00c21ca201dc5b3073a0e440a5817e80731b6436f8049009a25bc01c80dd001d00e636f86db0db20e741cd838900c2018c01d827300722eb45a9808b137601bc03681530c5607240288ce28093013436c86df021a2a3c4b7804f00fa00ec00786df0dba1b6c36c839707120b74332804901f21294600403b80c2018c01d8c4a80fb013c36c86df021a2a3c2d5839d072e0e2404481a90efd014636f86d907360e2404482650155013e0278389073609d2027cc8f0db21b7c1338bac809b1b6436f810d151e01440268025004e02745d6804f04ce323a027c6d90dbe01440868a8f009a026c5a98027004a0e5c1c48420809b1b6436e86df180616f42d5839d07360e5c1c480d9003e0084027804d0352)))) (q (q (q (ReplayFast.packedGroup 6 0x287c214842f076633f208bc1111a0e0a046318457075234542de85b9081e16ac2378809177a0ecc0aa4031875216f42d58be9172a00c4017811108de045c0eb837b03d6318c68a8815104d045e018802f02222fa414686df0dba1b640c781ef0bf100c61948031172a2fa414686df0dba045c0888bf30dce063a08bc39b071209cc0118b7117e62dac04ec7cd07961f02018cb950736000c1d485bd0b660e5c0eb80310046036411a8691089a020a018c1d7172a0e6c1c4827305020ea408880310456318c68a8d070ef212a44f84031851a1b7436c867f172a00c408b809c97e70a3436f86dd07360e5c0c7822d0bf12fa65f48b95804e26ca393c9cf083f004c7bc4281850219240888d0f083e1b7c14686dd0bee0ea4617837b198a004c1ec85f903fa344c12581cb0eb212ec5ca428199ba099c66e828d0dbe1b743938d030222343c2fc85f703fa0f640f187650f720a025ebcbd7027a2bba5f7c2c90d012fae217830497d316f42d5839b071211cc13c87688a07140c1f34be780360eaa5f2d06f0fcd2f8e3f7882d0d192f8600d83d907592f7e01781f896e30e6c1cb802316e10ca62688328831f0ea40c78d1497bb00740ab4bdb84061b3a5ecc70f01312f3e010800e9793060c5e3c243144a02625e2c065087a108a5e1c03f0f192f0612f807e977b16f41cd838904f216ac2398bbd104f09ac4134bbf87b22e0a5dec429177309ac50f4b8388ae3fe20e4c64308aa2f92088c06d0752072408886dd0db633fc3328c8b170312d45b6c01916d328141d64b65885e2d920e4c1110bae0ea436f86db0b7a16e42d981c900da11342038b650c1a183c5f54b658dbe1b6c5ee860b17c107262eb85bd0b72072408886df0dba1b6c5b68b6917de2d945f54b698dba04445b48b8116ca18245de8bde97030ea436f85bd0b6601b42268cf1085e2f725b6c11116d21b7c2de85ab17722d9422a846d17c92d9608886dd0db6199c1d4839b0722176c5b28b8317522db25b2c6dd0db6199c1d4839b072218245de8b8117522d925dec3a90b7a16cc036844c97731b7c36e864317d12da6681811117720a3436e86d916d12ee63d88f7f172b1b7436d806d0cca321467a84b517292ede307823e976700bc1ea4bad86ba1b224f4c9e90f41044632485d707b20a3436e86d90d0219fc4d9806d1f3a0554088802117592ec642686c8975b085402f4ba983a2097a5d3cfc908312e9610281e2973b08bc02e4b9b842a075a5ccc3bf1a0d2e5600c83ac860b006c18243a98c020ea25c7cfc50ff9287e50f8418971b009c0fc4b8b830602625c2c20503c92df601183d496f7008c0074b7991aa236c31788c096ef240c31688fc8227044c0d243cd8dd60f341ce4b7596f21dd25b9c3a1003629525b8c02f04592dbe37881e485030f04268828096d709ac1338c4a83df07bc3404817902e08fa3b4c6df0db21da25b4cfa707812d9e16d81fa96c308545ad4b5f8c021fda3b4c0390ed22dea01cc0390dbe1b645c3862f17152d7630180650882108a5adc02103ed202636f86d9101200e45cb862d17352d661ed83ab16af1e541df4b55907e1aea59ec29b0ca92c8e1b681a6961714ec06f84b08f4f1e9c1df4b0187b217ea4e5c26113952bf622a841895f3163c2364af7993e326c1cf4af58d720d6c59b4a6b8faa1f1c7af845b04d629ac11f4af3885e0ebc20d84b50a4212c2578cfcf048129ce11583f914e6075c1e982a114552b961b1831c95b712d42574ac98bb20e9a55ac4b509552ac62688a938a76037c25949f9848a27e2548c6ed0e76051a547c33d052a0e7a526ca4d1e052a367e7823e83ab07f40ea4a8b89321962544c0011efe3db2543c2a10ca929fe2e78a7e950b37941ee8d20950706040814a8187ba357253fc21703ed29f61f189e094f31f1c20d4a7785fa08d2114c22914eb0b0c0ec4a7384560fe42fd4a1f943e1f2a536c68b0cc929ae20c860d0c7129a600a8d6094c71bdc4084a6188060ed252dc4ed02ba0f542488a5a94bf00dc7e64a5b87aa12cc1fa8a3694af1ba451787c71051295652a8015002238a252acd65003234c2529c4b1095e136c51b4a4f9ef2072a526c3dd13c1207e22b881e949712ac26883b507b20f0240fc81f077d291e00c8e26948b14848064a438286026251fc4cb076928f625a8a3b940a0eba414c3d9105128e629084d1096528de29585310b8128d600b8e3494671d4c4e74a31819601fa517ca05075528b600886ec9457124c32a4a298d6a184a513c6430bc5086e10d81f682fb058c0db817d0b8128963878774941700bc5054a239f1a1062510c29904e9287e37b823e94370fa41e949cf8406273a50cc26b047d285e24783b29417173450543bd88aa0ef250ac0131f99284e2148614942300a40168dae8e9f1d3c1bf4a0f8a421072506cf55047d282e1f683d494133e0420c4a078036004c6b84a059efe0002501c5210835280612581ce93fb099411f49fb87be0f024fac24513ea27e60fe81d693ef07f40fc49f5885218341d983d90bc527ce1f18d5893e3115c7c384188e5f1cbc10a82c503ee07e41b3839e93df049c00881010e561bb218dc0110de90c6618c831a93db0b0c10981d893d7126c06c431b86360e7a412c82513d30d6c35c4447888e0eda0eac2b303a9279e0088fcc93c310bc00a83aa93bb) (ReplayFast.packedGroup 6 0x173c0fc805f0bfa0be42e043bd88aa0ed41db83d908523fdc1de4bc187320e3c0db81bb178109ee1b7827a99a3156c36d4b8799722e1a664c2ff198f146409c4c1b998e30c41028c1a998f080c1048cde998b09ac31c4cc1822a16340d244cf899a133c1c84cb987aa12441eb4ca39f62090264fc33d058d3266212848f084d323e30086bf0d6127461f1820913a2178c3f6875496fb0fbc5be497d802a25f2645c45b1fbd2bd62ab83b5092e2bd23e6c35f03b61f340ec472f891e16ac259872f0961322626183b4990b17341f685fa98fb085c2fd4c798b7e16d42268c71837606dc0404c6d837606d41cc8387016a02c4013827493bf06d40dc89df01f22cfa635c1fd0bf9319e3dc83be98c706ec0da8fd888cf06ec0da802908ce02c262dc1fd18af078c65343cf89d60f3a625cfd50395310e1018304987f32b41ee8c1682c306d40dc80dd02c130ee3498666986f009c0574c2f836a06e4001806302363232615c049009d309e19986b8983f1a3c837871698270b6c08c4c0f81c60ac2605c5d303f130162e586930bf9300e38386e498030f8c1ed8c2897ff0be40fc4bfd85fa0bd40fc40b784b6076a05ac0b5000602da5fdc3f900460f4a5fcc05f00b2143c24f839097ef117c7d1478b85e6142c096878b01892fce045835903352fc624385490fcd2fbe215842d0fcd2fae17b829703d208d25f4c2f30d192f662c981a8979b10f41d945a58a2a14341ea42598b4a16c4239425384b2094c028425784a2095c0284bbd885e1cca5d1ca7b0cae128402e4ba18b9e17ea5ccc2150042173c53f81d917362e560fc836705ea00c25c4cbd9101d2e1e20883d496cb2d945b8c45b08be3ca25b5c3710b26069a5b2cde708aa37a228bc51b0a2e0ed259dc29b0cb12bd62c083910a1e14341da4ae1876e10941d985150b06155424883908fc316043f04a098c8618521d7ca09075d2a3e0ed82fd03ad1da6017876894f7127432b4a37842a28da52dcf2b07ba3c92529c55d072128de0eb833d03b128ce10b81d693c700bc1eb49b3891e11ca4d5c33900fd25f61ee83aa904f049c02545f58bea08da40ac537096520261108b5a8fc3143c1cf47cd85ee0a7419b80508f8306ec0dc8021042a01620aec5d102b91dfe10181e314661d723bcc1bb036a06e453d897d011a278a3b5c7b90ff51da62ea83d28eb7170c31486270932195a3a1c49d0ca11cde2c681a28137007c04d472f8a1a1ca62c483908e3b14dc21246e7885e106236fc2cf16dd1b7603080c908e2020436dc34302fd1b6603486918c0a10922d0c5990b3e16841a88af48c1f037427784ae85c30d2c1708b36821b154c3078177021a1aea324c2ed0d1917a628f83070271170628f8134824304842e485e90cad048630c8654823b047400281208b7b17142fc45b98a6e109400484b08b6711241d945ab8aae1574258421f843e0b540fc403180622a3a2b0c03114b512a6018872e82fb00c40be44358062294a1d4c031146d0c660188318873f00c4394439b80621c721cbc0310e6d0e4601885c080a30e7c018c05100610e2609f8ad886f71d4c0e54329803610d41d642e78bc627e430a4155889e0552166c57f06ba419a146c6430bc23fcc3ea87f885031cac07e41ef8fda289a0f5cae1167604f45e6418f81be14ec0b14159811a022c50f41538b8e1aac0af86ac822f032402d4111806e1bd204ec177073a1d7c3a1406d8666154c0bb80c1107e1ae2018c649006207744d9403980c206f40074031806216f42d5846c806304440188281013a33840368159022e00e40048153031e098411f8a1f0ede10a47b083b307b22e620c7c5bd0b7202cc3b480c900f61d6a0a9c3a91a2a0e6c1c48c6304f209ac0f741178752044468a82810dbe16f42d9844d19fa10bc0a98a1f0c5e2fc201cc15900da0ea40888d1505021b7c36d839b0722045c12f8b89170e182401c8a1e82b304442b0411780da06fc018828d07360e2408b8b611ede09e208bc1111a0e00c414085bd0b72103c1d984291ede318c08b845702ab098450f406d822209140c78b9b00da16f42dc840f0752044468a82810b66113467e815516c90276140828d0dbe1b742de85b90bf217dc04e815904560b9a0b3c4551ff105661d48ce30dbe0a3436e85f707b217e40fe839b072e32e4116824b08062fac668409d80da0562018c1eb059a00a45b582cd0046059c0f58031048a0a041cd8397047e1dd425d8329183e0dec670823501390dee1d48ce3051a1b7c36e85f70d220f644f08cd0865300c4122823f059a008c0b381eb07360e5c1bd823509520276194809c89531dd461b89e719110dee0188245047e1dbc7a8828d0dbe1b7425442cd83d600c408882cd04c20dea254c5f9079707f40f1437b848a08fc3b78f51051a1b7436c837b19c22fbc0f3437b87220e6c1d4825f051a1b7c36e86db06f50b360f58031048a0b321bdc9ab0bf10b361bd828102220b3414686df0dba1b6c36c85bd0b5611b40f787790ed617dc1ec83bf0f6a3d7c3e38241083a0c2c29086ae83df1b7c36d81ef17450dee0888281051a1b7c36e85610bf207f422a8cd50ed63e42166c3a91a2a342c3bf83a919c60b343f041ef943e18245d041eb87220e6c1d4803104be091414085bd0b7200bc010802706f60444683840f18c6345422b811704c2)) (q (ReplayFast.packedGroup 6 0xa3c3c44035809a06d40db80c1153a151c0dd899713b20a4c0da81bb132e06dc54e8c271666197432f8b2916320bac19587890069030602689d9037606d40d581b7027e15cc4c280c1014e1b440f58ad5091a06140c38ad70cba197c5678ac10a82141407481898f4241a425e41878b6a030435986050b8606ec0db804d027e26140f58ad5091a06d405386d10ae627642df82f30a16062c0c685d9159606240db804d027e07ac0c38ad4831b06ac686868f0a462f920c5c68b037606dc4c28ad5091a06ac2df85b50bae17dc347882d0fde06262a18541159a2eac567418581821aba0b8c2f30a161a3a060c1b7009a04fc2df83990182195456a40c1809a04fc0db80c1157606ec4c2857313b2061456b850b030e151456c869b02e22fa433c867b10462b44562873f01f62fca060c0c1009a15cc09f89d9036e0e640c28ad70a16061c2a28ad90d3605c45f4867904f619ec4118ad101122b1439f80fb0335061e02689d90a160bcc0dd81b7027e261424686d70ae6338a0c2c387036e04fc4ec8395036a0e3c1cc81b90ce619c4562811d01ea3284321869315ed05c60db888b0b9103060dd81b7009a04fc4c289d9036a0de41ae8189030a0d641aa80a715762b140f5867315aa2b5c246878b007a2acc0f486fc809b01342df83990182061a0b7c8250d1d03060dc804d14b203045ea850b05e60b4c0db8ad3037626c40da8b2d03560e3c1cc8293091a33845eb818b02e20cac197816f175e2dfc3c6803d17522d8a0c5c927037229640dd89b1036a2cb40db835d031206141ac8355014e1e2c5c88bb5086600cc01e8beb16c505c60c5848d05261e8c1bf817107921dec1ce81830255062e149818d03160dfc1e4839c81830b4c02681b914b206dc0dd89b1036a2cb418780c105de0b941758b63176a2ebc66e867317a6029c246857f037229640db8ad3036a2cb40d586610cbe2f445eb854d0a0a27a2169c04d0b7e0e6436b81878caa2f4a060c04d06ee0c3c06081b914b206dc56981bb136206d459681ab06fe2cdc3bd835b030e2d8c01e873505a62f420c3c04d06ee0c3c06081bb136233740c3848d17a50dde0da8b2d036e0d741aa80a70ce62ed2187c1b7009a2b4c0da8b2d06560ccc5d7865f17ad061e0dc8a59036e2b4c0da8b2d03560dfc59b877b06b60b4c5e8854d0a0a03943d1818702550b4e32e8bd70aa61ae2060c1bb13620a3c1498b6319ba2f4a026c1bb036a06ac4e682d3027a0c944cd804d0b3e166428285090a162d1c59c8b4d01820c3c1bb8477051e0a4c57f87a516950dde0da82eb0cc22c6a187c1b51082197444b40c1836a06dc1a58351164219cc053404d836a0b4c09e81bb13360c944e681ab036e013457f803d051e0bbc06080a703d62d2c36b848d061e0d2c5908673169a176c60f80c6861f0bbc147803d06fe0f2406340c1939a0bbc0dd81b5027a266c147803d064a06ac2df83990da20d441bf83c9018e1234187404d836a0b4c09e81bb133627340d581b70bda01341bb82e505e60bac5908b4d163633745a5848d0ce6029c33b8b490aee1b2442687ef0cbe337a026c2d3027a06d445a81b701820d341a58351161e2c8405384c1169e06d4339804d16991bf61cc838704e913060f4839507321a6c219822f0cf61fda0f5c5bf07321952060c2d3027a06ec0da899b0b7e0e640608293061d0306169813d036a07ac58d89cd0376266c0d585ed064a013c024837f07921e2406084770fae21044c68663168e153401a41eb83560b4c09e85ed064a013c02489cd01c607ac097403581ca04bc37e84c1006a28ba4c6c2d3064a04f40da8cdf112f1ae45a747a58b7e0e642f986588f1300fc24580c68bdb06d436b86d5169633745a641eb836a0b4c09e85bf073207ac36b830f8caa2d2a0f5c2d3036a04f44e681bb133600fc59c803301c622d419285bb035606dc2df85b506fe030437e81eb061e2d1c1d88411089a17b42fac6050b910c3e2a6817885a727341ca81bb036a06ac0db8399154e26341a782d315de0c3c32f865d15862b9c19082eb01d214146038789156e33745758293009e012480c812f058200cc01f81c10bea2b723c4c03d051e30ac097430f836e0b4c57781b5154e0d3c4e685bf07322bb4179850b0f12196457587a506460c841878ab91586225c55b85db19cd225e1c7839917511e960db81bb131a0a4c28582f30daa06ac23b882f17d11e260db8aed0daa0e3c0da8aa7069e06ec4c68897035616fc1cc85d70d1e19544178aeb052611dc191832115722b0c21986b30b862ea42fc44338d3600ea169c1b5036e2a9c1a789cd064e0b4c57682f30a161b4c0db81bb131a06ac2df84330bae1a3c417847705160a4c55c8a8715d510ce36981b7037626340d585bf073219642198aea85a71ad435783270da606d40db8aa7069e06ec4c689cd035616fc1cc8673158e03d4172865515d60a4c18a87a50f120b4a676c7e70fb6135a671c1ab17c52cc60dd81b5132e0a4c5974ad7836a06dc598813f15ad0e260da81b7071127660da81b70372271c09f89d899c30ccc179850b052633840ce847703120e72219c29308653386417868c99bf04f42a98b4e939b06d40db81b913ca04f44e646b78daa0bcc28586b699bb16fc1cc85f10cb11d3e07a82e50e9e066a1c4c3891665335606e80050442) (ReplayFast.packedGroup 6 0x4446098c8c813b1f0462b404d806a06d40db8165014a32d40dd8187195e05646228061009a305c00e8c6302aa02ba026c159188a06ec0da809d08361f143e58f611ea21bdc11f8261009a02bc38c8029004e32346568ca7077e0f0c02080fb03c902760948159181215cc30b86150a8a0272094c803100a32dc37b8419009a08fa04ec1ab036e06e4246839d0e261d7c39f87e9032a06640948375069e02744e34187830e06d40db8165006a32d405281bb06ae01d42928cab05a6305c00a83110ae60cbc209808908ce32b44be87ab0fe6185c30a830f073a06743f14311806a06d40db816505a6305c65a81bb06ae1494655818700ea02942dd85bf062231142338cad187e10244be8add0f561fcc30b86150aa602741928bca8623005418842d3836a06dc0b28035196a0e641c7835704be1f04653818700ea0ddc62282d313f90dde0db81bb0a4a16ec2df81b908ce007408b80590456101a1abc1bb036e019403f432f988a0c460458a8c861f151429442d38eda1ffc30b86051389063611581d6830f00d40da81b702ca061c052418b9f3210620c3cc7100c201946228159195d050634985f681831a4c2fc40a7802e31a2052c035036a06dc0b2818b014a029c34d838f196a06d41cc86431966172c21987f7194a097c12588a2814f03040538325014a062c0da81b702ca00d465a81bb0b7e1ac43028caf030e0634304819b188a0184636844f15f2050450f419b88b62ee20c6c5ad037606d42df8b4f133e151c04e808908b611cc5a24187864a06ec0da8399070e182c11c8b4f133e2c542a3819a81ff0bcc28580fe814f03040da8b2d0a8e22ac0dd8997014a062c0db8165006a32d43218cb30076181434d8caf16660ccc304860b1f16116c04e40a5831600d40da81b702ca1acc3578605014e2cd431780a51611029e0da81b702ca00d465a818b0c8632cc35986050b861abc06081bb07320e1c192818d0a8e029c4d08187033709e4044809c830f06d41c78399162e09ac1338239188a329c582802714fe097a053c547196a190c3238645181206d40d581b906a215c431780a513a6029c583865f0d6e2c4a052c399070e09e40c38399070e09d413c8cb50c8632cc1c785c30c8216b40da85bf08da029463c83ed190a17dc10b865f18d2329412f8ca9056e092c581418d996a190c65986470c8230242d681b5035616fc1cc8387037227945a883510c5e18b45878b41014e09e42368b1b014a197c2fb83ed18f1013613081bb036a113c026418b836a06dc0b28035196a062c0cd86c705a609840c686b50c761ac440788110c0a32dc37b8caf176e1062169c19b031600d40da81b702ca16b40dd85bf073219545a1818d0d6a1ac43028af908e609ee014827a831b32d40dd86c7036e063431a419b831600d40da81b702ca16b40dd85bf07321acc35786550c0a1ad45a1846d08e600a40cd827b80c202ba0cdccaf196a06ec0db80a5033610a4040419b883220743e1418b806a06d40db81650b7e0e641c3844f0316066c32a8b530c662c440c38278833716fc1cc8655089e06ec0da899d03362c44026c0b50099066e3638cb504c206ec0db8637031b201c3ff86110c2610a412280868317113c01a81b5036e059435a86b10c0a32bc22d8c45030f018463640c1836a06dc2df83990182195455440c1836a06dc0b28035196a030455686090c162a7c54a86af0d6218146578075030e113c22d8c6d1889061e2d681bb036a06dc2df8aa1143e2be4239814184c200a405740c1836a06dc0b28035196a190c65981bb12fe123414981b9137a2a9c54e8883181206ac2198aaf06a215c40538a990cbe198c5558aa30a161f92053c32105d60ab43cc404d811e311201ac1b5036e013401a8143028207ac55481b9137a220c05385c3018219e401d867b023a2a9454d80f91942190c64d40c1a042029e06081b7009a00d40a181bb036a05044bf81eb1552123414986d7037226f40d58187155a151419386b9107e1fbc28284ff0a162a8c5528aab0cc219c454c80a705d616820c3c0c1036e013401a8143037606d40a0897f03d62aa424682930dae06e44de88830356061c32f866315562a8c2e482f30a16150434d87ef014e0d44188837e830f06dc0268035028606ec0da814112fe07ac55482930dae06e44de81ab07320e1c54c832105d6061c053835106fe0f243178a9704f202241ce4187836e06d444181858d361722060c04d006a050c0db81b50282220c2b685710ade2a940538185154100d60dd81b50b7e0e640608997006a12340c54035836a030402689d9036e2a7401a8ad70a1606342a381ab030e029c2b887ef105a2fa20c3c04d13b200d456b850b05e606340da81b701822a742a381ab17c601340da80c10ada15bc5958b27036a22ac0c2c6790bea16b42df84eb08d900d60c681b5018201340db8187030a00d42b68571165619c4053418d836a03042df83990dae062e32a8b2e830b06d406081b7153a01344ec850509fe14245948b2b164a19c405381851662198433b865d16322c741c4832d01c60bac1ab86f2830b16fc1cc8184830f06d40dd89970b7e0e64246848b165e2c940c2c5ef0cb100d602681b5036e030454e85470376265c4ec81ab0b7e0e643f787a10b4620fc7f79069033a0f1401a8b2f0cb233742f78afb164a))) (q (q (ReplayFast.packedGroup 6 0x3b9400b8e3e95b3117c56bc26d0e89291e00d8a4695ab006c00c8e2495a7117c1358bc895a3005c15b81cc959f0c546514acd80260adc1678acb84062b2625681cc958f092c562c31515e125f61ee897c95871ad430b49c580262712560c3151577092c6514aaf8b3e14dc5574ab9802e2ade15b8f769567092c3ac8775108b21147c7497f856e25fa557c429084e28ec22784b50f6613442554aad898a12aa555cfcd0eea27f2554c26b08be204a553c24b13f92a9637a881119892a8e22f87b295431a2c2f24a01802e0adc5004a9f85ea1a1254ec2cf17092a6e363863e9533032402c4a95849629e618a824094e70f6c00c8a2e92fb2d5c4be4a5f87b635aa52cc1fd00b1293e0fb81fb05ee08da3b5c3bf0ed6289a445c05b00b20f640fe83048c2b222c30a49a5934a1d524d0c42913411eae3d58a7c93b3032400289d893ef0f741df49eb87be1e9a4f4c381070a279612f856493c70f7c40049d9822e0e261c4805c93a304d402c49a58e0e26924e6c009138d0de61ed8b5706f10cbe31c832f1749271e064899d0b0e02c24e2cf7913b926f614c80509373006c50287ce936b190c12589d09363004c00b8d36933b0014004899c935f099c4d6c8111fe5269600b83df0412209a4d1c2671519268612280bb0105267e502839c933b03247ca80b113370db40d247ab885e29e43d5499783fa289a4c9c3db0ea63dfc3f58f8f06f218342f149918496293a4c7c3db140a0de42148423089e1e9a28ec3db00321f2209ad031026a147402e456580fe020c2b2817e931b112c1c8498b89a206aa4c4c42f14ad261e15082a701051196232866e930b01fc4f58084930700141fc805e93030cf412f497f84963dda4bac3e304120ca2493c1b7037601fa3bdc3db0ef5225e24d844c8c2f073c30b888b8fe61d5a426c4d10d0920fe22781aa905b0f6c3d3482587ba28ba40ec22101aa101402e4807875212aa3f7c36f0d011f961af80508cdf10dc33747e3867205fa394c42719321ca23eec02103f11f5e2c381a28f4b008403e47a39b660c546d6479981020d0c041478d88aa37fa3c4c4db07ea12f212ec3150485095612e825500a11dee1ee8d288e9f27dc0e6473d8442017a39ac26717491cbe2aa855d08491c761ed83c08e3314dc2cf872f084d1bf601183f907a91bce6f4842f1bd91ade345867e8d2310a43e7467b87ba080c194466f887e0e42323c29b04e5191621483d9145d18ee0d8874e815306cc05440ff836203fa090c29b02410b360d682cc8c5b173453945618b9a1582254c021095105f6031817c8bdb06c435b45c183662fc2170c32105c10dd657084228663123c1ba410d866204320a0c5cb028103062e580c08b73154c61342338a3204d2118c233072608c22d0c3ff1911087e2e5821e8b3f181438e45998c0a16e2192c02b0649151e1b48cc082c300b40b045418b9a2fea260c37117b112f62ea8bb288cf1f045cc4433860e17021cec01507c60eb21c4c30302690dfe0df903486f30f6c5f3437589220eca199c38507260b72197c7d50ec10c962e98b668623141c2ec868e861f0a5413942d384b6075a0f5cdf908aa37f20f4c393071a0b1a0d5c5d113c5067633785c8830f07a413a41658fde2d52054c293091a02a20acc5bf07321a4c32b415580ca1092094c1bf201d00d6647803482230b7434440a589d612ca04ec399070e09e2026c60300ca110421240358b7e06dc0dd809d048a01fc03280610b5a029423981b7013a09140dd81b502ca00d403f8065195e021c21484190f8a3efc0308c45009a26bc11c8096814b06d40db8165006a027412281bb00fe0184622806508b632ba04ec09d085200d40da81b702ca32d46388065195e10bc6588caa813b013401a81b5036e05940dd809d135a26d4638898700ca0554657409d82220e3c1cc825f013a029402681bb037a06d40db8165006a32d430281eb1372190c01d8cb2814b02740888075036a06dc0b28035195e106c3e586f7047e09840dd81b50336099c6228c37194d027602681b5036e059401a80a5013a06ec0db8985196a09043b687ff02520ccc30b4129837606dc4c285470ae641fc0bb409d814a15cc0268035036e06ec0dc834f025202744ba4129814a15cc088838f0732097c0268035036a06dc0b281bb025232bc30285250d6632ac0f581590a8e0c940bb85290fba1cf20acc34f0ae606f40dd81b7131e056429487e30156065c07b80f5131619f44c14159996a06ec0db85450a82264c30b89891006197421984bb13222b246594129809a06dc0dd85bf0b6a104c2268155025215042658988825302941a78573006a149c3f180ab02510556052834f0ae600d42a3832502ee1cf439f812983360662088c04d006a06dc05281bb010e268c4d2898108520d3c2b9809d8a8e0c940bb873d0e7e1f740cc819b0a51013601a81b5036e0594052804d013a32bc03284290d2102762148cb5037606dc1c78399085e32ac043824504be0204001806107663114045823f0ede1dd47b08f51013a32dc0308c4502220fb440f8cac813b06ec0dc805903fa0272088c061188a16ec2df8c17081e297c0048c8d09ea30ba026c1b5036e059401a8cb5014a06ec0dc804d048a092c652807f000600240308065188a32bc045808d03ae10640fe87c50f963d4404e8c1718b6) (ReplayFast.packedGroup 6 0x99c5f948298f5e1f2c4144ab5956a0eb25cac0df01fa006c002800d09d60f5465c85c907b20eb41d584b5085e12ac65787be96c3001454c4b25830626264c486ec9587060c5d786ec94af170c349867f0d36199a51bc2b3158528ae34981410bfa0a9451549898e56040a427c605084d07563e081d4900f02ac42747c38d2619a2316c267047e27e40f143a784560fe41d3898287eb0c5464243a7886617f207ec5d1001a17d407e41d5946e2d8410a8b9b03f2076414a836717fa014207ec3a703aa03f459280df1c2a181c002862d1a5e00541fa43a781fa03740ea8607000a0e9c58b8e0f1c2210bc3e1862d1a591f0e002801514ad0e9e07e81d50c0e00144c48015074e389c722862d1a690e9e4c4801501fa181c00283a70f8618b46088b1b095234ca3e1cd3109d61bf21d3c0fd03aa321c72b8d3d085e001427583f707aa0f5c65c83d9089e10643e18f7f100e0e9a4c4c0fd000a2e544c48e42972b00144c480fd03aa181c60b8e2c96531a4c33f4829885e20a258dca7f042e07645ca81d681fb1744173801901fa0fd60ea83f5085e32b21fac0df000a2ca465785cd07e903f60ea8b1b01f900c65fe80309637174400c860718de32cc002800907423cbc5d98b1b1e0d326e1b582dc98df00643038cb3182d2c6e10b8b1a982f00342e4800500120e8460b8c6f1636085c10a84eb19362e1a60bc0dd000a32541fa8c1698df12a466c84eb19410fd61fa84eb0d2632e433f86cb17c903f62e88019000a03f44c48ee896570b140ed4b1b83b2075c0fc81f717fa0d9c63c825694db1ad45364a13801a17220f6c12707c607b2414c8290755075620881d488d71ffc50944118ba20b9e00685f483ab07542088e4305ce389a208c1d50742104423582e78ba2190c17347bf99360ea2173c4eb085e00141ea83d707b2113c20c87c50f861fb43ff82e688d710bc23544a9862a0b3c7ac446b800a003463785d109d617241eb8cb91936113c5f286430e6611ac1358d9c882338b458d85d7000a003464085d109d617241ea83d71972326c321844f08221efc2548e3883ab174465981d51dd217445954bb384ce268c37282451ea20f2e1e581d69657006400284eb07ae113c672800d0b92175c1d08643165632d47834b2b84ce2eca0eacb2b0ba20752552c45b17d1075665981d4895327b425441d58ba2075400c8aa48f7f099c16787bf0c7133761338cc1859e1f4a552c00d0b92001406f84eb195e0f5c65c8c9b089e2f942358643154a371a0eac5d103a92e4e32182e68f9b099c7a68a630c71075600284eb19720f5c1ea800d0b92175c30383a101ba075464a8315193632d43a18be5075239fc321846b0b1e12ac13382770d1219fc33087cd1725075600c81d50742181c0048c79000a13ac2eb800d0b9200646508cb593da326c5c384a9973609442544ca187ae113c65c8be91942377a0eac2cf1f9a0752403c4b5100d32ce217801917512cae00c800501fa2c9c2178b2a81fb006407e842f003232b60028b2b8ba2295a07ec005001a2cac66185d109d60c542e48cb9190a3b7c07e8dd3194313c45f28c9b898a1a542558c898d421992642cfcf1e9931c627581aa98b703747064c5781ba037c7314c4b885e3e0a18dc39d06361eba61fc20517b130de1258a18985f3de45684c27862a307e7e78fda982f037474e4b2b96560adc5604c139f9a1d945c24c0f9f7e02625a6cb8504da2d343b04c098c861cca0eac7870eea1d9418a8a79056209140ea81e4980f00541f18a2e8df73f341358f6481fb060c376872b1f9a1e1c3ba8005062a090c37d826103f60b2460780fc8147028c1f34bfb83060c545e3498d888a26325f9c24b047d2ece5d9863897e31ef43a04beb889e2fa6135874497cf0f8c4134be587220ea426484aa97c7082456844b7885e12da231c46b08c60e42278c4f108d60f5a5ecc6f120812f5e3ac8ad0896f12ec65b882917cd0f861f084b707592f563218614932f265c0fb4bd3870a097a5e8c26517492f2e12289c88a7b14f4212463d8d8e18f25e4c6f117492dbe1648b6e9773116c3994bb78b5e27625dac24b15192ece7e6880e951b09ac5464b8997123fca5d7c73b02912eae22780989753001452b4b99862a3d32232c42708ca10921fbc4e107ee0f525c8c26b04852e161678fa4908b092c00d800500021ba43a98f5f10890fd61fa8b7f89c20f52025c3df024e081c02545af8b5e16dc22686dc96cf081c0f14b6381ba3a125abc0dd1d192d563298743054e0a9402e4a73885e29ca5a9c0dd1d152d4606e8e88969f115c7ef4b4d8faa3fca5a5c0df1d812d2606e8e08968f115c7c44b4589a21fc25a1c0df01ba39725a0c0df1d552ce606e8e6e966f03747054b3581ba381a599c0dd1c212cc606e8e60965b037c7654635a0ce18d2595c0dd1ce52ca606f8ed2964f037c7544b2581be3882590c0df01ba399a58ec1af036203b258dc0dd1c1d2c6606f8e1e95f3092c57c49ab9356159258bc0dd1c092c5606e8e129627037c7114b0f81be03747344b0981ba39da583c0df01ba380a582c6f508ae2c0e3e5841895ff1f2c57e4afb859e383a57ccfcd1eee2bde3ba82ad855a0902577c59103492bb654e82050eba1d4c5684aeb840a312c5d24a9b95361a22573c42914750f161e2884095c33a9400b8e1a95bb)) (q (ReplayFast.packedGroup 6 0x29660dd81b50b5a16fc2368399070e09d405a8a5918911a961cc81bb036e020421485ad0b7e09ec2368c6d070e09d412285ad0b7e11b462181b70372340466c8c5908be09b45558abd143a0384640427b8d4a091413d81611872019c6248c4d1882099c1678a0c987306d40db818e84f71a941cc838704ea06ec0da816104f630ce6248c4d188a12a46204b1f8c02384a52ccc3d04ce08fc3b78f510eea06ec0dc89e71f22296460646a58b5a16fc044847302ba0e541c382dd09d6174430d86890fee1a94351803493bf06d44ef8b1e980306ec0db80090101186e30d8399071e097c0dd81b70102002c30085c9180216fc1cc86570d7e3eb2600c399071e186c0dd81b70102097c300800b00752fb622a845b18a91e3e0dc805b0f1e01625cbc5cd20492dd65ba823e934f180401d461b860a0e641c7825f089201d430d8429048a16ec0dd85bf0372269c6128b970042016c02c822106fe101a5cbccf3172e00740cd8c50972f0e540dd83990372016c02c83d9045e0fe46778b831ff231442278c62934f0c141cc838f04be112465e8013060a0914214838f0732097c2248cf30dea3f343e587751fcd1d461c3831c8e8f002429b84268d0f06ec0da8686860b0c1403a81b5036e0e3c1c38747006a063c18e474784b60e8429b8c788cb3181463a462193320e642df8659074216ec20486210e8e1d4462f845f1a0926666008c3307ba3412445c015003230423a3c5bf074216ec2048c010c861d445cb863317d91a1e3438747134e02444cc4747837606d43a346218b7e16b423a83a10b7610246328c391a120f7422f8750860b222c214838f0732097c220861b0c420c12445c3a10b7e16d4209844d0c3631d44454fe788360904290830b00693f560cd8c4082fb16ec2d681b5071e16fc1c3803502fa0c72445c5b50b7e0e842098075089a096c21484130b5a06ec0da85bf07320e1c13a888b015e02d4014846c911709147f3888b1fa93f9e0cd8c469fab066c60687271891222e122888b00460074621cc4303363152621c19b18922e861338455143d0c161228cc3060a006c4458021003a33645558c58911706ec0dc888a860b330c621837f185a0e842dd85bf081234041ee830503fa08245d08d0c988730b46618395073208b466c8c4307b20f8c1ee8d0d1faa34020f0c02d03c13f961f783ed04693f6618186e29faf0f6c3e44fd58b9a17ea11bc1fb004208da7e9c1f9052e07ea7e8c21904de2d6a7e4cddf08aa37722afc50d0abe0e42421c369023e068a3efc1a5034e009408f47a18aee1b2442186b88a07141c02085df0a060312294c4150a861e843ef85289f830eec1f34fbd80ca003a7d8c6bf0ccd3eb62e18624841b0834039c073105d3e860df82dc937b0d9c4de483b80463e82160c83b20320b027d5c8ab001d167619c831c86fb16741be868e9f4f0b742e981f69f4717540ea4fa18ba20f527cfc4ef15253e7626484b09f33006c4164f9786b206623f2c2f50fc93e4613381e29f1f0b6c01581f89f1b248410381d317cd3e2600982031fad3dc627384b28f271cbc7b8419383261e4a577c0af15de02ca7c3c4a10cad3e060028e77095d3df61b3829b00a13de6093801101dd3dd626584ae9ee314343944f698aaa14342c083909ecb19941a082c69cef39dc1da4f63801a12ba7aec00d09653d6e2fe85f7054a270a7aacc99029a109a7a5c6670d0a0cfc17a82c685f70bd417d86669e93003425844398fc210e41cd84269e8f162c3594e77876e1f842584e678b060e42730c5c505fa0c042fe4a53876a0ecc2868a52979f06fc5e74e138ba21fda5edc3dd17b528ae2e58a2a8c770d5431d47038afa1c0a025c01100951196032846481531b5c0544121893a0482166c6d105991586016856098eb06fc63a41d580420752083c5cd020d209e00888269663037c59847198c0a1c6239ec0210e790dde032837695eb2bd41db42718ba609c2278c02909e10fde2e883f6903b008440e47a5837e1e9208bc01d022d14f6035853c906f01ac41b46fd8b9a1bf2701c0c9003a01726d6c0191f99358604c85211a2b0c2c0c0816a9a2718041bf4d0f866e0c72685c6bf0d55341e24e8a869a07173c0df85f48fbb173c11087dc99ff08ac0ec4cfd8b9615041fc8a2a98df31bc5804cf58d7e40ba678c2fd0cd1202e7f9880b077d339e35f862696033d847a883bf1602078a29ec6050a7920de30288368c23190c30885e08e6307640ed81fd048a1cc40f14b6183b2076c109825684e30b6413881fa826b04d45b04ce3828233862fe8cdf854a195258dc5cf163532d63498664996708ac1694cad8d7e18922d8c5b10db9328630086051e61321e15180d8960307f45804be780322f9a642c05f00b60a8c1174c6f8c8218e260bc6f11f49260e35f866a874f049c0804107874e1bf4115810713052e5600a8fcc8293060c0a44af7848a2b12536c7d909b10b9e006902481fb174417380fc8f7f0a7c4c040fd8f7e03f400d88458496268a3dfc5d114da1efc783884501f91efe5ca800d0b9229b407e800509d60f5465c83d90036092c56082b715ee320425d87bf15692e5653680df01fa387c5ca87af1f6e2802536c5d114d92c0e37a845b16052ea60fe8ad094db10bc07e801b1751185630a81ca8c2329b43084bfd840612b62568ad0975f) (q (ReplayFast.packedGroup 6 0xc0fd8fa708e607f437a86e50f961c1c20d8c59185a1de40ba804481c300dc0708009124d038601081b902b206ec02c81fd0fea016c3e08037172a29641d884af09a2038462a83bd18b1038605389fd17da09ac4d440a782b227f40dd81b7037214945ca842901c214e43a882c906e616d43fa802100b60ec42dd800900c6018405386a502fa060c257852109a22fb420b9005020516ee0ac81b7037614945ca844901c22f02237cbed0b5a16fc23989fd0372277c23780fb0b751d4629c8159036e06ec29283730042174c04e81fa8b7703dc52045b581c205640db81bb0a4a330c00b8c80814f03840538ca48a7303840ac81b7037614945ca84491782000c1b980e102b20e540dd8399037201644cc822e86e703841b98c19002e30421b9c0e1072a0e3c1cc8387002600441b940e182b206dc0dd8525172a10a40dc8037124e000c03080e1187a31640088c0d0fea016c62a837787b2059a070c159036e06ec2928037124e0184004800314ba03840ac81bb036e14942d685bf07320e1c239827906ee174c63a81fb02fa1a842658f750cee19921bbc9fd036a3364653845b030609ac58640e182b206ec0db8525006e249c52e80610006075c4fe85ad036a16fc1cc838703720774139847304d60ddc5f68b0d143a2af40c180e118d10dde0ac8395073217442758fe507a90d5e65b8afc860b132c0acc159182a0ddc18283568477049c516872101d9056611d84b50b7e16d460a844d0c020ddc18286bf0cca0564313423b84760ddc4458ae7182908ee2da85bf182a0ddc11d85bb037606e4001805b060a29fc22686010f1e101c02c8b1f072a0e64689822e86ef0ddc4e4844f0a7220dc0dd81b7185114e629c8521006a0e3c3a849c9939233cc3748f5f0a72148401a830b06ae091412049c9982a10a40c545398a7231440f7803714b114e64e9853901120ddc4e4830b0a6e00d24e9c377182a10a47cd8cf286ef06ec0db837718a2274c655853918510dde0308927006e31ec0088017184a0ddc65e49d393fa060c63d8089036a06dc1cc83870372004400b8c25197a1f041398ccf04ca2a5c07089d2985300dc52e4c1583de2e52600c6f50f5e3db425a8b0a8ceb19d43324a9183062a425ebc4b51f052eee3018628967f0c5456949fd93fa2cfc2148b95806e06ec0db80868a73037c29c4b3f817e2cfc64a89fd80ca27f25b4cdad0ee92cfe05f8413006e06ec0db809d124e29740308c8d1882116c20c87cb0dee02fc62085ad036a06dc2df847304d62c3455e813d048529fe0058926813b00dc04e8a5980c2249a4fec0bf037606dc11d892713fa324229cc1b5036e14e4035816294170f641da49fd8a4a00da4e4c0bf195631445618c9093531d146528ca90e8a3f345eb8c688f1f06ec3c74999837606e4201805a907f300c02241918322079a40bc4ef09651a96623801718791a1e0088bb28c43006437a461b98863f6a13dc01b039908ee0dd81b7124e0c1404041ef871e0e1c29b8035063a30e41c7838700d60c720b0c01304063dea05fc0bf036a06e406e816103de08ec61441ef81ba02fc0da81b903de183c2658c25047713bc00f811a83df037405f81b5037213bc08d84b3004a007c2908c0d111620545a78c2c8393134440040bf806602fc06e81b5037213bc307811b004a12d47ba84b30a4220540e48cf318f631440088b4e839300cc44583dd16d102fe0b080dd036a06e427788151eea046c2598d0119de0094290888b13f901f6265860e80eb1984342403780fa09ec2e9861b0f8206f42d681bb036e16fc1cc838708da07bc13c80370006001403a821703ea409432a80810bf231f433b80bf095d01d61cc83870b5a16fc03e846d03de09e430d827b0f8209142dd840f00ea1a1c35283b30852066c61688171a0101d630d827b0f8216fc03e85ad08da07bc12d81c8806f186c13d87c10ba601f42d685bf08da07bc1cc838704f229fc03a8325037a09145af800f180210a44cc81c917da06ec0cd826b151a30b401b89a8839316fc1cc86570b76103c2d6846d18b2303462f8c6518aa0f7c0e440758b7616fc2078399070e09e40de80090b922d7c03a83b302fa1a9435186870c4231420f7c27b037606d40138061016101f613d861b037a0e3c1c3802f03de01f418e41ef806a16b42df827b09d606ac239844f0a4207bc20e87cb0dee00bc30d8245037606d452c8009139202ba0f7cce503de0c2c18a80350a7632ba0f7c27b005e174c30d82450476098453f81f71a1a07f427584bd07b209045af876f03de344211dc27b047613ac41f423b8c3609ec3e08c2d0ba6091411d8b5f09d61dbc3ba8d110f3a2e546798a0b1fe6343252cc02700711de66168127190111be2d685bf08de06d45f68779177603d459f49999faa3252352c6a5133233ba4fecc8b18a9205e40b8d0c83eb085c2e781f4902f16ec2d685bf07720f7c237840f0d0d1a964cc8cf907be309213dc6a504f609140018a59001206d40dc8c15023627f42688cd919a61fc41358816982b06ec0da85ad0b7e11b41cc838704ea02d40018a5917da31141358003037606d40dc823f143a26a4586876f1ec20efc1e183d9007e03dc02d8c14988b0e641c38275036e06e41358c7f157a28740708a8c97db117c5f68d0093fb06d40dc8119059227f4621cf531f49) (ReplayFast.packedGroup 6 0x312413380751a5e2a4c29d806309a213bc69682cf020634547ab407584ce2dcc00a8019062a12a43988d2d0c1e13bc2e580749893037406f8d351a5a12a46974a0d802a006469982670592079c3b08f5f141a090c06f8d35062a34ba506c015003234cc1648b7304ce283412281db03ae089400a80191a6a0bdc0fe8015003234cc1648b730566118c0f287630f0a0ac4162831500a234bc1b4853b00c605aa623c45f17d131162db905c903f1ee465b881e80df08840374b238b0e2c8a621c18109a2048a620c5d1187b13ac2598791895e160e1eb8cb90b0615542d281b885c30c8415482e10f220c5a231c33508c50b062c1848f037103ae35e80eb058115762c485ac82971bf4530814b0a8214342ae85890cde06e261cc1bd206d30ce032839a9653172c594482787b23352082c3d9104d01be010840314c21164082805d00de2f3a505c44908b11dde1c0838d04e507ce0ed81d7056607f47bc8827096a282a0f8ca1908be1dda018c1f103e600c25efc5d517bd30b616a82d904ad30a624b840e85af1a5c16b8684984b13bc40a4a8180ca3b324f9c9f307b62a024f9c9f31d9d30662908f82982b134456d83ac97af12bc2908bd69823081413d4c0d89d613bc74b4b6187ae32e40a6472d86e22d822adc56702fe156c35746ff8dfe0d3c2bc80f70e5a1cfc0cb4109821206a25fcc2a505ee0142212c60508492fb61ad85b88917122c3de40a181421302106c5db041a087213cc381071a09e25f2c58308e52ec670e8e631d4e3b3c75e8aed1d6517ce15285f314f5028e2ec80a306211e5e176868e8a4f149c3cb8bb0978f161c0d347bd81160a1406245c181ea0b940964307860e147c80443e58b821ef41f24bc186c606a25cac10916c3164c0d242eb892e06e2097c2eb025d03a6074848b05d62f0a30ac6430c2900c61b3803086eb10f41ba4b1f88aa099c7e5446f899611ba50ec1df11d50a464d48a1d10a10a26148828911cd2c6e47a894b0c5e2542586c91903be23d241fc83f10e92bd60038059093e017a573c879008624ba55ec871007a215a54bc08f1f91046642a800700b2233443788c5001a002c08c88a1016203d40468d188a530c74353813b0a52234a53fc4950922297e42a8a5d807e232252dc2b71ad529660df81bd1a9a35041028d4294a708247404a41925e127c4304a1d808221da50bce25040e38ba4fec2051ad1249e0de892693bf35ec1ed8d7c93a708146b883db1ae527261028d32937b359c52f8d64924f249c6b149a9807a010c42e49998b161aaa493c1bf124d263652d894d87be0f8c79049279ade08146c040f981f2246c07a88b281f303dc07c88a891173a3c74c83e31a9121ae446889507762242421c0e901c6224a41fc86f03be21c241bc8dd00ee221a403c3130afe0c54364c197100e1b223fac5790afe258a3f2c24b143d1f8628684df1616069238ac4c5095d1be622483b6890f121c2a780c30d760d6c38a41cf80361be40e747c181d603a443544378016171c21b8423092a020217fc1bd05fe3d923dfc5c5092e12642fb479391aa235c2ec88c88f1f001c02d81bd110221dc43785df1ad601044284779853a270a3a8c1bd1302097c3a3c3450ccd1c664a683bb126914fe42181a68a5b002c0de83370a7d109629684248d4b006c7b6453f81020a7c12f42f38a0a0bcc29f412f81d204ba1bec2ed06f9187e1a281bd0c3e0a8412f4569837e0a5413a4559801a16ac2ac87190d4a14ac2b446a58e32156c7a445598ab21a9239ec8930746223a30bc057138515be00d86168a5315bc23d85288e53002c0de80810f7e021238cc5550d4b00347ce43a9837a07a20bdc36302f5087617885db0d1d06ae2ea81ab1972160c0dc41bb8b06155426183a9037206ec50b41598236048c28c81588207079c7f181028433086410e80508acf159c1a3817e8cdf123c336c3fb076517fe2658034820f008c0de818d0456041c33683f987f2008c02e45bf84ca2f1a01ac035095d16ee7e181e2806b00d473b4031806a00c22dac035137916b601a8a528abf00d42af4561806a3df229cc0350f25149601a8f54899f00d4394446f806a3e02232c0351ed1118e01a87e4887300d421c4435806a2d8220bc03513190f4601a8b1a878f00d45f243a9806a118a1cfc03508c90e6e01a8718873300d43374255806a09521cbc035099d095e01a825684a700d41294395806a2fe21c8c0350fc10e3e01a8af486eb00d41ba4387806a15821b9c03508690c6601a83a8860b00d418c4233806a0e7a0f7c035073506ee01a8396829b00d40a641b9806a0e42028c03500a106de1ed8fc6820b1f7439e810505f208ca0dac6610bfd05f601a85d10aaa13ac65c8e6707ad056617c813881c300d406e83ef09da0f441ea83c7076a02f42d5848f0986399a01ac03500c630e205fc5d107a502d622d8418814f049c41f409d89d62a4a01bc6050e8e205201ac1ef017e0e541c3803705ba05641c7831d006a0c141db83b508520f6404e85d109d61a2425786a3142502761c78387063a00d429080a70dea1eec3e5809d09a20f0420d8d00813b02fc1ca838705ba16b40dd81b50b7e0e6413a846d016a11bc619403782b206ec0db8525071e0e1c18e80350a42174c05f80a713fa16b41ca81b50b7e06e401b80e1172a249c04e80610852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c49b89611176253c27d83bb023a2eb229ac883112a0b34435888d175a13ec08e415b82b61672166c5950599142e07585c5000e15642e386ab0cfe003434486970d5a0d7c7d0811b0a3e043416083d702da154c174850b059b165c2bb857b059a24c2285c5c50cfe171c35686ab0d120d7c003800d0d2e3e8408d851f021a156416083d702da0ba42a981af01d61b44079850b175a2fb4423450b916622c42f488ac85d315641608497046614d4299831d1a1e0e3419a82e90a160ec433542e9892e156400381bf0016171c2f7862704ea113405c83b114c22612075c5c5000e15642e386ab0cfe003434486970d5a0d7c7d0811b0a3e043416083d701e6258c45e897312a215e40d686d30d920c74687838d063e0cd419c88e91226227c2a985e91272125c30b88db05d2070c30580eb12b20ec4594850a8c17181c305896f0bde2a2a2f4c4fb077611f42f446c98da6156416089510a6a056c11981b9113e24e423c855309f60eec2f4ca6d0f3d04362e286890cfe1a5c2e386ad06be3e8407986ab130617a41c6831d0276056c3fa88a30d9223a444f810d12e51fd645789450d931fd41ae86c88bd3171434485c70d5a0d7c0df82750cfe1a5c35589830c52001c0068fa10236147c0de83190d2608bc32985e90c66124424a805c8c672c6c5bb86330c6225ba166c9471162254427d82cc9147228c45d810d1105260e687815b04aa14b22a8c54f0aa22272433c8650bb2219a4bdc6d70daa25aa4bcc1bd037e31f44bc820904063c424bcc1bf037a0c046c445e786de0d84356430193a626f20b8c17113061afc33283010bcd25de2c3836302be069a44cc48f058205340dd4891835a06cc4ca48878522296226cc9c909b2285a43ac899110e18c4448477d8302134407c80fb10e90a8615086568bcf0cf412d82c68a37155c2c081b88a17146c203417582ea25ec4bb809112f106763658c8c82e333d430086bf0c4e12643328983060206742ab850b037214d42c286ad066a05c45af82c68a171afc34a8664833b0c0430081bb191e0d9419a8051075206720b8c5e70cae0e1418e412b82e2142c3be812a906332d44188140879f17441e74caf88020ed428c805a99570b6416a80509953001400a8c1587ba1bd440087af1829290e22d8a431905326e13581e0909332544248e7a992b132c22383b507fa10040dc8c9189ce300a424c1bd1cf221246198e7f1936325454781db058a32a46a18f73044636c402886cd19220c2c18a8e5f0a762c2c33186ae99532b546538e7d0dde13ac6d884b30a42322a653c3dd194b11543d34c95909230cc73f81bd15aa091412d8c94993721246198e7f037a2b540eb82d3048a3256741842f033636c47b986ef1a86209473e48499cf22b5406f8e5f10922bdc0eb48499cf2037c72f8ad515ee037c00481bd15aa2a3c0ed82c50aca0a8c0288c951cfe17d429b86050b3e172c2e8842708523a044248e7c992b1b341518e7901be397c18a80050012104c6488db10192033411a85cb0d262b7c34084e709d6151c1b3846d0171324622d826b1f962e9c290842f03763a0a56ac0191c0d28d656a8a351db52fd600e806101922bba574c3db144d2b8e1678f8c830f0a5c1b381868477004411d4adf8d26172c5948c9b0d09298e7a98fa894bf00444f5466f87da19ba4cdcfcd1565222e2cf86050a6e10a42138849889e2d6235ec0b1133602ca30ec0090bfd15361358a1914c63fca26cc203041238ea08ec8490fb6136206dc11d023e036c0d343c58776222a11bc237045d04be09783c50d79152e30e8a5f0a9615345714a5f8c3a2b7c2a98bf48c3b15242a7855115d1158e2b1861d0899038e07180e5121104660928a5f0231323634a81b899030a941174c7f8cba3d8a63ecc7d137a0f8c1ee8ef8825f14140974c7d9aca3bcc1038eda939334f44e48d3093ff140428489fe98f73b6c77083db1db931e61ed8d4698db143c24b84e7196a158c0dc4c69893206e2616c60506e913d634985c3028217f4152822c83771804685415d82ba13d42e8860f017a06ec6164c6580d20e6a631c08119a2020a62fc4cb076e0ed4332851b046507a60f4846298b310a467a4897801201fc44b808498ab124424f80b098a30ed40a08499072d31361ed8c150e39312623084228cdf0f541e9866f0ab930b601685a5170e0e1e06e838698070c642554bbb81ba3dd2023cc03008d2a860128f6e841f2a8434240738bbe141c3cb8073041d2dce16783151ead2c7e0fc81d903ee00c40eb4271804e09c2518c5d316bd283639b84b28cc311045dd41e188be202a03ac019002a2dcc03a81bd03c200141e88d3d0cc234e41ed85d316be17d469f8d3b0e6311542178ff88cc3175407e8b5f1a7d07860f0807516e6174c25984af0fee1a8c344867f185a19840ed41e1802a00640f084eb1a71078600c801500ea174c2688b73037a078469e83db07821ec43f587ff16be17d469f8d3b085e2e4a0f0c4d100ea2dcc00a8019146630e41228c2d03ea098411f86050ede34ec7b08f4e820701845184075802a00646998b7300ea34f469a8103186634ec1338a0d096612bc54985211a5e0c5425487311eae2c7c6968cc90592078469c4a0d89a213ac2778d391a5a0f6c16781908207006400a8c491a6501d600a80191a66283469a8019002a) (ReplayFast.packedGroup 6 0x13f407f84930932128424e887907660a443c788770776274c6c740e7824603d407380ea832f231407d88a08157048c07a80eb0156039e0ca836f032d02ae0df82770156048c07a80d701d6171436686851f420bdc16f82f505f20cb457a811d114221bc46388c3118206fc0de826304720c5437f82b701ce39ac5558dae8157048c07a80eb0b8a0d9415a80ab0d0a3e8417b82f9065a235c57a811c856b03d40758365024606540cbc1bf0b8a09d41998684832b001c00580af092a02e2055c1bf04ee035c27e80ab0ada03d42e3800b01d61a9c64c83650d3e048c2e28007197211e40df8195032e123c24b84990f7e04f42a2868506663e8417b846305be0be457a80ff10de1e4c2f6419789fa1b542b68943115e23cc2a281ad06b209f438080911275065606b84fd0daa02ac07a85c7001603ac3538c9906ca048c2e280071972150c342827d1f420bdc17c832d15ea047445088cd0e062302055c0eb0d4e0d9434f80f508f2035c006800b116a259c4b481ad0af21b5427e82b5127a153c2d187e7015641bc324890d066a0c7409d8163032e06542bd835906aa022417a82d111d90ad607586a701ea0d942478499033a0ad2091c00d024612ca166c4fd09f624d215ac94912ca18c447d413d929e25b43188900824703ac353869d001a001c091811b05f219cc07980f501ae2a4c40a860f027a0ad41668883113a06b42bc889b0daa16dc2d48479000e06fc0de84d70fb2208c324879f1112153c66483a9111e08cc24d87bf17390b360de85c51e950ad600584fd09f624d424f849718c504f607985c5000e32e423c82b5059a15e409e834f032e1d243a5835b0fb6135c27e85b912e10b360d78479117222ec36a84fd0aa633b42ba88b1091e124c248849504fa22bc45b88ad10a6022430485d907990ad60d788ab125624b42bc86d509fa154c676427381161e8a10ec29904e5067600381bf001609d413b8299016103d60758559033a03d2095c007037e06f464240f581ea14d208ec1bf14b2087416640f98efa03e443640f581ae03ac2ac800d000e06fc1b580f507260b7c34b82f705ea0be408d86cb037209d42e2811d025617f208ec4f7000e195c08e80ff0256017a07fc1bf05da03fc52c821d8406294a07fc1bf183625ec186828304ce09a410e80f71172229c45b85db1e120ad407f421d92f606fc439888110fe176c10e8f09105e0ad423b430d914a03dc43842ed837e06f4166830d01ee22e445282ed116d0c360df81bd110221fc43882ed8bb6099c77042cd837e06f452c8e6b040e39d208ec1bf037a228443788c101ee04741338e6a823b21bc46188d7023a1e4c095c5150cd1047674582b7025503d6075836b0ab2003400381bf05ba046c36586730372146408e40d781d6156407a86cb01ae0b340dc40d781d6003400380f50246046c17c80d711660dac0df867312be0bb447c835908f21b540d68007001606f41908051045a0c7c46882f10a161b8423b875f105e0cb428f895d061a0c442ca8c551261147e7c38a7b10c624c402087bc865b17142fe849d0b790c8647c8321065a234428f85950c9e16f22cac26b0a0706fc0de8503040e08246e5451f800e002c06880ae8a0706fc0de8dd504063782196c1bf001606f4151829d04621efc0414321871a23e42e2800719720b2445981bf001606f419081fd17f20a8c1188863015e17dc04583d91a3e1b3c692432191f217140038cb9116606fc00581bd11a20c34327864d0e86124c24c8931128e02e41d98301012234a2186c8d112be06fc2e2895d0bf2176c17fc2671aed0bb623c82c9000e06fc005826104ee061c13a82990536022462a80b111a209fc431895d1262113c17885030a0e01043cd820c84c709ac0df826281af03ac0df800d000e03d4091836b05c623e406b81e904d6098e1338dd883d3001c00585ee827f07a433340d7916603ac006800701ea048c1b5811b05f20b8c47c83590ce6257c0de80d7124a1a7c35381e912c2256c4858545065a15cc09f82ed04c5035e019847912be1b5445981ad037a0d3c186823911ca327c48582ed0e8e014413f80d70dc2218c3af87bc85c706fc2ca827481eb22cc07585590b8a0bfc49283210d961b347d0891b0d0a0b8c07a887d0a3e0c1c0dc82af000e06fc00585970b3a09d447c826b1bb217be06780ae8b3b06fc003800b01ae165405788f904d637622cbc1bf0b3a09d42cb459d8b2a165e13388f88b2b035c00381bf001609dc14b8c5500b90b8e19080eb0d9a3e8448d88b305fe24941a781bf037a16547368e7904ce23e413a8569052e0a6414d88e511a2218c4ae824b04920b8c10280a88b2b0bfc492832101d61b347d082af123515ee0de833f058d0c862e2869706422a7c485450b837e0a0c13a88f88643142c43e869712be1b541c9838311660bfc492834f037e0c842bb82f711a209d447c828301fe175c2ed85df12ba29ec49845778d2e14d62e286848a171a5c2e282e985f21a12131c6d3035a06fc35c883510821cfc23b819904fe022413182e885ff03ac3538f5c827f04ec09f831d06722252174c0510eee23e2166c00d000e046c28c851f023b0bfc334410d863212ca075c5c50cfe31fc2e2867f0d2e1a242ac800d000e171c35686ab06be3e84079811b0a3e043416083d701d6056c17482cd0a6a)) (q (ReplayFast.packedGroup 6 0xe0c0df863104ea230208cc6970cd2012401e85590b2213140dc408f87160e0c01e808f15ca04fc08c81a4827f171c2c385930d6503fe34b82df1126255c4aa855302dd03463e0884310f5023e2bb82f50d2e171433f81090ccd012606884930942012401e808f0b8e1ab41b1813e81a3012401e80ff01a21254319408f98fe023a0afc1370acd04fe00381bf0016171c35686ab02be25dc57280b3071a09d207fc03d0092171c09f80ff19ce171c31186ad0d560d8c0af8d0e81ff04fc2478049001603fc03f81650ad218ca0b2c1bd07022f4a07fc48f009216a401e8559000e002c09b80ff0166069c1c0817e81ff00f402481370ab206fc1b680fe827f012401e85590016039c0408343026e05fa09ec5c7195904e622b87a6826f171c0a8814f0d6504b60df811d84ee18ca073c00b0105023e024808e81b718bc47840d1837e0db451040c5818a25ac2ee8934818b176c2ef8932811f171433f4049800e00f42ac81bf00160dc406d80e70ce60344549872d16d62e540798119011e012422780cd023902b60df81bd052202b422a8d731b1e08146b340ad837e06f46c989fd1ae9023e0df81bd0b8a061c047849f05461c12047c007037e002c0de85c5016612442fb808e809302b4044800708f2002c2de8af5019a0314059804911ae215446a8a7f05261e2a062c559037e03fa024c08908f2001c0df800b016612444d4804910ba215c43382fe80930bbc14780c50f161c5c4af8049059a04b2056c007037e06f42e2887d110221fc43c84fd0922125405685f700b621444388231052621bc14882f104ce083207cc04301f1048e31888cc82130034005869d0d3e05a2068c0d1007a0dc4003800b00fe02042b4848f1f260422068c0e70ce6036c068869d0cce171c24d86250e51034607386730b8e06f4068813f0d610346006803d06e2002c34f81690e5a2dac08c80d10d86014202bc8610366015a073c0e70d3a3d7207ac3dd04063c5a073c03d06e2039c06b8b6b01ea033400580830ab2001c0df800b091e047605980ff84ea0e340bf40f5807a035c2ac86da81af171c0a880d681cf1714342869701b600f41b8800d001603d408e85690102127c24a80cd10ea13040d780f301fe25844b68943129e24dc36b855101cd047601e80db01ea002c042410995262daa07fc3710b6e16a4036813b16d61f7c067813881eb002c247849b00fe0dc4003800b0ad202cc43a8b6b027601b409e40e78aea17a206dc03d06e2171400385b70b52002c24984a101d602cc26080ff023203d434280db01ce04e207ac00b0942124c003837101d602cc2d48673021203d208cc5c505ad03fe0058499130d03e60df81bd0bbe31f41258d9681eb001c250849d00b612642e3805113860cb432986c50c520cf433340eb837e0a6c13a40ab800e06fc0de80aa81af053c35840ab8606023e02d823080af24644a58923120e1b5c029c34b05c100f605586970246171400380f51972035c07581bf0d9a19cc02b80f9007a014c047829704e9023e24a8491091e11e400680070016171c0ca827d193214f434e86a70c4a023c45b88af11763eac3048e8d062a39a2047c119023a03fc477808b011d03fe2bc81ad0f46022c47888f3120213ec19380fe823b24a413988fc823315e40d6885f10ba21a442d84fb064e219407fc54f0dae18240b2408f837e03fa029c1bf033a065404788b111ea252c36b828700a6218404580ff84ce36c2029c91911ea0d4c0d68007037a02ec1518a41026e014427d803300a60c7c43c85c105ca30aa047c19d032a11e400381bd0b8a03fc046849f054604dc11b803300a6175c047809111da23c443884fb1f8210842e0408f914a18c445b408d811a2294047885281ff06fc00585c71b6e36c41dd845504ce36e4478849708450236048808d10ad00f609180ab01ea035c2e28007197203ac33980570d9a03e401e843315e900f62e28307007a127c24d84950bf60ecc08e88c9078a233201ec007037e002c2e380ff18aa124424b8277084607a40ba8119007a2af4430863110c904660df811882eb06fc41f81751b6107a60df8277032f23544668631118103fe2e285fb110e21bc42a88c901fe00fc2478d4d1a920ecc63c40f9837e002c2e384930932128424e819d0846039c18380f901fe0a4408ccd431a92352c22a8b0c81ff046443740f98d2e06fc0de823881cf128434b8007037e06f4073871b1901015e07580ab0ce61b3434b81230b8a001c07a8cb901ae06fc0de80f9060e00cc17181e901fe015c0298197047317c46404197832e229442988b7047218c44584239850a11e400680070016171c247827d115e326434e86a711763eac2a78609064e1aec41e875f04d603120cbc4790016171c0d6857901f623b448e891510b21b5c27d848b0ebe1fa43188919091e09f448b8c990a9e1a7448f40ff83d2001c0cb80e701fe03ec476891d04c6017424a823884c7124411cc631123103fe0df800b0b8e22a445281df01fe127c248849710a622c42118a9681ff22dc0df85c5115a17ec2ee826b1bc1039e00384a1093a0172055c1230b8a001c07a8cb901ae03ac0df80ab01ce1b3434282771f420bdc16f82f505f20cb41868af5047203dc27f88a101fe124c250849d11620a4442988ad0776023c692423995ea0cb40df886f1102) (ReplayFast.packedGroup 6 0x16c6b5885711e223dc43888c1051e03a47bb40a391e223fc2ef88c08117099c6e5405380a602ac1a2861f037a022c12f829d0181022e35f80aa80a702ac1a281bd00a60a7406940538156042c2b480ab0c3e091404580a3068a012408c800700ba18cc01e85590016162c02981b9092e05fc04040a38092001c00580af007a15640f7858900ba06e424780a301b6140c1358857008223c206dc3b3000e002c05781bf037a038c062865d01b622dc432893f126625bc4a9857f06021b4428083b907c9036e2ee80db1271038e0df81bd00f235ac6bb8d8900362aaa051c559007a16240dc847903de0124003800b015e171c34e8671099e038c13e826b077223f442b88f111fe010417885070145042e35f8164811702ac1a2861f037a2154045829501a71afc12f408b91aa123414980491142230404580c30e261cfc5bc869f0d3a231c469857302863e5a068c1bf04ce3782055c0490ab2001c0df800b037a035c0dc80d10932261c249849d010202c41a1825f0c0e192c13b80d302160e0c05581151746046444888d91196235c46488cd02221b4c2838528823306fc0058007016209dc0de808d0a0601e468e82051a3d044645088551182236446588c7050a022c193848682170344005855901ae06e424c80810686034c0de898704be0954366800b130e06f4040834304be09542e385c50d5a0d7c34040d38ab2035c0dc81bd001612644c3825f0b8e034c01e40d18ab2035c0dc8049007a001c0df800b0222059408c80d1091e02c4187810b0ce218ca085c48f037e06f43df810b053a02ac117411981ae04440b2803d001606f4040834304be0e4c08a86710af6199a08ac5c70d56056c35641118b8e105c31240d1807a143c06840a1891e0282085c00700ba16f400580af011a038c0cb410982462352071c0c500f1035e01e85c70b022662069c10902e1034601e85590b8e125c1c889990371028615e81b8811b023413588f480f3140c694405380920034005869f0d3a05aa024c03d0092014c29d84ef0e6d014e0248053007a16342ac80d7092a06e4286851100f2034c06c83a90cd101e62ac803d0b1a014c02480d7092a06e406885c7026e01e4050815509c63112069c0070ab200f42c6805301ae125406981b90a260e54288850d01a20034005816919e20c12059c0b30371035e01e80d7009213bc26040d78b8e00f42c685590d66035c0dc805300920d8c07184a10c65038e0df821c81af012401e85c70d6616342728bc081a3012401e858d0b8e069c5b583630d6502b602b8668809300f405680490b1a0dc43f040b38a1a054a024c5c5007a02b428880490d0102b6029803d0b1a156406681b880a700f4059805302163f6401e8513000e01740994053807a171c071805301ae02b408a865f02f6034206bc33f0ab205fc33180d6815b01242e28681001a12c434e866480af17147308f5a80a7038c01e813f026e014c338866880a700f400585c701c604fc0a885390b1a04f42af813706e2053c05980490d7e197409d8347000e016c08881bf001606f42e281190106126424787bf12f60f4c118830900a209fc02b80ad00a50466003805b022206fc0de85c50c3e097c14a897b0bee09fc14e80530522136406281191aee28744824053918a230c02988c6827f038c2b3813d81c600f42e380d70cce03442ac87e281c704fc071866b007a171c3338109894604f2071c13f001601fc04080b3009200f42c681bd0c3e0d14311816504be09fc14e829502be157c24780e3034e0424319415f8b8a17ec003805b037e06f403984d910de231446a88c910aa27fc1728489178504fe005807f010204fc32f862307521d4209fc03d0b1a06f409f81150cca143420b83a9130104fe01e858d0ab2171c0bd86ad0d622dac09f81b908ca054e2888664827f06f4222848f01c6260209ec6710d55047e01e85590b8e1afc0b88cf50c4e14346344115807a197c3388152821f0b3c08740d18ce21ab2059c0b309de00f2039c0d100e62222059c03d0b1a156428781b90016125c05981ef070a06a40718082816700f42c6855903de001c00585c7022a02cc0d184c1178214ec3594115837e0db413a4049807a151c08a81bf0cfa04dc1b482dd05ea16342ac838b0cee0ccc00581bd009206e47d8825f010a002c24d807e80931434334403d8092156401e81b9001a1c5208cc1bd14b6249a08bc61f027904460d981b110a1038e003800b053e0a54059407381a2038c439403d80e600f40df85c70b8a161c2c9813f0d560d8c19d831d033e0442039c5c50d2e0ba4039409f8522215452e886e811f243c439891112120bcc44440738d2e01cc2bb82f51f6101ce1c980490caa023c1c58383007a003403982f7013e04dc572813f0fbd027e34b82fd0cd2003400382f7023e012401e8559037e06f42e28593098206e428a85f7022e08c2039c6970b8a2a7c34b85bd011e06f41c5839304be001c33386690232057c02f816f018a0a2434b82df02ea061c039868f12ba24cc4a5887f1056010c23e809f1f81061e27e8507126105d62e2800707ae257c49a88810e32010c6c7407382ea24bc48388e115ce070c039417585be1a3c415809f07260e0c0df847f0c6209d447888f910e2010c7e0416f919a05bc46a415f809200f42ac85150372164c0af416f8726))) (q (q (ReplayFast.packedGroup 6 0x199436180570a1e16dc0df81bd0b8a0bf4151822f19be17da02fc05d011201ca02ec03d009200fc02985a7023e144428686690cca1ad436180570a1e17142db851319c60acc2d684d10ab2001c02e839505fa04aa02ec5c5000e0f4c0df800b037a08c402e80b904c22cec4bd80c500be365c78f8f891e01017e0df81bd0462171400383d300be22fc46f88e312f231f41d1856e80bf06f42e2800707a606fc1258ef91ad63b84779824d048e0f74456892f10ee06442be863a80bb06fc0de8231081a01e40628e010496375202bc50f0b8a001c1e985a70b6e16b42898511037e002c0de80b100b6015c118809f00ba023403c8d2b0496347202ec1bd05a20b1a029c03f0016014c03b80af007e01dc67a80530166017404480490ab206e402f8083011a0a9c32a4083837e020a03bc05301660174044808b009200f42ac81bf0016171c2e284990a3606e4267858b01ae017c0dd85630ca201dc2068083011901de53084030cba17f2029c0b300ba022401e8559037e014c0dc858b0239014e05985a900a5017601f803d0ab2023c024803d000e002c05180530b16017c09680b906c20672029c053011600fc024803d0ab2001c0df800b0b8a06e408f8077092e126c02e85fb0162046413b88c080ef001c0058077019a02c203bc5c70016108c2ac8007037e171413b88dd11ea23cc47e860d019e0f4c03b80e6814700fc2ac80a30372128424c80e68147014c024803d0b5215ac2c0858b00be028c0dd8b3d0caa229447a8903070a09fc153835d063a215c09d848103321d343af80c281070d843234079837e06f445f88df00f2140c180405380160984059803d0ab2171c02981b90b02162c26780830c6600f42c585810376002c4c38654810706ec2ac800d20221132029c00b0092098400380b3017209ac045803f0b8a014c24c8497093617ec02e81190211014e005808301aa127c25083b300a502ce01f803d0ab2023e0058589016606e2045c03d011e0984068800d00160e6c2ac81b9007e002c04580b3892a123c041408b8ab206e401f803d0016022c03b84970105022e0458049011e09842ac81b9032a00fc08f80070b8a0f4c05980d9019e18340698261011a024424d88ae81b3023c1358049007e023c2ac81b9023e022c0598261032a06fc06c849b127618341338de281b300f404580d90c82050206cc007037e06f4118805b09de3f62059c63111c1022e024808f0ab206e401f811f001602cc06c808b015f1284041408b84c2065400588b711ce022c24a80828117001c0df81bd0b8a252c048808b015e0f4c1f883f3046103661308195000e17144d98499092e126c4a588e707a60234069c0af011502ce006800b0735023e006800b0736023c01e80b301a316a42c485810b1606ec66f8632816700fc04788dd0092156400385c50372047c0ca80b3093e126c250849511e623f447a83d30c1a033e067845f08b63d0a067c1bd015e375a059c19511ba001c0de85c501ce26cc24b88f5011a0f4c0578dd308aa3742057c0af049637ea057c24b0f19023e0248559000e06fc00585c7037a09dc14b808f04ea0e0c1b085e7045e017c35f81b918aa033c51580b081570c547ee40a381ae0cec02f408f837e06f414b822d070609d2045c1bf037a022a03bc50f093e06e202fc03d0b8e16047a34043859e186a01fc03d0ab2171c01f807b00ee010c287849f0145010e01f829f000e06f402180d5011e02ac057812b00be0e2c17e8fb104bd02be01f80770086035404780ab009200f42ac800d0016171c2e28513037216042c580d70d66058c1a2870b0d0102ae01e85590d2e144409581b909e61b8a047c03f0086035403d8077007a15642e385c5011e17dc28880a3837216042c580d70d661afc296408f807e010c06a803d0ab2187c06b80b28087010c2e3856902ca1afc2f34073837e09da021c03f00f60ecc14f8245000e06fc0de85c50086103406c80ab014617ec24a83d304d623c447e88c118fa17744bc80f501c5010e01f807700f60a7c024803d0ab2001c0df800b037a17140ca80b90b1206e428685110a26010c04785fd015e13640398665022e1ca2057c3b3110a233c43788c9119603941d180d0811f144c286851109ee0ecc0df81bd04621de409880a30bae01cc30f86550a96181c04780d1015e24d41be893681a306fc1338e34815f152c39e832b02f203fc3a083a320de1e5c4a0404380f60ecc12281bf037a20dc47988f111ee23fc43883a301ca38a471a8d371c7e004c02188c115d61de408782f711d902ae03d83b300ee0a7c00381bf037a171420680d9092a10dc1e9805311e223d47e480a3118217ec03c82070601028e0df81bd0b8a08c43bc86970bed014e2e2800707a606fc055805301460f74056c2671bb5028e0df82671bb9014e4998631125d00fe024803d000e014c2db850d0a22144c287805b007e02b405140ab837e099c68f40a3800e002c13080af037e06f411882a1018a09ac068403f800e00f4029850f0a26016c2d385b70b5a144428684f7037e06f42e280a3053a08c43bc81310bee0e0c30f865501d62404303885711e223dc43888eb007e04ba051c00700b609140de85c50bfa027c0518d6b1b12006c055856906ce1fba051c5c50bfa028c14a8657018b03143c940ab837a17142fe809f000e) (ReplayFast.packedGroup 6 0xe8415e82bf0baa00bc27584bd1f462e1c28a84af01fa05c476a42bf857a094475a85d1052e01b215ec5d11d7e3aa41288ed309d60af475a84eb052e3b5470f80fd15da12bc2598e65005a160a128c2bf1d52094475a82c1805e0f42128c1dd057e3aa41c384eb04a10afe27582bf1d8e01247ba42bf8dfa356c1c38e6503460af605780fd1a263b520f2c3a1059e2484769803303ca07f4146c00700762ca406b86a3025909462e681e18d262ca4342836b04520b720d1ce1f1d6a07840d181e793ce1d920f0c2cf1d7d068e10181e4817f3de4732406d9daa3b4c321826700e2356c03681a3048a02fa0d1c26700e2356c0d181e71d9a202c0f0844f1b8e007403080c91f2a01fc05881d703b62a3c19f836d044601420f3c00704ce01c46ad81a309a203f401186ef0ba201e41eb844f04b20a345b086b6834713441ec83db10763b3205fc4d104ce3ea43b78f510fda1e740f3863705921b1c34486830ba21a2c76683db0bc101c61f181a280db3b5476982bd1d9a099c321802300da07f47c8875d0ec21fac3ea85e31fe60f6422780be80db001c76a80fd0046003c37781dd04ee3b4c0eb82670c86091412880711f52194c55f876d0ffe01b430942bd84ce077432183db0e3a2aa440981a30f62371c2278d5b0fd6007403080c91f2a178c05881fd06da075c1288274856b3d3c22a87d0855707dc59e80c0854f001c4d342a384da078214ac52b1f3907be0038fbc836f10040f74105800e174c0828d51052e3ab40db85f51d520a54150ce1508aa0a74752829f899632c41da842906ed0a7600c882c836f001c0d68ea70ba60a5c75685f51d5211540db84d1036210a42178cb11d4906de2598f750a4206dc75242998d121a8c2594297800e409214acea709d62df407e8ea485270f6451f429180220afa082c0331d460a4475082931c2a00440828e5d1686057430788151eea3a9c25a8ea91d4a0f7c22a87ac820b385410382cf15c624847528765147e1c240824293840e134427784eb1cba3a9c16789b685230a4c26884eb09ba139c75383df13f61ec47bf8291043a3a92149c0070ba63854008829305ce17d47568ea90dea1f2c3d78a7d1d4a08dc5228cb0852706b425988151eea3a9c2908ea91d4a11540db427f88aa099c13f429180660e7403a83ab096a10a40b885991d5a10bc754405b8712016a147c5190a2a016a144c3db027107ae0f5845f08b63d02143c7d714190a1622486dc823714fc08d427f87be3f845b34133859604ca139cbf31f5e2772131c491029904c6230813084bf09ac1338dde849b002440a42478ba212cc33f800516c108e616487dc8347190c0d14237899612aa118c497080d08be10981b8845b084c0f783b4843b132c658821305d60ed2109c4c7088d083e1258fe883472d9c5c781a2841b0fa41da41ef87fa06e20f4c3651a1d078e30e8cb1087228fa0e6c007172d01a60348c48837f132c0b841bd83720c6427484b28367183c27784b5183212ca0d8cafd1f0a3d3a0a4c7cb029106be2758bd7014902be2ea84af015e12ca0d6c5d3014a13ac05784ae8357368c0088d22835310a460341a79bca099478141a3840e178a0cfc20304f506761088213086a06661628050832f1f0c51b8cb4832b1b0c33340af805e02ba0c8c4d11029061e268820e82f713240dc4179855607920bac45f10322e42035c06b01be0e6a0b7cf75202213442908b4682cb09b45c281639ffa2e2a0afc53b0149051e0d681af028d056e214801b1eee03d411d8245074605b402380878176021a0a9c019003638c20a8c01b029f1ba437a87c702931ebc579414386c209e418e41418a0213e4533413f8cd618a425a8690827b116c1358fca8123262437a87bb078602443e9413780123ed45e68bc50e5e1454098c469037104be09785c30b963bcc0048374825f04bc2e58b40825f172c06e8e751c5e00642088ef90b86002429b85d3084e32647708ad91baa11a409681b9078e13243608674825b131426e84aa8257081c7c84123944a025a08fc3eb16fd04761818bfe823309ac5fd4117840a005c6174115862a0522089c0171f9d044641c8bf2821f092c2a6410b88b61532067c41f019d042639a8f53175d03fe1648a9a81f300244d540f5945a1c847bc40ad84d602b2075c42f1eda0eac074c4b507b220c2073c4b502e103961368bb881c7004c56540e186d2044a06dc2950532159206cc2db137d02be2aa85a5015d035e34985cb018217f424e840881a7034c2ae83d281a70cc450d40d196c21a22067c20900260732066c3270f4103160328c2c8187005441240b3929a277a057c02f0355028e2bf8bac813f008c070408f80320f82046c5570581022e2e7880881071744278407980460fda03bc015133d01ce349866506821f0a02bc44904b6015c05b405f862a0ac202ac49f00aa321a02ec26508ae078c7ff841880af075c1db83b30cc617cc31540478032049c02340538a621a8462f4049800a00fe2e6866e807b0ecc2e58c5102821a4c2d48ce0801b3b041678eb680170bd43404007807a014c270800d0016014c2db85a7000e0e6c2364007807a014c288803f0b4e047c28785b70b5a144c2ac80070b8a0f4c02e805f00920e5413585c50bfa237447f887111e203e44604049807a012401f80530b4e047c288850d0cd2)) (q (ReplayFast.packedGroup 6 0x52c1f6805280171a4c2658073196a1f0c1638185001508f6101823c85f71bd457f42ad84963edc37b82ad1f710be622783d900361bd47ef87af0a422ad217bc2671791001e0038aa0830b001c0c242f5800e2f72179c0070ddd0bc60038b7a85df001c2fa42ed800e3dca04dc0070135055e003815685d7001c41042e3800e3dba007c007001d0b5e00385c88467099c22a8232851b08140bc41b1836200d417182d7051905e67e68f7b0eca05e2146c0070b9218041748ecb1d8a0a3476442e980360ba421782eb040a092c30a42eb83ce3b3a174ced71da20b9622a8f9885af00d40d882e3000e172430082d71d96042476442df94c61cd216bc1d305be0b5a171cea51d560a5c756842f05c63a9c1ed816685c713ac07e84af096612d42c1802300ee3542170c45512f90b56125826505a90b7e00d81af885e03f40d742d79d9639a400d826719823b0a16acbf31f5e273a0d8c007006a409401d81b105aa092c0cb8ae11345065e125801b085e28f40cb40cd89de033216acecb1da2006c22a8267059b1b94119c79d18dd06c63498ea51d5a3a9c2178233059221340d8403b800e00ec349838709d62ca434286cd0d360bec16e42cb9d7a11547f08f90853719042fb428d8c861154133832e817f080c05f423d84ce3e447a98bf2841b132c10683728467115437382671ece1f120f3c24b1741074e01684ed017a03743c840d3889e262a05fc6f11f2101b62e883ef0046034c1ea4053800e172c349803b09ea17f417b82fd0d02061461d403580da014c01a84cb147e10041fe8c0280db02fc029806d1d6a047e2e981d480db3b1c70f811f1d9a074c76983db00da2e040b8406d9d8e074c03680be83a702fc029803508ce172c0f080cd81ba0af2029c007006a074c2e980cd0b92014c11b40cd806a074c2e981e51cca356c08f8ecd1d8e0f740f3840b1c3e049c7698c75046612ac25786a30a621a8435486890cfe038421989db14ce29945388a6f14a20d3c25c80cc846712d403b41e7806a074c05f811f042e0a320f2c0070ba6037416d84b30d121a8c2e441d39ab63afc08f8ecd1d6a079470f81e71cca0b3c1198ed30096074c4904233806a08ca0f3cd5b03ca00d45dd41e59c3e3ad411e8e651d8e3afc01a811f03ce079211ecec7006a037430784b3096a387c092831b1da50876003803a817f3aa475f80bf043a2c6406e829b1da6005c7328aed1d6a174c00482e71daa190c500824b151a1d543ab8dc70f3a3d7c3f9827117ea03245048261085218dc11e80810f321b1c185855a853708742e580bf0d260b2c110808b19aa17e4202829b052e1952165c0351652172c349868506d6087450980dd05ba0bd452b421d9d5200d408f8ecd095e12d41658ed31c3e005c10e83db140a26ea165c035057b049425940bf9d7e3aa408f8ecd1ab602fc7698209057a2c6406e8ad1134a399215ecd5b017e3b4c7548ebf006a12bc25a8e1f056e25d410e40bf9ab600d415e80051632037473280bf1d8e08ce2d081a3846e28fc6588b290b0a08ca05fcebf1d520adc2e5811f1d9a02fc0d184b5057f087c16642bd8b96356c75f8ea9006a047c76684af096a387c15b80bf043b3dd476340bf87ba048433d83290f5e3ad40fe87231f1e02fa092c00700761a8c594412187ba26ea01ac4ef1cca047c76684dd006a174c092812109a207546ad81f51da627ec3db872b074e387a0fac5d303aa085c06b81b988de0f42092c4e709ba049410e8ec6824b047c76681251da60afc75441259d52048401a84d1037213bc16a8e651d7e0494763806f1ab6387c15b83a70e4a1c7c7bc84b5059904960dc803505aa19dc27384dd0b9e0494110808b02f703042fe8561080a05ec03941b9806a1f746ad812109a206e47638e1f059627bc7324121806a0b2415e8121042a00846054121823e3b346ad82bd059200d426884dd02423b4c4fd87b10fd607d476382d1899632c461483b483eb047c76680350ba60af41648ebf09a20abc5188ed515d205d40fe8b8d1b8d048600385d3042e07d451986930bfa048406042bd857a3b1c75482c91d7e00d4268811f1d9a11bc2658e1f002e0adc1da83d907821ec42e987530e9d0b3603982c70f850b2e27484df04390af675482bd1da6047c76682bf87b6006c0e442bd9d520b240dcc0350fba04961d08ebf023e137406b81fd024a0adc70f412580363dea080c4b50f9100d615f8ec709a23ad40dc8ed3057a3afc1658ea9023e3b3423784cb19620e3c1da803514960f64287849701ba1edc367840f1cca1cac0fe81d70202049403d8058859708142568e1e857f06e4769811f1d9a134438e87bb0c42387a15eceb5057a3afa0dcc1b91d690af616784ef1cc9067e4eb89c1033d06e62e581b91d8e094626583b718da0ed20dcc4d103723aa475f84ef1cca0b3c34984e709ba047c15e822b057e17f42648250857f06e4754811f09a2137475f84ef1cca0b3c15e822b1d9a1f0c1618e1f0dc600640488dc7003a2a6215ec3a11d9a356c06b83dd03fa1b3a0dcc4d109de13742738e651d7e0b3c0dc8ec70996298470f8bfd1ab506e6349811f1d9a006c5ed8d5b057a132470f81b9095a101463542bd8d2632d43e182b3159207f42fe86c104a310140dc411f8ba20944763808d89d611bc11b8cb1023e02341eb425184a2) (q (ReplayFast.packedGroup 6 0xcbc00b8e40865f05f4197436f8c3a003a0bec023014a13ac03c817d095d0d8e3728f5106c50cbe197836f099629821b7c00d06e20dbc1538f21029e3cb2054c45b01510dc6794836f89d61bf21b5cf35070e15041b58e9086db39441c385411c1e0dae2278ad6838b115c13281c486b7117c0b2401f9c1e007c1ad41c596ea10740e287c51ea241021b4c3ef0b650d8e5e88f2e86a7172c7e6880f0dca117c1368c170f662c0416484d10c8218f434442df83fa0b7a1a2c2650eca1dd41a242df8a821bf41fc858901aa11ca0aacc3f1e8104be0b08c1107cd0036302800d0a6e0ba4619815501be10f4098812f1d4e3854752815380320242097cc330a6e18140328427089e055421e80dd001a0d4c0068c330c0a14dc16f82ef025e0194213844f009a00640a98b171b3a2d34713435f9c56006477742df8a6e18140328427089e055421e8c3301ba003416f809106a7373c77281651cdd0b7e61985370c0a0194213844f01ba0ba40068ee71ba2059473842a1859e2c92048c6050012222c1a9400d82620b7c30280650a6e30cc2cf842701be10a421e844f05d200346e28dc306f208746e4400d86be30cc16f80df00ca167c21e8605001a0a8410e8ec8801b0ba41b1835f18660b7c29b80df00ca167c3028427089e10a40ee801b16b204dc590800d0122134425584b50f9e1ea45c2436398660b7c06f80dd0c0a077410e8bb086bf01942cf843d1866037c3028537009a0b7c7618ebb064203f475e888b06bd0d7629b835581ba205a16acde51af60b54793423d9e5a08f46be42019556117c12580a984ce2aac1ae86f517b21b9461f8c1704920d5440882011f7e3314054809686c30b3c3cd435f843a3b021aec2650e190d6e22f8175188616fa1acc45f0f4d0d4e0978a1285bf0b7c098c131069f14dc096428f81920a3a19dc429018504c603286050262108c2138533073104c6032846902620e6421242df869e0b7c03281370736167c06e843d0676006c00b8da30086382a19dc39b01ba0d4c19d8df31b6a2bb46d143538c0a14dc21383b9193211d42c786b30616307a1a7c06505be18141a78c330a6e167c06e8427087a3794742844f15ba2b5a1a7c06500360cea1a5c2ed1a6d0d1e00d89b0868b2e945f98f32841f39141078e46868709945d28e448683099419ec77517e50cee3028aae866b275c3ca81208667134425a8fd6826f181410e407b80f61af2034c43d00d204da107c205041d010e18a804286633cb41258aab1bcd0cbe7958c3f1bcd0ca66f382cb1af90c8600d8adc860f007400742df85be0ba629b8605073e136c55642df8a6e1814619806502aa0374214843f084e113c0f1812d099e04c425582df096a26e216fcf211d1e05946f741e383c608da165c01304062f62150ce1b15da2cc20d8ccb108520bea03ec321020a00d415082e9065201f40d885d31d62115470b8017031620343d341b1877208140d88ebb059604241ec85b31d8506c62e181b1037e045c18341b188aa099c16f8109065e09140d88eca865b0374003407d806a041419082a105d201f4195c5d30ba23aca0dec0dd037901f60ee85d11d8a01f45d843299d923b0471082b7002e3ddc12581bf1dad0ba600d832905f20ca400d85c30ba6174475e8eb305d2081416f81710d7e1b7c12284c9098a18a47318c57088a06f2194c01b1d82174476785d31d6e11541338cc116420ab2150c321020a00d475585d105423a9a190c5cb0209072e00f800e83631904673418587ba0c420a8cf61168904160d88151020a061400581ca858f0f642148ff8839700d414b808d06420b1c14b83210652092c0e58ab91a5d0b1e14b83291d9e092c658842917aa0b1a194c2971da2072c6af432180260c8412589c51eee0adc710432180263b4476b830588aa27aa0e5cc7509960ed418183bd07fa134460141b1806a054414b8105064206140468ebd1d86092c0058ec1039620440d88d551d860c1422a810b0c723704193c261064d06c614b8033041206c20e5cec1052e3b0c1258fb70dee27745f98d5504c22d6c0fe81cb002e3862082c18502a2002c082432784e20184064802115dd0c860f2818484df009c171421b804e09bc10d43118f5a0efc25a87b509621f1c507430f880a0aaa156c7b314723f7a0a8c1511d4a0a5c7658ebb1c362b844bf4151830a00d41888151006a006c14b82ad061e0014190899b1dad0c3e01a82ad052e006c1878321803600d417cc45510590ab614b82f91d9e3af4768824b055a10bc4028a0885f313ac63882f909790b1e1638e1c861f053c76b4151806a06141888035061e0a5c00d8151032e3b4422a8ca70f4e209c6af415182a2006c768831f8dca1ba47b087c7063b11547a7831b947210720f2c4ef03c90c3e14b81ad005e13ac3c4830f161e2c4c37e8cb91d860adc6af8c03096a03d2082c1051d550c4614b8ead085e0c3c7538e1500320bea187c0fd03590c3600b8fcc830b061475082971d72092c70b8ab91d5d0c263ff80ea860f042471143058c863b0a180c2d70cfe1b2c34d82ff872e1992168c3b5099a2762116c01705ed06c66aa82ff1d85061618081b1030a132c16b830305a232c41da84971806139c1164303825a1a546444301811a06c217fc3df08aa1daa17ec44307650b1e7688a011d79061600581b080a7) (ReplayFast.packedGroup 6 0x13441b08e0a82c3010c00b801b001a003c03e815f1c91055629d90108017172c00540438086052e006800f00fa046e2658b0a8087010c006800f00fa007c08d831f0295010e006800f00fa007c08d804302be083a021c00d001e01f400f811b0296018c0aa82b702c23ddc125804305e2072a0aacda5039a0ca20a5cdf102be37dc0a581551bf9052e5498b0b09a212d46d382b7033e349c04d814b1b71056635f8c3a82ab2a4c1998b0a82970b3c25681fd0f920f64602411b803e045e1328fdd055e305a05ec4ef1d1d007e00f80171b420034007807d003e00b400980171c8634d403182f11c8202f40aa8342817b282c40f83411c8d00b600b801b1c7d007e00f802d017a37b40848dea817b30fc00f802d001a003c03e8f2f161612d4799834509761a942658f24805b007c006800f00fa00b46f58a9309a2081413384eb1bce2d942dd40a98c0233d467384290c821cca029c30b191e291467a402d805a181c054402d803e0034016401f854e007c006805307722d9405e8ded04ce092c3f2877f085210bc69084591bc902f62e5826d0599014e153801f00a6379c6f685cd04ce092c5f987750eda1d4c4e78d210046052c25b8de480a7007c15381dd0662014c67e82d517b2065c1018d8281471904662403f9f662fca00fc00d001e01f429d8a9309a237a413280a51e52007c7988aa70ede3d845b883c2803f3ca46f485d70c0e2d941e187b51ff63d7c3ea845f1722286466280970c7e0d4412486eb03260c5a007c00d001e007c06e80a3007e045c00d8017017a056408d8da30eca058e65884cb0f7232dc2148a031495056600b801b02c608140b2815882c7059459940bd802e02f41ad8e0e822f3f343b28787184e046c14682b71b760b3c02f40a3801e007c00680a307ea006c00b801302c6045c68b8da300da369208bc165022d058e7288d3b00da392a051c00f003e003401fc03f002e390c6d08e4516920814051403f807e0bdc6f5403f807e0d8a0accb372082055640f8764822f09ec59940a388b609b40b19040807f30fc22d826d0e8a2d4a016c3631bd1007e007800d01ba007c01f80a30036005c0098117005a368c0ac8d16805b05940168e0a822f0ee456e8b651b42382469a8403076609b42148b8b200e2bf2051c03f003e027e37285cb046500fe00f800f01ba027c00d8017014600fc0b28da50092368a01fc0051c1600fc62d40a3800a2b7401f8e40813f027c1fa80a28077173401d40a3800a379c02481cd0b9a1bd46f288291bd9027e3748ffb0dea1f2c7e6880f04da116c1658bd9016a026404b86390c7e07fc051848510961d7c063401f801e0374006801f013e005c6d38e0f06b6390a04fc00d001e007c06e8353013d007e06e809f003e006c00b8e510092392a04fcde9095236e200fc0dd1f9a1ba43b28ffb003e0b2c5c28e9702aa071200fcf29013e007c5a8402d903e1dd45cc401f8a82060c1368baa801f003400f800f022e079c0168013063d0a661ee80130dea20043d784d115b60482106c4550621079e0f3811700260c7c00741e7803e00346d381170406007c0068de9095a0b241678db90b9613bc14c821c822f007c08b801b002e17fc6d1415988b2282c21481e71b55045e007831f003e045c0068da71b7237a415b82cf1f9a1e1c02f4117803e045c00d80171a2e05f46d14117803e003400780cd063e00b66d38dfd022e37a2007c01f001a003c1508013040600cc09d820d005a3f343ac876502362b4400982030dca1c1c6d98deb09d62f9c7ba8de4823736646d08a9d1b5102f66d38db91bfa2bb46f4402d805a02f42768531095e046c0ac8cc707062f1a106c2a10026080c10681cd070e0b7c7e6875906520cbc5688de4865f3f343ac814f15a237b2194cda3029e36aa16fcda71b722b346f442a19bce05be0098150801f007c0b780171a2e005c00d801f0542008c007861d1b450a8600b8da482df007c006816f1a4a345c69081cb1a522bb40ae8d188397349c10681cd1a46053c695417d8c3a072a0b7c16f003e05f46f3820f9b4a045c6fc416f803e05f46f38da5056e2b04021c2a71bf5007e10780430026005c00d801f001a26c40b78d3a84f7099418a8f6b1749083e00f80430036005c00989b1041a34e2100cfbb13ed07166c683871a95010e613804282a3080c0bc40438596010c00f8c3f1b01010e1a98042813f0b2c6bf4043803e003404f815100861bd43e581c509a213bc15082cb1a91071625985211905054602182cb1b19027e021801f0651010e2e681dd0075007e00f820f040209ec0218265062a071412185210ede05442594043802e006c04f804305bd027e132831504861dbc7a88ba51c9a027c729427b8402005c00d801f041e09ec0668017003609940e28b730a424044705427b84ca2dcc13d82df82fa383213dc387065e39220b2c45b02c90806613820e82ab303437e401f841e00340aa8201002e0c5430d82c9059e007a0aac20f001a055400d80171ca2392c18a809f15f6186a0aac00d04f605f40aa427b841e00341b682b7019a0da413d814b06d509ee7e6875905be09ea1b4cc131d2d083e107800d0402006c00b8e3f1c8609940e284570a4212cc26889f10b7610a410284591c890cbe22c85ab0b42110c0de420f865e0dc400b801b1c7e052c1b4820e86e3))))) (q (q (q (ReplayFast.packedGroup 6 0x646ce42038406006c00a8d6284073b940098d7a835f281c0d741f583ea347400b8d1683eb004c0088d9c83cf2b5473d41cb9ade005478141af94d23b6a033c1cb03ce17440e98067035636d45af81af1b79079e03385d116be079c0fa42018eca1dd431641f58356072c6f281af1bd903c655589f917b1019e033800b03963734033800b0396079c6d78a1101e1079e66e80668397019c2e884eb01ff1bd422d826d182e204407f408d8c862ef2033c413011a175401784eb035a019c638809d1972002417382d704b22f940b381cb01a211340bc84ab05b2197435787e31a1e02120efc42f180d072e2c784728387169c239408d8ba202340e581c303bd023604e85d103a6072c0e1808d1cf62a9475841c3813a17445af81d3035e3a0c0e18eb883bf02346ed41cb8ba2072c0ef808d1db5077e2e881af052e3b8a0e5c1df039606ac78141cb8ba206bc78582e70395077e209809d00fa3f343ba85d1052e2a542e881d303863a0a0e5c4eb014a12bc29084b51fbe1bd422787af17c20f3a0e3c42f1445044612587590eea04420e1caa51bc503462e880d083571744046419f858207d20bcc4eb048d036e1c680da814316240504167898a0c0a0a0c0750355042628281408017070400540bd80362a22036c015194d019e2ea808c80a700446b140499f222e3c513401f800a014a007c4d50cb62fba005c00d0016012400b801f1cae007c024800b001e019c00980170179019e00b80131a7a037c00d8e4d04261b7421480dd05a201b41ec81671ca5007e0248013002e006c007801f02ae037c237834a803f0424006807d0092004c00b801b003e003c033834b033e001c6964109801a01f4024801f0212003a0afc5af13b204ee11885b1080d042606e8013002e006c0338e0b1a5a084c36e844902122c52033c2cf153a1d843b18f5f0f0a29e40e3805e8093002c006813b00ce007c0078e5703962a4c06f804909de3a72024c2cf095a080c02440f181ba3102033c00d003e019c0f3807d017f037c18f406780ce007c00683f51f3e01f2033c00b003e04ec007800d02f201f403380bf19ba384205fc6ed0e56000438f8b0b096a2a4c26882b701e202fc06f815f1d3105e618a8fcd0eea09040bc82b703861b7c70841799f9a1e1c055805f03be05e20e5c00d003e079c03e414b85da34e209dc28d003d03e606480f8803f007c005800f0276005c00983211c8a037c69a82130dba11240848e468277007c0028009029603cc005800f05ee2d2c09d8fcd0eca1dd47c881fd0406360406489d107060e2c5778bcb0ac901160938044803f072c107801f001e08040ffc2ed1af5072e00f800b001e0804792401f803e002c007800d03960bb40ff820f942a1d9439a41ff85ca35fa0e5c09f1e5e080c0ff40bd85da34f200fc00f003e0bdc05e401f802e004c00f414b8016072c005820f1d160034744814b001e0bb413f8d44841f001c007420188de0b8a0a5c00b0296072e5a9822d1691067e30e83068297003c05e822d0295063e1768d7c8297001c70440bd8016003c1798f2a813f0bb46c0404985da364a01dcd4b05e23a5a005c00b013e00ec05e800d0092067a04fc03b017a00340f3819e80a70a3c4ec40498036005c2548b36807700ec0a5829f029600ec190809e807702f401d8049037e132c530823c8077052c19086e91ebe1bd43e581dd00762ebc7d48f4d1e5a091402940e38d26038a0a5c00b017a052c006818f033f037c03e418f83ce05de00d80171c9505462548e96829700347218017043a211465040ef802e004c69d40e387b20fec0e4830081af301468380c0817b052c29d90110296003c00680d7017a0bd407189b1063d038e00d831e817f05b41678a83031d02f6071800d001e052c06b8b0b096a2a4c17a80ef017a02fc15b815101ea057c6c2415183963a3a05fc9b1017e34da05ec0f3070e02f2077c14b161612d409d801b01de006c00781cb02a103be15b80ee81c70034007814b01ae2c2c25a8a9309a20bd40718177002e0c7a0bbce3f066a34d2071c14b01c6057c79040e3801e052c00680d701c62c2c25a81cb002e35f45448a3b02ee1c9a071c1cb1c81035e5498b0b0a1a12d426882f50402038c1078017056e035c6c38203095a0bac1678e9081af0ee4268819f09de352c16780d71591083e72583351a75038e10782b71526303416780e302be3632107c15f1ca1080658584b5152613447918d7f03960cd479440d783fa035a0e7c429075d05460a88d3882ef091462c8f2c825f1154133879a81df1bd43768f7714763f343d78721049210b42158759137603bc078850902ee2fc4097414b8bfe052c00d81cf1361052e005820102960034007831f1f9a1d941768d8704063e42100c14b063e052c006807d001e0bb414c8fcd1afe1dd454a82a71b2907fe22a82011f21079e7e687870eea02ac0bc8a7903be070c02f4197885e0bea0a5c00f0396073c006807d032e052c1fa8f208297079c0a885cb052e052a0f3c0bf1af9073e176800e832f065c00683f500f9072e01485cd1879065e00782f3001a3ca20c9c3d9039d05863488cf48297065c6c8401f85da34d2007c00d001e01f406f800d001e01f4021801f02aa005c00d8da2803f052c0218013002e006c00f800d001e01f413281611c9634dc22b8a930136) (ReplayFast.packedGroup 6 0x1bd437286e902f21f2c7df8f5f1d4e02d450c40a58056000c0a98ee7004e03f413885d30c3a132c585860f1d4e0c547ee8261014a293a07ec02709960afa034cc650c0a01a202cc059023a014205ac24504d6057477b845b016a025c21480fc82bb10f429e4157896a3de20a9ce2b0022359a09ac4430cd9024625d8308808b1a5417f402b8056001c09a8045148e024437a8ee90f961154373882d1dda0a9c775404581ba037c0ab8153062a12a4569815d008a00641198a35041e38b407281291c5e38c40bac3db0e61011618a8ad309520ee405586f50dca09843e58707008a115403686e7105a1e9c0ba8c7b054e3b8a0bac1291ada022c7804045800a00247168edf1ba6174c13881f715de07f405d8045019235a20aec605012231d451a4157968609fc18a83f51cd604a463a8b090c0a39cc22a806d085e35045828ba7064e36ba0a9c0df00fa054c70a4135800e037406f802b197e32ec59c8ee51d4a0c542548ad31db6373c09a812918ea09c47788ef508aa059c09e823302fa2fd44ec8ef304c20f64405413d88aa2b1405586f50f663f7c3d3818b04d2204427d84d50a46120c3068634826b00343028c751db5039606480050442087c09a4007800e0ee40ab841304fa00ac0d580e503a609dc18f8a4704d6115409e815d09662e7c268817513e20ad4189842d0ae2149a0e9c1570056001c0d580e5063e01d4523841302ba1e9403e40e584d63b9409e84b309a205d43f882b506161ed436386b314d603920d5c22d063d057609e8315035504f620985210a7604f418a807c825f173c14b400782ae00ac00382ed082609bc18f89d5040606bc16784a9025e2ac403e41578056074c0f78c331ce605741118dd308be2fa40ab4223982a0bb46b441ab835612ca0f7c1d303de00646198e2c83df30947748c2503de374c0f9c26b08be02ac0abc15700f907be6128ee9184a0bac03e83f503ca3b7a06cc4ef064a205c59180d882032a4c58584d10201074e0158c331de1071601081ee8387134455141ab89a205d20bec5d300421f74110808b043e207416c82ab04c20954054402b8056031414f8ee882ab3d7c3e3809480570a7c01540b181ba05f2015c0c500563b7c0588e73095201f45938154816303740be80c5065a374c06e8d6902aa00d40bc80111c5900ae01580b1035601bc77e84cb19620ed421483d9077e1ec43f587ff0892184477f41ab9ad238b400882930f4d055e55887b28163113c22f8dd3004e055c6b482f50c3a2f3c064899d138e02c42c6823682af009c2278157006a018471680110156098413880b9034a16342c3823680570374015836e82ff16dc1ff869919c505ce22f8cc4828b10ec658410d89860432083c4b50b3103f605d8172812b320c22d826b1ac22e42043c4290dd21ce47fd81831586051420a816d010e0252072c6011de9034e12d82d304461d6a068c0b5015f32dc100409d8012032412d80b708e201fc225833f02fd020e217864301c900a678d8d751dbe3c3c04e897480071744001802905ae13ac65c808302ce0f1a052c0cb15dd02760498ede80f309140f94067854a1d6a021c22303ad00ee08e900880070ba40d5800300ce17440e98db909d637a4021809d16be00d406984a9015e377a001c1ab0005008e05580348007010c001810700ce0ee41c3802300760714748826d002a3a240558c0d152600d201dc0230086000c0838067013a00d403c84a91afe00be00a8bb28047000c02181070582019c6ba8f0f002a3c1c0bc809d0069000e03383b9005e008c02185d116be074c0528e9f1d223a74620826d000601c401d402f8ba2008c021806716be00bc1678f231e5e09b479880fd00e2070c620402f80ce008c7d28765013a00d47e6802f00f312a4791402f80f201d2011c04300ce00bc7878f1b0ba213ac5af8f1d01fa31042578023096a01dc6ba402f808613ac2ea81d5005e175406840438356010a0e6c60305ad070e0118d7e82f30c5437d4093856e38e2021c06705d2010c00280df01ba01f40498179035a070c2e884eb17d60f5a0e1cddf0016374a0d6ce73001639fa0bcca350016057671680191de1024e174804301be01f406e80050012019c1bf8601014a034c04980790465034e6f880fd1bfd024e04980d317d1029674880fd1d3d024e2ea8b2503860b242278fd317be07ec3b4805504f22792021c179035a0ba404e807d00ce01e40ae825904c602942908a9102da2b0c620800309d612bc04981cd00860c5477440938dd23fec0c1806704be1d14049844f01760f3c81380808087098c0218bb51e39098e6ef80431ba5096673980431cfd070e59289cb0e8905e61748067035a01e40bc800b1de200546b441799dbe006c7874165802236220a0ce1700323ac2033c067082601e40a081ab0491050620980790356019c2e881d3013a104c1238233028209ec0bc8165047905e627585d1005e0b04068cc711972070c5c34079813a13ac2e8802300f22df462083d519720f5c173831918060964131817901a21974357870b06720cdc44b405380a634d40098e2680a7005c029427f84fe006c00c8e0484ff39bc00b8e0a8233116c08c427b80ea355c0088e1a849301d46bd80111c7d091e03a8d470022382a11ec0751ae2004471a4233868e2952116c20f1b9e005c6d1420f8036)) (q (ReplayFast.packedGroup 6 0x2f469540a3823600b204ac02d00de00fc0358d27023604046f8406f805a00fc0e18a9280830f7c79d403782da08ea016c02d00a600b401f80371a4201046f481b100da3792020c02d006e00fc69086f500021ebc3a98041150a379405189ba808305146f689dd1a0637aa01bc02d007e00dc04a86f50f961eec054804100dd02a66bf8d7b08ae062c7ef86e7085214846c18cf5191e02960f481ba806f00fc0168095014a1bd43dd8d03077226341078801089e134401b40a58dea1eec6bd83b90c0a340c6c080b3131e0f04004819080df0ee422f806f041e04bc7934041849628640f880a50eda01041bd40a588be09ac0918a18805b00b40fa802d0026005c01f80a5068e132c65883b51a7610a45df40a5818a0d1a016c03f0772029405480fd1a36181468185371b92078c6cd8dc317c612fc01640a9814a00fc05486f50dd23d7c54a80d90f760ee40828305021606fc0978df303d627da085c06d036237d2082c1291bfd036637a87cb1a4e34ac562824518b22bf2054c0a5007e181429b8d0303c6036429b86f50dd21ebc7af8a950152013469540d99be6368c6918209185d0296052817901f9029601f817907721bd43d780d9005b340c4f980a5005a26ea06cc0010ea6181429b8d0303c63b2470d8be31aad02a609080a3805a030a04ac29306b101be22f89f6807f01bc01f80031dcd01be001803f1bce01bc79080a31e52025402c8f2c814700fc0018de700de028c0828f2c81473c8404ac01b176901be01f80031bce02542e7806f052e3cb2037c06f1afa004c5da4095800600fc0d58003007e19647948f2b1bce092c085405f986e3c9a01fc03f01210166300845b04d602a41228a1903361dbc214879d014632b201fc659000600fc02c80df1b4a01f400b82b71582017a02cc05900fa14ec5859011096a36946f782b70f4a34944ba8dad1bf21d640978a011bf5016602c805f825237ea02cca950eda1d4c5008da4807f1964001805901be01f418a809501b2173c14b826b02322e4462d87750ee6005c15b8a150f0a00fc02f82391b21036609480dd08b6046474c810f1d3502565c881131ca1016632c800301b201643d2812f022205640318fcd012905667a185ff0496394479a8b691431016632c80d900fa0c5402c87dd01160b2413082430ee61e1402f82b302b2054e01085cf0169016632c800300fa17fc02c81788223005c0098d3881b3054c32c800302221e94001865902a601f40d2811901b23a620d2c12908b6046408780d91d3504462ff8059034a018c0888d8f08b6043c0948d90834b01640bc807c82a719640018f410bfe3cd400d826b02a636343d281a482a709ac13981291e85044650a80958dea1ba43e587751ff60252083c01b002e392202cc01b00263612016c429020d003e01585d300b2009c0a9826f05ce0724007829f0059003e37a8fcd0f761f2c0888ce919d606c47a78afd1e4e134c00741c98ba6009c5a481cf16ad054e01585d305de0164013826f05ce390c79880171f9a2acc79185d31426059c2658cb1076a0f6424b80ef8392300a02cc5d305de09bc17380df00fa0374004802b04e2009c18a80ef053e054c00d80170466393c7e880c908aa092c02c879908523e2a0a9c5d304e2009c0a98fcd01561d6413081f703fa2b44727806d17ea34fa077c5d305de037c03e82e701ba002413880270436005c0778e591fa20324072824b152a016472b876d0c8611ac3cc421b958a02ac7e6824b04c21d6472c8ba903ed056e0ad80c28433056c517420f931a0efa101c02b1ded04061ee810083df168411741d3819615920e7c01702a506ae0948f2c835305c467a84b5039d0696055807c82fb174c4cd417b958a01f20aec6e7196e2aca0a9cfcd022104163018c7481fb174c082405984320162039c271004e03f410f807300a104760938281145901fe03f833f0ac903fe06489d081fb173c10d40b584420c3c60240b187b60f746c940a593e60eaa048c02b00063b9c0488dd101620d7c07f8003005602c41af80911ba2029477380b51dee1e94753811903ca39c205ac0031ba209ac03580ab1d4d02c6001802b016a3b740528ee70162046c75340b5800600ac0488dd1014a00ac001806f1df209ac0628ef708b606fc6588efb08523022048c0a50056000c77380911dba02d41af800319ba39c406e82ec816b000c01580911dba029477382f51d4e02c600184a9016239c2048c00300563b9c0528c9506be007432c8ef701221e9413885d303ca0bb400482d702ce27642038c550b520692048c0031dde04bc0458efb04c202d4753831504861dd4048876c816b007410f808b0b9e1f7411080df0a762a4c7b8867709ba05ea052c02b00063b9c6b38153014a3bbc05a8dd101fa03fe76e800d04da3bdc6458cc10a420d5473840fd800605e437a8ea70f5e037c58584b5073a3be40978efb029230cc77b40b5800600ac0528eef0006054c77380fd016a3b7207ec0031ace03f477c80ff1dee301c03b842f01ce3bea07fc53703521b6207ec0270006054c09785cf1df60bbc77b82bf096a2a22052c02b0006054c6b38ee7014a3b740068ef701fa37447e6826d0eca33045b38e711df213bc2e580fe81fb000c01580a51dba054c77380b584ce33740558e7105d63a9a052c02b0006054c77380a51ba2) (ReplayFast.packedGroup 6 0x10a40ee840f0a2e143c3328669046e1ad436182c30a42012c122859b0835012e2ff80df0c3a075c2b2823501960152022c003008a040402281dd016d011602281130096022c0bb80d103fa02bc34985cb0d9a2dbc340408b808a01c609a808b01b2068a022c04b008a035c7a18f411e6a099c00c807101e2363404e8df681af011406b804b01c203a46fe81631e7503a602580e90c863cf46ff845f053903a602580e9006a2ecc18a80190f9a117c6f840e996162a4c25a84d1155214746f840e1808a012c04e81771765035e02580e91e45011602580451e5217fc08d80dd02a200d2022c04b03ba17fc2378cb10996187408d8c9501ba110c1da803507b2103c2d385170a1e04b4022846d0cd21a74161868305920b7407083670172035c18a8f5881af3cc40858f2e81a3035c0eb404b80960344080c6010d7e0b4c12d86270bd62d7a06ac6cd1651034602581130202034407480d48203014402540d989ce07ba068c06f009502be114825701de076c112819880df1a4c2e580d908aa040413388110c720f6414d4051826a132c2d08c9103dd012e0ee80b701a202bc0258103013a014479c81631bf501460288019085e03c466e806f1b6d014679b8def0c86116c08280508207035400c8103085e00bc6c84103805e33740d240d58d0e3612057ccb10886325426583b5196210a4207850f046e1484057841a81a7004403c40b78c021afc05b82d304b6034c31382c301a903f600c819681a3040c068804b013a048409380f1003203f406f80dd1d9212a4749412781d237ca090c0d30242049c22b829d01fa037459684a91d29049e6fa878d0539034e35f80d316bd04860ee8a73015a027e22a809e820b03644084103992a034605480d100cf180435f8b5f05a6096c033862681a32ecc008801902fa03646c48455135d012e025810301a23c8400c8229020a35f40c6822b048a2aac0518de6820b03440178f2081a3015c09a80d10d0e35f2081c04b015203041248bb281db134456f40d1831a08ac67f8a6108062a1c0da404b8096034479080191e5603c46f380ed013a35f2076cc07133e10bc25a81711e5903460258f2b00ae3cb43438d7d01a2015c796819b0996028c1da81fd07b2012204fc0d91359012e02580a9013e03a600c8bb2813f04040c281048097012c054809c809702a4124809f009501562ff84cb01be0ed402a8564817b10bc074405d885e099402e40a3804a028a04ec02505ea032400e809d0b5e04ec02d409f8032077407886f51f9a1bb43b28721017a02dc169825b05660b141618a77013e37ac0958d20813f0e1400c8025020605540b680df01da00fc04f81271d1502f67e687650dea1ebc05e83dd0256278479940bd9b0604846c0404b9e4a03c40008de503420094742804b1af602f404e81ff004a057a05ec1dd01be0bd40d38de5017a06ae22b87bb0f960c6c3f8405d88ae01720d2c06f1a91010e1298b2b008503a637a8a3b145e2014074405d80ba27e450f419b844e29d201cc807181d009606e80250071064606f8034813b0274176418b87b604020c2c0df04ce115407f8bb304020e943878b631bca2e2c75d40d19bce2d94068854d14d61fe44fa417f89ce12aa0bbc07502ee361a0bec0190022362a0bbc0750022392a01bc2b3006d01e651686e515e21c84383807880a3099c31c40418082361a021c05104a6010a0b1c01901e105660088d8482ab018412b81d300a105161e083c303d60f6c4fd8d2308b6361a097c2130a620c640db82fc8183063411580c10225048e33c81ba824310bc3b341138456035c0c640c1843a1864060411187b22e4a071c20707be012201ec21d0c02172c071803c821f00540c2410b854637a2082c0fd1e45008e043801500450406100845518cd03fe1ab8200813f027c6f540fd84021ee465b831c81df095c0eb40d99f8a1bdc31640d5854a08d205ecfc50dee206c1e540a982c60802051c01d01fd022e2e5817e810f005408040458b4e0112007c00f005901be06e81b280bf000c738404d848a021a01fc7af0f763132016c03f005600b4026822d00be0a7c01f405f805a013400b80c51b4d00b60268017003600b471f802d009a005c01f80c500de390a016c04d005a196402f81770f4a03f400b801b03ca0464705405f807e017c037c457099632c416383b480bf19640268017005a00fc3d280fd03ca2cfc707404d809a017c01f802d00de379432c8de90ba600841dc8b6502ba37b409782e71bd60f6c106404d805a1e9402f806f005a00fc026865901fa174c0f282970042028c05482210fba022c10f82790b6a2742054c2f918ba3184700813d1b75028e5638dfe809b00846e1804d1be2370c6278c530ba6028c3008df5049604f43b882db1b69028e509831e809b0ee46d182b7158201346fa40959ff6055202fc12900bd01363d2806516ba0134220852f08ea0354631405f812a00fc037802d00be1bd437287cb1f7e2ed479887a500fa09ac52186fa80bf017c79386f50f76117c5fb87a71e660f6466a81c480bf017c010817c80bf3f343ba805e812b00fc32c81f280df00b401f84cb076a0f6420083fd01dd00b601680a3068d00b6016803f012a01bc69080a30202379204ac09500de00b401f80a3161612d409480a9017a281409040bd9b4625fc6fa40a99a46))) (q (q (ReplayFast.packedGroup 6 0x132c1da8cb1092e0cb403481bf161618742378003019201c4207807b005e145c36186690586055203dc3850706125c20782350b4e075c236807a819309c406d405389960ed4658849700d206fc001805318ea01cc0b3840e80a7000c048801d01423c1402981b0812738dc15b8f0480cb0464069405b81063c1201ec30b02d205ac0b6818104760aa408e40298676167a00ecf07003a3c3c01e8edf00ca00a201ec01d1e1e00fc78d8e39003200f4001805b1e2900fe00e8f0f00063c54153811300b5007600e84cb0df23c7201ecf0f00063c5437a803d007d01960018f150036019437a803f1e3603a422f80c880cb037c04980351e0e006c56281791ef6091403280d28053000c78a80291cfe006c6ba83dd1c72024c10c40c980063c543d984d1057900a671c80dd1e0e07041dc83a10c1e032425a82ed00520a9c03040c981a6036401a809b01910366783801b02f103260798d75002a1bd43d783dd19b6335c3d38801075a030c23d857509f212e4676405b81c61eec6ba83dd002a0f042688e3900b600fc25981251e35016e1ee801501ba39fc37a87bb0f5e1ff402d83c1045203b202dc3dd002a336c66b8f1b07820efc1d6808f09aa114425c87e720de12d40b88f1d0c86289c2f0820b0d1900f600c800501be00d456286f5048a02bc0c68f1a803b00f41098e39002235d406c80d305da0bd4064801d0dba32bc02d812f076205fc0db40d980063c5401e80d91cfe17fc06f8035167e3c1a06cc2131c72036400885a9088635d40db83b2807b3f340018f1501de00f478d40ef8eb2132c71c80ef1dbe280478340ef90061fec1db83b508520442074c2ed01a5038e3108e3881c3117c22d8f148127024c783404f869a0a0c02740438092010a069c0d3010e000c070802d1b4a038c69280110bfe046c6f380dd1b8a36dc18a807881c7038408f802c81a7000c04380e1005a37bc08f8087000634940698dfb01c2174c00180e3010e37dc217802d0fee059c0cf8c071bf1034e0708a31005902fe0b3819e810f038401685d3146203a40ea808701a6079407f80fd017e004414f8da2817f03bc05f80f081ff0a7c69140fd853e36d2078c29f1b8503be14f8c53189e04f46fa40d381c200b42e981d501c637c4693811b03ca00d46d38db9062a034a043c0e1005a03a42e987f702ce067c0ea8a3101c601d43bd80ef1bfa37fc6938087006a02ac37a8ca904c21ff44cb40ef81c200b42e987f702ce067c0ea877b00ea3292074c0e1005a28c42e980e300062d940ea8d2101d237940dc8da114be37aa074cde90de60b82071c0e10c0a00b42e987f681c301540018ddd01c200246cf80e30c0a167c21e8ddb0032222c10e8de081c701546ef8d9f000637747e480e31bc603a407e8dda81d30154001829f1bb9038e00180551bba367c1538de1053a06fc6ed40e181c201546198ddf0006377414f8dda81c301546cf8c331bbe000c6ee8019063d036606e81bd09be036206dc9ed033a03ba006c0230019016e00280dd00b5036608684ae80770e841dc80d90066102c00a8e9d07b6008c73f8c971926174c0948c751d3e059c37a87a7145e32a440087af08a21174218803b09a20e740848cec81b3008c73f84671a960f740118e7f042e075c1e88245004e07c46dc40d79d223a4c1828d4681ab008c0058eee8197006c04840b7800639f2057c7af0f76037406f83db077e0f041d6844f09a212d425580af1e0e00d473f85210dda1cec4e681151bbd02be1ed87bb08aa0efa050c00300c301840e080a1015e3c646b9824b0026031408d817a815f03140578013023607040548ac5049602da057c29f1ae9028650380a11e323c34125804b158a3c546008eb2814302841258f131af2012c0368f1c8143281c0e080a1158a02a406f806b063e021c78740a9809601f2050cab71a65018605081c100c202a46f18d9f0496005c08d8ac51b7d02a605480c5015e02de14f8f1c815f092c14981f081533c6471b826b14023ebc5f940a1838228d403080a11b3e25fc6f140a1838228d403080a9038228d405780df00d6117c7e682ad0eea0282057c17904d63f3419e8eb881532ed478c40a19e3a097c5f940618192018417a82ed01ba02844f48bf48143036c13a838113c9027e00e80c905da2edc2d786bd0b52101a041c0030105022e0a58da48107002c03780231dcd01be0058023005501960fe805d8036380c322847080ab002c028c0230121001e0038eee809704c4025402380460144025c60500ca01ac29b859f069e3264427843f0142300c0a686b300961aaa028c1310045012e361865d0e161a0a024c1bb06ca323a021c19b008501160b886bf039a180c29b802f099206ec2928679049900be34a84c50cc9008e0178101004500be0ee80b70047000c022802f1ca20124022802f1c86044c1338d3b015e008c06a82511c950126001802f008a012c7258e571ca20f6c72c82a30092369c103809d1a75012e0018045005e394472b8e59192a038c69d402f80060144025804500de3924089802f1a710146001804b008a01447278e5b03163952028c04b008a015404e80511c92394c0418da480a30144726805d1b51015602a8d391c92077c729405581fe01442178e4c80a3099c04f404b8006011402580a91ca9012e0018051192a132c1da8cb10886) (ReplayFast.packedGroup 6 0x35c422a813d035235e201bcac5048a063401780ab000609ac04e80d28013037c6a9802f02823ac400480df005e3ac40a08003003a00dc04e8eb70512034a01bc01d01be00bc7588141196602f475c4031805e004c01b8030809f01b400e40478022003456289f9052100de02480370121002606f8009111601c4177403787ba00440068009008e0a4451781fd0852076401b8080808f00341ee80bb008d00c60088029001a004c06f8edb1d622bdc0ed803103ae02ec0fe80a68063037c004807e8053004c02480311db238cc0278d6f001a00a4785805705a63c0c0fe83dd052100a6719804f1ade004437a87af00ba007401480c51e0500a6004802880bb00bc526404f9c660014004804f0dea00043d7802f1e060304784829d0ece113c21480af0846180c0618f0a809f38cc00c804d805e3c0a018c04d009e0174002800f07a200340188c7318ee39144f189eb09aa134c0178e3f00ee301c2a4847b031100c602e8005001e0f440018031005e2632018c00d001e0014018829080bb0134002800f07a200340018d3518463604610804f0dea1eec3d7802f016635ec1e087a70756023c26a847b16da12e432d87e6809f00bc124404d823e003a024c00300923c147738003009a047c6be404382e2129c021404d809a000c00283d11e5600bc79080e700ed01360018f2d000a0f4479585d303aa35f4001802f1e42301c0018009085210bc2cf8f288093000c0248e371c56000c00283d11ca6174c09482ef005e075472a8e511c92077c69c404981be000c024804f1dba3acc0b882a7094e00bc78b80431e1a01346b9404f825201260488049023e013c001800d00ba31d43028d8d023203ba02ec31513ce1dd45c880ee809f00141e880df00063b446ac8ecf01be000c195802f05de3b140ef80348093000c76e800300923c5c06f8eb3001a00bc786804d1ae6012c00e809d00c9013600c800d03da27e4562404981be172c177802f01a2037434984a50cca159c33486c103a2225a00fc02f1e19004e06f81c10026003c2e9801f05de01f400181290092394472a8a9504961dd43b6802f09761ffc0838e4901d610bc5048e528093004c0e08129003e037c00785d305ae0bbc03e8315005a000c0068017005e0adc5608ca3048a059c0248d9101ea033c25a80731e89012606f8003001a03cc0728bb7046211c200fc01f005e000c06f81c1001e174c016800d01e60014004812905de3cb47948ab302ba28542278d7d016a027a009c0131c66007c00b8ccb199a1bd4024830d0f5e0acc15c82bb0eea013478580df0c0205c435f84a7027e0294358404d849608fc06c865b009e0902024c00d00063c14719801701be3abc7bb8f7b048a07f462380d300ba056c6b740138382037c004801300fa0284220859e802701240e080df0012004c00e804d01a601a451a8ac5048a028422086610ace0212026c31515a60032009c1c10026034c05c8315001a2b140268b048027000c0098060817300bc51a40138382037c05c8a35002e004c10982851a6502e656280ab048a098400280090c0205c435f8cf5094e13142648899082e1aac2c980b880930c540018e370126005c0248abb158a1bd478c8171048a1ebc25a816081bb003407985cb03c100c60fe81d703b2174c01840c38c860f6c7bf87eb0ffe0eb457485e1096a07f434581d70cca0914514403183a207e401881f68093007c01782b701be000c00b81c100160124061800f1d622b0478940c39d8a2b0479c40498016000c02481291e19012600582b701be0704006800f1d6201140b88f0f096a129c08c80f5191e01240698d711a1e03e200fc003038200bc790800f00de3c0a006c0dd003e00140178023018639ec1e880ed001a035e2e981d5048e035a061c01f0046030c07180e901da00141e88b2107b62c1c00c813901df032406940e9818600340c840c3803e003401180c3003a03b403688491a85030e017801f004603a4076800507a203bc061811f01e1030e1ee80c31f9a1bb437a87a7100210ac21687fb0e761ebc2298415075a051c27c8ced0dae1b542f08c9c81e303bc00f800507a200bc01180e901da35341ed81291a9e11540e340ef81da007c00685d303aa00ec6a540ed800600bc00f8023016e3a3c62b80ef062a316c00c86fb019236da00fc01f005e03b4080801f01de000c02f8c5b00360adc00580b7158204a40784101803e000c62b401f805e09fc007802f003e39bc0058e7a803f003c00681ad001e03bc01580fd01c62cd415b845500da2b046a18e8302e206a402c80d3096a007c122819281fb002c01540ef805e3a1407780fd000a003c1e88e8b001a3a245a4801907b604e46d9800300da02746a240ff858a065207ec0831cf103c6741800f1d350036017800c81c7037c72f400d81c6196400680b681df000c74340ed80063a3a071c00d01c6196473d40e3801a038c074c01b0032079c03a811f162d038e37a87af01c604dc32c8e8081c700241ed87670f4e10a422786050845036600b899080f709ac22d8a8d1606268404b40718b963ada013c0270059014e29d8a930c02048c16b402f80aa32541498071005e014c01780d3196210a40628003170638dc6b980110dea1f2c070841880e300bc062801d00a7132c2378003005a31d41e883b7076a059c614402f80a6)) (q (ReplayFast.packedGroup 6 0x56009801507b607040038011019237b40f8826b17ee117c3da8ffb1ebe1f5404b8b9102e60a2c191848d049e1e0402583c91e6201f4063401587b6008c0038f0b000200940698359003238f2009c0070056003c00580a11e1500460f28000800f00bc0148006801300447814007800e002c094800900960074009805901a5004e0018f0d010a0182003c0090006001a004c09100a602a40058129008a00740b884c500a2006c0098355037a14842228cf5048a005400d8009169e034c02380111add00560018f0501262b3a009c129008a0074001801300c23c12008c32d00010016066800180260004007809f002600040078005002200bc2e981d500ea0252008c005002e004c2e98001001e0324008802f01b607541c282d900ea194c069808f00ee117c135864317122aa407b80fb14910016017801f002a004c2e98001001e015c00281d500820d6200ac0130ba600040078005003e075400a8358803f004c0188000802b015c05840058cb2004a000c04b005e004c00a80c90006001400f80011bde04a479c8a6b01161ba200fc001000600bc79a4005802a047c0094001802a004c00880030192000410a802108ce01243d282d316aa01a40028df71e822a047a1826b0c860c540c18b1102862cba002c0150026032406980150026085416987a50022001400c800302323872002c0030dea013c5528ed08003004c00a80c9002201d437487c7003e0004069801500260044001845b154a1b9c5188ed08003004c00a80c9000601d43728fbf00c60014000807b1b49001603d8d248003018c3728fbf00020684009801501920044001800515e2091451981d703fa2f9c03d8df8800b14ec002401f800637dc6c686fb02f200d4031853b000a394200ac013002a00b200bc1290025005601380708027012c009800300aa005476e801d002e00a478c805d003d00a65af85cb00cd005e009800300aa38dc00c801e802b0154009800303820054065801e802b015400e80130022000c00a8d73008e034c3728fbf023201ec0318eb2802b015400e80130022000438f86f50f5e1f2c001802f1e1a010c78c81710126055c71b401380de0074009801100c200bc00e80171ae2115402380d3015a01fc08c87110dee00547584017805e007422a8075008e034c03f811904d61c4437b8141002b090c04c80630616060429d83488027004c00a8061005e00cc11e4015804605bc0154013801a03f400e40118022012c0148015001e004c008804b1a960054017803b1d21005600980031a9200bc747801500223a5c09880d300d605e473140138022000c00b8e970026008c03980b68027004400180171d2e004c05b81310059004e009801780be004400b811f0046003406281e6802f003c01580170016381a02fc039008e034a01cc26b0dea117c37286fb102200e431f401180f2017c008806d023e01d202fc06d00460274008c01100da008c02f4011814600bc03680110826035a051c06d013f02fc61c409d95aa01e6030801080db0044036802b0022005c030406d8022003c703800b1c09017e0178e7a8023004405b80230027002c02f4011800600440368db68023000c1358013048a08fc3ba8011016e008c555805f002e3832008c089000600b42e981d51a923f340088e0c8027000c009802f1d1d004e0018079016e008c065801280f309ac044802d173601d405586e91cc6018c03c409582ca3932047c17d1c9d022e03a81591c91016e001805a806f08141ed899315d21ec43fd871d0976134401b89ba810f000c6f3405788ae015a042c047035d00de25a8036807b017400e4005800a00f2040c0050115001e002800680ff00140d5407d800a043a03cc005012901de002813280e700140e24071800a0b8a036c00504dd01a6002828680cb00140c74061800a0c7a02ec005029d015e00282ac80a3001414a404f800a0522024c005179d011e00282ec808700145794037800a12ba014c00d0359004e08b8082801b008c00e400985320016002800b00a2001600980490052002401b8043009e011c002800f07a2174c0ea82d7001a00640178d88801b001400783d10ba607546188c35001a04a43028d97027a364a023c315000a003c1e8800d0022011c03c83dd19f633dc0948c750c0a3cfc09e8f3a809f015c002800f07a2003400185d303aa013c0fd826104ba1dbc7b0802f01920bbc0a2808707762fea027c00f0ba6013c10882d919560c5402e8a79048a2caa02ec2c9001e1dcc3c282b1056610d202bc00f000a174c02781fd04220c5402b82c9195601743f685e50d1603fa02ec3150ede1e0c53c88330561015e2e981fb04c2015c3b7824280af3d843f681870781013e0028b1e8087004c0248009006e003c2e981d5000a0f4406f82ef006a11540218d5d002201b40d88ec88087037c52f829d005e355a01bc03700260124004800f01be174c0ea82ef1a5e00d4036802f1c3500de0148315001a004c0248ad3001200c6077800e8013004c02480091c4a00c4699802f1c6a012c0274031805e38d40608e3b07b6010c71e873100960072004c029002600c40488049009600dc00c8009003a003402b802f033601740698457015a2fea02ec003013a08ac0514057803200bc6b840378012007400686ed0e422b1412281db005e0acc58e8037183a) (q (ReplayFast.packedGroup 4 0x3c2c025803c8017008c001800900020014005822b1ade00bc78181cb194e012c01f400b8012001c06840038002003c04f8008800300240058007000607940008f2d005e3c840a9808b00ba340c794400b80b600041aa84ef024a00260178009000e000c005800d1e5a3c8479580111dce00b44da80648023000c0038f2d0c860324043826b00963ca45b28bbc801b002c004805a801700040f28003002204c40058009000202241aa860f0a4212d40098009000e000c02a8f1880170074006800b0405004e0018013004603540658c4a8027000c78b8f0d18961eac00c808080230004004800700060154069826b03ca0d7478b8f191e1a0384046801c801300240098011005e079400085d3005a001c0018de51e4e3c9464d81d50165004e00480c9001d00260088007002600ac011802f1e223c4c321800901a6326c0b983df102235c437b8b911e060c54000809b1d610026017802300220022009c011001600bc78180070141004600a800103ca0044009802b00362be400a4013802a00040798013004600940698039003238ea00ac01301063c240078013002203246f58e45003201741ac8f2f07ba01cc6c040138096004c008801502ea004200ac00d003a00dc0154013801e032406983db193600460098023000e005479980111e3d) (ReplayFast.packedGroup 1 0x9000a020c00080030012001402640018002002c015800300120014003801b00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32721 : (runProg 6 (evenMask 217) (s32721,get4 s32721 0) p32721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h55 h57 h66 h70 h74 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u119 := (R u55 Z2787 55)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s32721 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3813,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z991,Z4946,Z991,Z991⟩,⟨Z1859,Z5859,Z1859,Z1859⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7158,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R u70 (R Z295 u66 66) 70),Z4110,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u32 Z1203 32),Z5033,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R Z6202 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7326,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4414,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5205,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6570,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨Z724,Z4753,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5464,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R Z6833 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z4973,Z1025,Z1025⟩,⟨Z1900,(R Z5985 u89 89),Z1900,Z1900⟩,⟨Z2776,(R Z7196 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z335,Z4190,Z335,Z335⟩,⟨(R u96 Z1242 96),Z5065,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z6274,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 Z3139 125),Z7398,(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z563,Z4510,Z563,Z563⟩,⟨(R u32 Z1520 32),Z5253,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6737 u89 89),Z2295,Z2295⟩,⟨Z3417,(R Z7688 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z771,Z4783,Z771,Z771⟩,⟨Z1712,Z5562,Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3618⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4994,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1960 70),Z6106,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2840,(R (R Z7239 u74 74) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z374 u6 6),Z4258,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R Z1333 u58 58),Z5116,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2162 u58 58),Z6364,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z7438 u89 89),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z628,Z4610,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5287,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z6765,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩,⟨⟨Z883,Z4907,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5697,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7071 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4018,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1148,Z5012,Z1148,Z1148⟩,⟨Z2007,Z6147,Z2007,Z2007⟩,⟨(R u122 Z2988 122),Z7297,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z470,Z4338,Z470,Z470⟩,⟨(R u32 Z1414 32),Z5160,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2223 123),Z6428,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩,⟨⟨Z665,Z4686,Z665,Z665⟩,⟨(R u96 Z1600 96),Z5362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6793,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3501⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4930,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1832,Z5759,Z1832,Z1832⟩,⟨(R (R Z2649 u50 50) u51 51),Z7101,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z4950,Z1005,Z1005⟩,⟨Z1866,Z5895,Z1866,Z1866⟩,⟨Z2748,(R (R Z7177 u74 74) u89 89),Z2748,Z2748⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨(R u32 Z1212 32),Z5042,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R Z6212 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7345 u89 89),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z544,Z4442,Z544,Z544⟩,⟨Z1463,Z5224,Z1463,Z1463⟩,⟨(R u48 Z2260 48),Z6582,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3357,(R Z7582 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z738,Z4761,Z738,Z738⟩,⟨(R u96 Z1647 96),Z5486,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z6842,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,Z4977,Z1030,Z1030⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R Z2785 u114 114),(R Z7205 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z344,Z4206,Z344,Z344⟩,⟨Z1255,Z5069,Z1255,Z1255⟩,⟨(R u105 Z2122 105),(R Z6306 u89 89),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u125 Z3151 125),Z7403,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z574,Z4538,Z574,Z574⟩,⟨(R u32 Z1530 32),Z5261,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u61 61),Z6742,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3425,(R Z7697 u89 89),Z3425,Z3425⟩⟩,⟨⟨Z775,Z4818,Z775,Z775⟩,⟨(R Z1734 u33 33),Z5581,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2474 112),(R Z7047 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3883,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u21 Z1100 21),Z4998,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u70 Z1969 70),Z6118,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2866,(R Z7248 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u70 Z380 70),Z4274,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1360,Z5137,Z1360,Z1360⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6384,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R (R Z3234 u59 59) u61 61),Z7447,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4630,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z6770,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3462⟩,⟨⟨(R Z904 u17 17),Z4911,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1798,Z5707,Z1798,Z1798⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),Z7076,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5016,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2018,(R Z6174 u74 74),Z2018,Z2018⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7302,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z475,Z4366,Z475,Z475⟩,⟨(R u32 Z1424 32),Z5176,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2228 105),(R Z6513 u89 89),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3321,(R Z7514 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z669,Z4702,Z669,Z669⟩,⟨(R u96 Z1604 96),Z5376,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2399,Z6798,Z2399,Z2399⟩,Z3510⟩,⟨⟨Z967,Z4934,Z967,Z967⟩,⟨Z1845,Z5783,Z1845,Z1845⟩,⟨Z2660,(R Z7120 u89 89),Z2660,Z2660⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,Z4958,Z1016,Z1016⟩,⟨Z1870,(R Z5962 u74 74),Z1870,Z1870⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7182 u74 74),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4158,Z320,Z320⟩,⟨(R u32 Z1219 32),Z5055,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z6254,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3078 u58 58),Z7354,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z548,Z4462,Z548,Z548⟩,⟨(R u21 Z1474 21),Z5231,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2274 112),Z6610,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3390,Z7591,Z3390,Z3390⟩⟩,⟨⟨Z742,Z4765,Z742,Z742⟩,⟨(R u96 Z1651 96),Z5537,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),Z6851,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1038,Z4982,Z1038,Z1038⟩,⟨Z1941,Z6005,Z1941,Z1941⟩,⟨(R u55 Z2797 55),(R Z7210 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z348,Z4222,Z348,Z348⟩,⟨(R (R Z1275 u9 9) u17 17),Z5074,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6320,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7413,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R Z612 u74 74),Z4566,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z5265,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R Z6750 u74 74),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3434,(R Z7707 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5624,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z7055,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3642⟩⟩,⟨⟨⟨Z177,Z3974,Z177,Z177⟩,⟨(R u70 Z1133 70),Z5002,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u55 Z1983 55),Z6130,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R Z2887 u119 119),(R Z7257 u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z389,Z4290,Z389,Z389⟩,⟨Z1377,Z5142,Z1377,Z1377⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7456,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z648,Z4646,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5306,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6779,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3467⟩,⟨⟨Z920,Z4922,Z920,Z920⟩,⟨(R Z1813 u97 97),Z5733,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7086,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3677⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4066,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1191,Z5020,Z1191,Z1191⟩,⟨(R Z2026 u119 119),(R Z6180 u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u123 Z3031 123),Z7311,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z484 u9 9),Z4382,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1431 32),Z5186,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2232 123),Z6536,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3325,Z7523,Z3325,Z3325⟩⟩,⟨⟨Z678,Z4722,Z678,Z678⟩,⟨(R u96 Z1608 96),Z5389,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6808,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3521⟩,⟨⟨Z979,Z4938,Z979,Z979⟩,⟨Z1850,Z5792,Z1850,Z1850⟩,⟨Z2672,Z7129,Z2672,Z2672⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,Z4969,Z1021,Z1021⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5974,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2764,(R (R Z7191 u74 74) u89 89),Z2764,Z2764⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4174,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5060,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z6264,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z3092 122),Z7364,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z559,Z4482,Z559,Z559⟩,⟨(R u125 Z1502 125),Z5236,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2281 112),Z6732,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3395,Z7600,Z3395,Z3395⟩⟩,⟨⟨Z748,Z4774,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5548,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z7037 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3614⟩⟩,⟨⟨⟨Z154,Z3875,Z154,Z154⟩,⟨(R u21 Z1044 21),Z4988,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1955,Z6010,Z1955,Z1955⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7219 u74 74),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z352,Z4242,Z352,Z352⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨Z2154,Z6352,Z2154,Z2154⟩,⟨(R (R Z3181 u58 58) u61 61),Z7418,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R Z617 u74 74),Z4586,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5272,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2339 105),(R Z6755 u74 74),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3445,Z7736,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4894,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z7060,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3649⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4002,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1139,Z5007,Z1139,Z1139⟩,⟨(R u55 Z1991 55),Z6138,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2892,(R Z7267 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z404,Z4306,Z404,Z404⟩,⟨(R u123 Z1404 123),Z5146,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2214 u59 59),Z6418,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7490 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z653,Z4670,Z653,Z653⟩,⟨(R u32 Z1580 32),Z5334,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6784,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3495⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4926,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨Z2645,(R Z7096 u89 89),Z2645,Z2645⟩,Z3716⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4090,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5029,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2030,(R (R Z6192 u74 74) u89 89),Z2030,Z2030⟩,⟨(R u123 Z3042 123),(R Z7321 u89 89),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z522,Z4398,Z522,Z522⟩,⟨(R u96 Z1445 96),Z5196,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6546,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,Z7533,Z3331,Z3331⟩⟩,⟨⟨(R Z697 u6 6),Z4737,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1629 32),Z5429,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6813,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3527⟩,⟨⟨Z986,Z4942,Z986,Z986⟩,⟨Z1854,Z5813,Z1854,Z1854⟩,⟨(R Z2676 u114 114),Z7139,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z4947,Z992,Z992⟩,⟨Z1860,Z5870,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z7173 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z4122,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u32 Z1206 32),Z5034,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),(R Z6203 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7327,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4418,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5209,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6572,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,(R Z7578 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z735,Z4756,Z735,Z735⟩,⟨(R u96 Z1644 96),Z5471,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z6834 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1027,Z4974,Z1027,Z1027⟩,⟨(R Z1920 u97 97),(R Z5987 u89 89),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2780,(R Z7197 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z336,Z4194,Z336,Z336⟩,⟨(R u96 Z1244 96),Z5066,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2110 105),Z6276,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u125 Z3145 125),(R Z7400 u89 89),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z564,Z4522,Z564,Z564⟩,⟨(R u32 Z1521 32),Z5257,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2304,Z6738,Z2304,Z2304⟩,⟨Z3420,(R Z7689 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z772,Z4802,Z772,Z772⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R Z7043 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4995,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1963 70),Z6108,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u55 Z2841 55),(R (R Z7240 u74 74) u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R Z377 u6 6),Z4262,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u122 Z1348 122),Z5122,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u105 Z2164 105),Z6370,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7439 u89 89),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z634,Z4614,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5288,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z6766,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,Z7771,Z3455,Z3455⟩⟩,⟨⟨Z894,Z4908,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5701,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7072,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4026,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u21 Z1151 21),Z5013,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2010,Z6148,Z2010,Z2010⟩,⟨(R u122 Z2991 122),Z7298,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z471,Z4342,Z471,Z471⟩,⟨(R u32 Z1418 32),Z5163,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2224,Z6432,Z2224,Z2224⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨Z666,Z4690,Z666,Z666⟩,⟨(R u96 Z1601 96),Z5368,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z6795 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3503⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4931,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5760,Z1834,Z1834⟩,⟨(R (R Z2651 u50 50) u51 51),Z7102,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,Z4951,Z1009,Z1009⟩,⟨Z1867,Z5934,Z1867,Z1867⟩,⟨Z2749,(R Z7178 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z308,Z4146,Z308,Z308⟩,⟨(R u32 Z1215 32),Z5044,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R Z6216 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R Z7347 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z545,Z4446,Z545,Z545⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z6584,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,(R Z7583 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z739,Z4762,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5487,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z6843,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z4978,Z1031,Z1031⟩,⟨Z1925,Z5996,Z1925,Z1925⟩,⟨(R Z2786 u114 114),(R Z7206 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z345,Z4210,Z345,Z345⟩,⟨(R u57 Z1258 57),Z5070,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6310,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7405,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z588,Z4542,Z588,Z588⟩,⟨(R u32 Z1531 32),Z5262,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u125 (R u105 Z2327 105) 125),Z6743,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3427,(R Z7699 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R (R Z1735 u33 33) u50 50),Z5582,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7048 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3635⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3884,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u21 Z1102 21),Z4999,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u70 Z1970 70),Z6120,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2878,(R Z7249 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u70 Z382 70),Z4278,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1363,Z5138,Z1363,Z1363⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z6405 u89 89),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u125 (R u123 Z3249 123) 125),Z7448,(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨Z645,Z4634,Z645,Z645⟩,⟨(R u32 Z1573 32),Z5303,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6771,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3463⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4913,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1800,Z5712,Z1800,Z1800⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7082,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5017,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2021,(R Z6175 u74 74),Z2021,Z2021⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7307,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z478,Z4370,Z478,Z478⟩,⟨(R u32 Z1425 32),Z5183,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z6515 u89 89),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨Z3322,(R Z7516 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z670,Z4710,Z670,Z670⟩,⟨(R u96 Z1605 96),Z5379,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,Z3515⟩,⟨⟨Z968,Z4935,Z968,Z968⟩,⟨Z1846,Z5784,Z1846,Z1846⟩,⟨Z2661,(R Z7122 u89 89),Z2661,Z2661⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1017,Z4966,Z1017,Z1017⟩,⟨Z1871,(R Z5964 u74 74),Z1871,Z1871⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7183 u74 74),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4162,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5057,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6261,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7356,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z550,Z4466,Z550,Z550⟩,⟨(R u21 Z1477 21),Z5232,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2275 112),Z6612,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3392,Z7592,Z3392,Z3392⟩⟩,⟨⟨Z743,Z4766,Z743,Z743⟩,⟨(R u96 Z1652 96),Z5538,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z6857,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3594⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1039,Z4983,Z1039,Z1039⟩,⟨(R Z1948 u6 6),Z6006,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u55 Z2807 55),(R (R Z7216 u74 74) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z349,Z4230,Z349,Z349⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6326,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7414,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R Z613 u74 74),Z4574,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z5266,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u125 Z2335 125),(R Z6751 u74 74),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3437,(R Z7718 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4860,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5649,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z7057 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3644⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,⟨Z1134,Z5003,Z1134,Z1134⟩,⟨Z1988,Z6131,Z1988,Z1988⟩,⟨(R Z2888 u119 119),(R Z7259 u74 74),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R u70 Z391 70),Z4294,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1383 u59 59),Z5143,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7462,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z650,Z4658,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5309,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6780,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3488⟩,⟨⟨(R Z930 u66 66),Z4923,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1814 u97 97),Z5743,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7087,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3708⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4070,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R Z1195 u85 85),Z5021,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2027 u119 119),(R (R Z6189 u74 74) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u123 Z3032 123),Z7312,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z512,Z4386,Z512,Z512⟩,⟨(R u32 Z1432 32),Z5189,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u123 Z2234 123),Z6538,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3326,Z7525,Z3326,Z3326⟩⟩,⟨⟨(R Z692 u6 6),Z4730,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1624,Z5414,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z6809,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3522⟩,⟨⟨Z980,Z4939,Z980,Z980⟩,⟨Z1851,Z5795,Z1851,Z1851⟩,⟨Z2673,Z7131,Z2673,Z2673⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z4970,Z1022,Z1022⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5977,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2770,(R Z7192 u74 74),Z2770,Z2770⟩⟩,⟨⟨Z331,Z4178,Z331,Z331⟩,⟨(R u96 Z1236 96),Z5061,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z6270,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u125 Z3133 125),Z7365,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z560,Z4490,Z560,Z560⟩,⟨(R u125 Z1508 125),Z5242,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2285 112),Z6733,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3397,Z7606,Z3397,Z3397⟩⟩,⟨⟨Z749,Z4779,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5550,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2463 48),(R Z7038 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3615⟩⟩,⟨⟨⟨Z156,Z3876,Z156,Z156⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4991,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1956,Z6012,Z1956,Z1956⟩,⟨(R u55 (R Z2811 u53 53) 55),(R Z7221 u74 74),(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨(R Z2158 u41 41),Z6361,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3182 u61 61),(R Z7434 u89 89),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z618,Z4590,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5280,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R Z6756 u74 74),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3446,Z7742,Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4900,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5681,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z7062,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4006,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u70 Z1140 70),Z5009,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u55 Z1993 55),Z6140,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R Z7278 u74 74),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u65 Z443 65),Z4310,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u123 Z1406 123),Z5147,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u105 Z2217 105),Z6419,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7491,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5336,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6785,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3496⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4927,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1821,Z5749,Z1821,Z1821⟩,⟨Z2646,Z7097,Z2646,Z2646⟩,Z3719⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4094,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1199 u119 119),Z5030,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2032 48),(R Z6194 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3043 123),Z7322,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z531,Z4402,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5197,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6547,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,Z7534,Z3333,Z3333⟩⟩,⟨⟨(R u70 Z705 70),Z4743,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1633 32),Z5430,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z6829 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3528⟩,⟨⟨Z988,Z4943,Z988,Z988⟩,⟨Z1856,Z5815,Z1856,Z1856⟩,⟨(R Z2677 u114 114),Z7140,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z4948,Z993,Z993⟩,⟨Z1863,Z5871,Z1863,Z1863⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7174 u74 74),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z4126,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u32 Z1209 32),Z5035,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R Z6204 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R Z7343 u89 89),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z541,Z4422,Z541,Z541⟩,⟨(R u96 Z1457 96),Z5221,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6578,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,(R Z7579 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z736,Z4757,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5480,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z6839,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1028,Z4975,Z1028,Z1028⟩,⟨(R Z1922 u97 97),Z5990,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2781 u114 114),(R Z7202 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z342,Z4198,Z342,Z342⟩,⟨(R u96 Z1245 96),Z5067,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2113 105),Z6294,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u125 Z3146 125),Z7401,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z565,Z4530,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5258,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2316 u41 41) u61 61),Z6739,(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3422,(R Z7691 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z773,Z4808,Z773,Z773⟩,⟨Z1725,Z5573,Z1725,Z1725⟩,⟨(R u112 Z2472 112),(R Z7044 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3881,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨(R u70 Z1966 70),Z6110,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u55 Z2843 55),(R (R Z7242 u74 74) u89 89),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z378,Z4266,Z378,Z378⟩,⟨(R u122 Z1351 122),Z5127,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6372,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u125 Z3193 125),Z7444,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4618,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5290,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R Z6768 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩,⟨⟨Z895,Z4909,Z895,Z895⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u113 Z2514 113),Z7073,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4034,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u21 Z1160 21),Z5014,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2014,Z6150,Z2014,Z2014⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7299,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z472,Z4346,Z472,Z472⟩,⟨(R u32 Z1419 32),Z5164,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2225 123),(R Z6502 u89 89),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3319,(R Z7512 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z667,Z4694,Z667,Z667⟩,⟨(R u96 Z1602 96),Z5373,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6796,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3505⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4932,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5764,Z1840,Z1840⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7118 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1014,Z4952,Z1014,Z1014⟩,⟨Z1868,Z5958,Z1868,Z1868⟩,⟨Z2750,(R Z7179 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z309,Z4150,Z309,Z309⟩,⟨(R u32 Z1216 32),Z5046,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6234,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7348 u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨(R u21 Z1471 21),Z5227,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2269 112),Z6606,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,Z7588,Z3385,Z3385⟩⟩,⟨⟨Z740,Z4763,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5505,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6848,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,Z4979,Z1036,Z1036⟩,⟨Z1929,Z5998,Z1929,Z1929⟩,⟨(R u55 Z2795 55),(R Z7207 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z346,Z4214,Z346,Z346⟩,⟨(R u57 Z1261 57),Z5071,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6314,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7406,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z590,Z4546,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5263,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 Z2329 125),(R Z6748 u74 74),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3432,(R Z7700 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4850,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5583,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7053,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3639⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,⟨(R u21 Z1104 21),Z5000,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1971,(R Z6126 u89 89),Z1971,Z1971⟩,⟨Z2882,(R Z7251 u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u70 Z383 70),Z4282,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1368,Z5139,Z1368,Z1368⟩,⟨(R u122 Z2176 122),(R Z6407 u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7453,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨Z646,Z4638,Z646,Z646⟩,⟨(R u32 Z1574 32),Z5304,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z6773,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3464⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4916,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1809,Z5720,Z1809,Z1809⟩,⟨(R u113 Z2604 113),(R Z7084 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4054,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u55 Z1167 55),Z5018,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2024 u119 119),(R Z6176 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7309 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R Z480 u9 9),Z4374,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1426 32),Z5184,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2230 105),(R Z6516 u89 89),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3323,(R Z7517 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z671,Z4714,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5380,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6801,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3517⟩,⟨⟨Z969,Z4936,Z969,Z969⟩,⟨Z1847,Z5785,Z1847,Z1847⟩,⟨Z2664,(R Z7123 u89 89),Z2664,Z2664⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z4967,Z1018,Z1018⟩,⟨Z1873,Z5966,Z1873,Z1873⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7188 u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4166,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5058,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6262,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7357,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z557,Z4474,Z557,Z557⟩,⟨(R u21 Z1483 21),Z5233,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2279 112),Z6656,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3393,Z7597,Z3393,Z3393⟩⟩,⟨⟨Z746,Z4768,Z746,Z746⟩,⟨(R u96 Z1653 96),Z5543,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z6858,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3595⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,⟨Z1040,Z4985,Z1040,Z1040⟩,⟨(R Z1950 u6 6),Z6007,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7217 u74 74),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z350,Z4234,Z350,Z350⟩,⟨Z1312,Z5078,Z1312,Z1312⟩,⟨Z2136,Z6330,Z2136,Z2136⟩,⟨Z3158,Z7415,Z3158,Z3158⟩⟩,⟨⟨(R Z614 u74 74),Z4578,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z5267,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 Z2337 125),(R (R Z6753 u74 74) u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3439,Z7733,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4871,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5658,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z7058,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,⟨(R u70 Z1137 70),Z5004,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u55 Z1989 55),Z6134,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2890 u119 119),(R Z7260 u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u70 Z392 70),Z4298,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u123 Z1395 123),Z5144,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7463,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z651,Z4662,Z651,Z651⟩,⟨(R u32 Z1578 32),Z5327,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),(R Z6782 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3489⟩,⟨⟨(R Z931 u114 114),Z4924,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1815 u97 97),Z5744,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),Z7089,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4074,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5024,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),(R (R Z6190 u74 74) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u123 Z3033 123),Z7314,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z518,Z4390,Z518,Z518⟩,⟨(R u96 Z1440 96),Z5194,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2235 123),Z6540,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3327,Z7526,Z3327,Z3327⟩⟩,⟨⟨(R Z693 u6 6),Z4733,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1627 32),Z5423,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),Z6810,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3524⟩,⟨⟨Z984,Z4940,Z984,Z984⟩,⟨Z1852,Z5800,Z1852,Z1852⟩,⟨Z2674,Z7132,Z2674,Z2674⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3833,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z4971,Z1023,Z1023⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5979,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2774,(R Z7193 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z332,Z4182,Z332,Z332⟩,⟨(R u96 Z1238 96),Z5062,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z6271,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u125 Z3134 125),Z7371,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z561,Z4498,Z561,Z561⟩,⟨(R (R Z1513 u85 85) u89 89),Z5247,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z6734,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3399,Z7607,Z3399,Z3399⟩⟩,⟨⟨Z761,Z4780,Z761,Z761⟩,⟨(R u96 Z1657 96),Z5558,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R Z7039 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3616⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4992,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u70 Z1957 70),(R Z6102 u74 74),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z7222 u74 74),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨Z359,Z4250,Z359,Z359⟩,⟨Z1328,Z5107,Z1328,Z1328⟩,⟨(R (R Z2159 u41 41) u58 58),Z6362,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R Z3184 u58 58),(R Z7435 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z621,Z4602,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5284,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 Z2341 125),(R Z6758 u74 74),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3451,Z7743,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4904,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5686,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z7063,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3654⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4010,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u70 Z1141 70),Z5010,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u55 Z1994 55),Z6145,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u122 Z2984 122),Z7293,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4314,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1407 u89 89),Z5152,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z6420,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7492,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z658,Z4678,Z658,Z658⟩,⟨(R u32 Z1582 32),Z5337,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6787,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3498⟩,⟨⟨Z936,Z4928,Z936,Z936⟩,⟨Z1822,Z5757,Z1822,Z1822⟩,⟨Z2647,Z7098,Z2647,Z2647⟩,Z3733⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4098,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5031,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2035 48),(R Z6196 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 Z3044 123),Z7323,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4406,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5198,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6548,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3335,Z7540,Z3335,Z3335⟩⟩,⟨⟨(R u70 Z706 70),Z4745,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1635 32),Z5453,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2410 48),(R Z6830 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3530⟩,⟨⟨Z989,Z4944,Z989,Z989⟩,⟨Z1857,Z5816,Z1857,Z1857⟩,⟨(R Z2678 u114 114),Z7146,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4949,Z999,Z999⟩,⟨Z1865,(R Z5887 u74 74),Z1865,Z1865⟩,⟨Z2734,(R Z7175 u74 74),Z2734,Z2734⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z4134,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u32 Z1210 32),Z5036,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),(R Z6210 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 Z3050 123),(R Z7344 u89 89),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z542,Z4438,Z542,Z542⟩,⟨(R u96 Z1458 96),Z5222,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6580,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,(R Z7580 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z737,Z4759,Z737,Z737⟩,⟨(R u96 Z1646 96),Z5484,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z6840,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z4976,Z1029,Z1029⟩,⟨(R Z1923 u97 97),Z5992,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2782 u114 114),(R (R Z7204 u74 74) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z343,Z4202,Z343,Z343⟩,⟨(R u96 Z1247 96),Z5068,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2116 105),Z6298,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u125 Z3147 125),Z7402,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z567,Z4534,Z567,Z567⟩,⟨(R u32 Z1523 32),Z5260,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2318 u41 41) u61 61),Z6740,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3424,(R Z7692 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z774,Z4816,Z774,Z774⟩,⟨(R (R Z1733 u33 33) u50 50),Z5574,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7045 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3632⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3882,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u21 Z1099 21),Z4997,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u70 Z1968 70),Z6114,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u55 Z2844 55),(R (R Z7243 u74 74) u89 89),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R Z379 u6 6),Z4270,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5133,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2167 105),Z6380,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3211,Z7445,Z3211,Z3211⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4626,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z6769,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3460⟩,⟨⟨Z900,Z4910,Z900,Z900⟩,⟨Z1797,Z5706,Z1797,Z1797⟩,⟨(R u113 Z2517 113),Z7074,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4038,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5015,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z2016,Z6152,Z2016,Z2016⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7301,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z473,Z4354,Z473,Z473⟩,⟨(R u32 Z1420 32),Z5173,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z6510 u89 89),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨Z3320,(R Z7513 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z668,Z4698,Z668,Z668⟩,⟨(R u96 Z1603 96),Z5375,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z6797,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3506⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4933,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z5767,Z1843,Z1843⟩,⟨Z2659,(R Z7119 u89 89),Z2659,Z2659⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3824,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1015,Z4956,Z1015,Z1015⟩,⟨Z1869,Z5960,Z1869,Z1869⟩,⟨Z2754,(R Z7180 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z310,Z4154,Z310,Z310⟩,⟨(R u32 Z1218 32),Z5053,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6244,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3077 u59 59),Z7353,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z547,Z4458,Z547,Z547⟩,⟨Z1472,Z5230,Z1472,Z1472⟩,⟨(R u112 Z2273 112),Z6608,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3388,Z7589,Z3388,Z3388⟩⟩,⟨⟨Z741,Z4764,Z741,Z741⟩,⟨(R u96 Z1650 96),Z5508,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6850,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,Z4981,Z1037,Z1037⟩,⟨Z1930,Z6000,Z1930,Z1930⟩,⟨(R u55 Z2796 55),(R Z7209 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z347,Z4218,Z347,Z347⟩,⟨(R u57 Z1267 57),Z5072,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6318,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7412 u89 89),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z591,Z4558,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5264,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2332 105),(R Z6749 u74 74),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3433,(R Z7706 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4851,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5603,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7054,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3641⟩⟩,⟨⟨⟨Z174,Z3886,Z174,Z174⟩,⟨(R Z1121 u6 6),Z5001,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1977,Z6129,Z1977,Z1977⟩,⟨Z2885,(R Z7252 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z386,Z4286,Z386,Z386⟩,⟨Z1374,Z5141,Z1374,Z1374⟩,⟨(R u122 Z2179 122),Z6410,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3264,Z7455,Z3264,Z3264⟩⟩,⟨⟨Z647,Z4642,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5305,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6774,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3465⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4921,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1812 u97 97),Z5724,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2605 113),Z7085,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4058,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1180,Z5019,Z1180,Z1180⟩,⟨Z2025,(R Z6178 u74 74),Z2025,Z2025⟩,⟨(R u123 Z3030 123),Z7310,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R Z483 u9 9),Z4378,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1430 32),Z5185,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 (R u105 Z2231 105) 123),Z6534,(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨Z3324,Z7522,Z3324,Z3324⟩⟩,⟨⟨Z677,Z4718,Z677,Z677⟩,⟨(R u96 Z1607 96),Z5381,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z6807 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3519⟩,⟨⟨Z970,Z4937,Z970,Z970⟩,⟨Z1848,Z5786,Z1848,Z1848⟩,⟨Z2671,Z7128,Z2671,Z2671⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z4968,Z1019,Z1019⟩,⟨(R (R Z1893 u5 5) u33 33),Z5970,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7189 u74 74),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4170,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5059,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6263,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7362,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z558,Z4478,Z558,Z558⟩,⟨(R Z1489 u61 61),Z5234,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2280 112),(R Z6731 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3394,Z7599,Z3394,Z3394⟩⟩,⟨⟨Z747,Z4773,Z747,Z747⟩,⟨(R u96 Z1654 96),Z5547,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),Z6869,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3613⟩⟩,⟨⟨⟨Z153,Z3874,Z153,Z153⟩,⟨Z1041,Z4986,Z1041,Z1041⟩,⟨(R u70 Z1954 70),Z6008,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7218 u74 74),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z351,Z4238,Z351,Z351⟩,⟨Z1315,Z5083,Z1315,Z1315⟩,⟨Z2151,Z6332,Z2151,Z2151⟩,⟨(R (R Z3180 u58 58) u61 61),Z7417,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z616,Z4582,Z616,Z616⟩,⟨(R u96 Z1547 96),Z5269,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6754 u74 74),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3443,Z7735,Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4875,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5671,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2481 112),Z7059,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3647⟩⟩,⟨⟨⟨Z187,Z3994,Z187,Z187⟩,⟨(R u70 Z1138 70),Z5006,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1990,Z6136,Z1990,Z1990⟩,⟨(R Z2891 u119 119),(R Z7266 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z398,Z4302,Z398,Z398⟩,⟨(R u123 Z1396 123),Z5145,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6417,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7474,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨(R u32 Z1579 32),Z5330,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6783,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3491⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4925,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1817 u97 97),Z5745,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2628,Z7090,Z2628,Z2628⟩,Z3715⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4082,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5028,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2029 u119 119),(R (R Z6191 u74 74) u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u123 Z3035 123),Z7315,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z519,Z4394,Z519,Z519⟩,⟨(R u96 Z1444 96),Z5195,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6545,Z2242,Z2242⟩,⟨Z3328,Z7531,Z3328,Z3328⟩⟩,⟨⟨(R Z695 u6 6),Z4734,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1628 32),Z5427,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6812,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3525⟩,⟨⟨Z985,Z4941,Z985,Z985⟩,⟨Z1853,Z5810,Z1853,Z1853⟩,⟨(R Z2675 u114 114),Z7137,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,Z4972,Z1024,Z1024⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨Z2775,(R Z7194 u74 74),Z2775,Z2775⟩⟩,⟨⟨Z334,Z4186,Z334,Z334⟩,⟨(R u96 Z1241 96),Z5064,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z6272,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 Z3135 125),Z7372,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z562,Z4506,Z562,Z562⟩,⟨Z1519,Z5250,Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z6735,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3412,Z7618,Z3412,Z3412⟩⟩,⟨⟨Z763,Z4782,Z763,Z763⟩,⟨(R u96 Z1658 96),Z5561,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R Z7040 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3617⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4993,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1959 70),(R Z6104 u74 74),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7238 u74 74) u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z360,Z4254,Z360,Z360⟩,⟨(R Z1332 u58 58),Z5111,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R (R Z2161 u41 41) u58 58),Z6363,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u125 (R u122 Z3189 122) 125),(R Z7436 u89 89),(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨Z622,Z4606,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5286,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2348,(R Z6759 u74 74),Z2348,Z2348⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4905,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5692,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7069,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4014,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1143 u85 85),Z5011,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u55 Z1996 55),Z6146,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u122 Z2985 122),Z7294,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4330,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1413,Z5158,Z1413,Z1413⟩,⟨(R u105 Z2219 105),Z6425,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7493,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z660,Z4682,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6788,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3500⟩,⟨⟨Z941,Z4929,Z941,Z941⟩,⟨Z1828,Z5758,Z1828,Z1828⟩,⟨Z2648,Z7099,Z2648,Z2648⟩,Z3735⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4106,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1201,Z5032,Z1201,Z1201⟩,⟨(R u48 Z2038 48),(R Z6198 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7324,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4410,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5203,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6552,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩,⟨⟨(R Z720 u74 74),Z4751,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5459,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6831 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3531⟩,⟨⟨Z990,Z4945,Z990,Z990⟩,⟨Z1858,Z5834,Z1858,Z1858⟩,⟨(R Z2680 u114 114),Z7147,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32721 ok32721)
