import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36610 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3277107) (lf 8707908128071660404772) (lf 17314627618)) (node (lf 127005875314855) (lf 1080977167783411747) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 8043699245025388494892) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 194620672196642) (lf 891820489163980868) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 112710479093893) (lf 3482023) (lf 8560199085085080240196) (lf 112710479093893)) (node (lf 12819226767) (lf 9150512881256066826256) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849485) (lf 9371864833728054919240) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366860) (lf 8707610875103090622472) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 8043555121041219354652) (lf 12416639157) (lf 12416639157)) (node (lf 1810645) (lf 725162012774154252) (lf 1810645) (lf 1810645)) (node (lf 69827243499579) (lf 8559964868217642598414) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224602) (lf 1080956277062393896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 9371765731446508404766) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 1157516374034399258) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 8707773012386257649686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8707745999584586399782) (lf 10134610055)) (node (lf 89464347826477860678582280) (lf 1135039055815114819) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 9372026949020989390894) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1157552660871446598) (lf 16577781959) (lf 16577781959))) (node (node (lf 1216014783430656015) (lf 3309947) (lf 127556637229126) (lf 1216014783430656015)) (node (lf 16174686383) (lf 7526983234382605828120) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623686) (lf 8855401038958056620110) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16711852213) (lf 9076707886164538376200) (lf 16711852213) (lf 16711852213))) (node (node (lf 118209782210711) (lf 783712100156727324) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845873339) (lf 7896026204447548293148) (lf 16845873339) (lf 16845873339)) (node (lf 16577650887) (lf 1062938032141598732) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227422780) (lf 9529868302) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550765582) (lf 1135001672419213347) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 9371864810638310735902) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 747687708901818404) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 91269800181786) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 137450094542886) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 8043483056850111528976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 9371864823832450269238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 15570575464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 702640711203520528) (lf 135255500439656) (lf 1187857)) (node (lf 3825639461) (lf 7379535382582227583000) (lf 3825639461) (lf 3825639461)) (node (lf 5436465169) (lf 9372063014101892137072) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 747674507313201164) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1269787) (lf 1134992876326117404) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9371864809538799108124) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 891801246435426318) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118619870) (lf 129751902421006) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319065) (lf 819754092724666420) (lf 1319065) (lf 1319065)) (node (lf 112713432342661) (lf 7379508369780556333096) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038159) (lf 1157562554194542628) (lf 14967038159) (lf 14967038159)) (node (lf 3162395) (lf 8707908122574102265882) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454317793767399558) (lf 3539297) (lf 13556596786) (lf 7379454317793767399558)) (node (lf 15906250925) (lf 7379508356586416799760) (lf 15906250925) (lf 15906250925)) (node (lf 1679437) (lf 8855337977568157040698) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 639585917232857096) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252850312) (lf 954842291477438480) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 6715326497336932417564) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174948497) (lf 141296371384328) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259286072) (lf 107761535320076) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073901723) (lf 954849988058832926) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 7379454321087469649950) (lf 8523341879) (lf 8523341879)) (node (lf 14832853195) (lf 141297310908438) (lf 14832853195) (lf 14832853195)) (node (lf 3195139) (lf 8707610882799672016918) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 1135007169977434147) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468216364308684866) (lf 9298059825442386935848) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827033) (lf 1157560355305472038) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 1062939679261081636) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 9798992004) (lf 3359031) (lf 129753378816036) (lf 9798992004)) (node (lf 819750800968704134) (lf 1144027563506122819) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964805) (lf 9372080991117006307372) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908965) (lf 1044942876494856260) (lf 1908965) (lf 1908965))) (node (node (lf 918820095555379332) (lf 3252619) (lf 127556503011396) (lf 918820095555379332)) (node (lf 3288719401) (lf 5829873772398985314328) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629957) (lf 9150548940839411433544) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 891787497708077064) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1252047979033067543) (lf 927825091357073432) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 7379481341585722294300) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 738678858970333196) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 84671925010446) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 17044242358287) (lf 810742494416699427) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 7822257243650597011486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 891801247240732698) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 127553416003606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 8560181054193896308774) (lf 13355901063)) (node (lf 92919941079177) (lf 1144052852273938467) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 8855355988668131672116) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 17248600134) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 3441021) (lf 135253218738246) (lf 113809185431687)) (node (lf 11879653521) (lf 6715371531134182948888) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 9372026966613175435342) (lf 122609439695047) (lf 122609439695047)) (node (lf 15369674933) (lf 137448081276936) (lf 15369674933) (lf 15369674933))) (node (node (lf 7896026202252887867526) (lf 819740897712562204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116066455) (lf 1107974028415385612) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599005) (lf 8560172033800502018062) (lf 16980599005) (lf 16980599005))) (node (node (lf 7010483411371519295630) (lf 819750793317302307) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 8043735266125826129950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 882795697723179044) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 1044919782925025306) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110510650499205) (lf 3490125) (lf 1044942872669356082) (lf 110510650499205)) (node (lf 12483674284) (lf 6715326490739862650896) (lf 12483674284) (lf 12483674284)) (node (lf 58829174317131) (lf 9371900852629469298742) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063176) (lf 15839010924) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175854089) (lf 756683906732064784) (lf 9224480052113669275756) (lf 26939175854089)) (node (lf 1499191) (lf 7896107267041817853976) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 88521021857818) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 9076545758776975998988) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 756691603313459230) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 8043744272225569259548) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 1062938032275816462) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 6125012669280108625942) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 417827) (lf 1116991671687872547) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 7896026211044618059816) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 141298384650278) (lf 14966972575) (lf 14966972575)) (node (lf 3293467) (lf 135250265948186) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42333143965709) (lf 3260771) (lf 1108013059601662002) (lf 42333143965709)) (node (lf 15906349229) (lf 7896044212248988041232) (lf 15906349229) (lf 15906349229)) (node (lf 59928551661581) (lf 7896134307331279798330) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 8559928836122088685576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 1116971880478433296) (lf 1269907) (lf 1269907)) (node (lf 1107989974287310998) (lf 7822131141761518780444) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698602643) (lf 1157533965012746248) (lf 14698602643) (lf 14698602643)) (node (lf 16712130777) (lf 108861046964236) (lf 16712130777) (lf 16712130777))) (node (node (lf 981886983952629915) (lf 1080950779503992862) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 8043555122140730982430) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 1157536164975558678) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 891795194289471510) (lf 3260675) (lf 3260675))) (node (node (lf 1026915284316102788) (lf 1080966172667043898) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127007486189767) (lf 8855364989270316662824) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 108862456250418) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 8560172045895129923620) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074117765) (lf 3375425) (lf 909818389160411174) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1117010363385823299) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 8043618181331607306286) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 13154656324) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582788) (lf 3408249) (lf 137452107808836) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 7379400274593406222360) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9372081006510169096264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153054011597586640) (lf 7305793433487435923464) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118207768879251) (lf 1080947480969371672) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 7379508363183486566428) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 88520081686540) (lf 14564384967) (lf 14564384967)) (node (lf 1144052860663316666) (lf 8560027918612425900046) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915343) (lf 900814488306475052) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 9150422816960100646942) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 1157552657918656538) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 137449020801046) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 8707773021182350671910) (lf 40133852274697)) (node (lf 128105521160359) (lf 6198790635077291409424) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 8043618185729653817398) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 1062960573539254346) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 3359103) (lf 127556905664586) (lf 113810124955783)) (node (lf 11289668611578937106466) (lf 7527046284777389129752) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 999913480378728646) (lf 9372081013107238862932) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136354744402100) (lf 7453160222693544607756) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 1677910025) (lf 900805692213452828) (lf 1677910025) (lf 1677910025)) (node (lf 4094124061) (lf 8855274910680699322396) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 1157507577135939598) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 8560181040999756775438) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843072142) (lf 963865983540641827) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9298140884738121613342) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 1044925284308811812) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 7453367395972985421850) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92919001391241) (lf 3359063) (lf 909835981346619442) (lf 92919001391241)) (node (lf 1417261) (lf 8043492064049366286352) (lf 1417261) (lf 1417261)) (node (lf 12175328513094859710530) (lf 9371909859828724056118) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 9150666052579047833768) (lf 1157560360003092588) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82209907429036952849072136) (lf 819734300642795536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 8855355973274968883224) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 1157502079175065608) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323383) (lf 909804095509250060) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1270064576834289691) (lf 819741997224189982) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091037) (lf 9150566931048665137180) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1157560353694859278) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 6125057705276382412822) (lf 1056889) (lf 1056889))) (node (node (lf 1315075283132653602) (lf 918834384642531382) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1026937276964864197) (lf 7379535391378320605224) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778321) (lf 909818394999078950) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006483456327693) (lf 3309929) (lf 16509747250) (lf 1207006483456327693)) (node (lf 26941189316623) (lf 7822320286348798918672) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 8855419042361449857082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 675614714251886600) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704687645) (lf 702645109250031640) (lf 5704687645) (lf 5704687645)) (node (lf 3825655861) (lf 9150296715071022415900) (lf 3825655861) (lf 3825655861)) (node (lf 14631469202) (lf 1062938031873163272) (lf 14631469202) (lf 14631469202)) (node (lf 69827377979499) (lf 111060070252556) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1946378253) (lf 774711499381112872) (lf 1946378253) (lf 1946378253)) (node (lf 12819292335) (lf 7379508364282998194206) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 10805755926) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326211) (lf 10066739222) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 1135017065582231619) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 9371909852132142661672) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777873) (lf 129753177489458) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 8560181053094384680996) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 9597689991) (lf 3506497) (lf 1125991174495420454) (lf 9597689991)) (node (lf 57727112241161) (lf 1144034160575987779) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754491495030974873608) (lf 8855364992568851546158) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15369543845) (lf 1157562556342026308) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 3506553) (lf 111063962566726) (lf 43433863553039)) (node (lf 7583703057) (lf 6198817661073102192664) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 9150666036628746534988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818463007429755056) (lf 107761266884616) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450011) (lf 9371756723147742019612) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441649815) (lf 891801246301208588) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 891790796242960398) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431767) (lf 954857684640227372) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 7896107270340352737310) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 17248239642) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 90170288537626) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989885655154697) (lf 3162443) (lf 127554489745446) (lf 1188989885655154697)) (node (lf 128104447385737) (lf 5829873768000938803216) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 8855337975369133785142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 1107996569813041226) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927828394321764486) (lf 3539327) (lf 135253487173706) (lf 927828394321764486)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 999913480378695822) (lf 9372081014206750490710) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511255) (lf 6125057699778824273932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 972865490711134344) (lf 963856087936163868) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 8043681221830785957916) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 747686058359308302) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577470014) (lf 111060204470286) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 270361) (lf 1116988373152940067) (lf 270361) (lf 270361)) (node (lf 1459212463588810818) (lf 7379481348182792060968) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070935) (lf 11007172644) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 7453376403172240179226) (lf 3408153) (lf 3408153)))) (node (node (node (lf 6198790635083801870468) (lf 3440993) (lf 1107994367903711282) (lf 6198790635083801870468)) (node (lf 11068316686594672459788) (lf 7379454313390888255504) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119860593524939) (lf 9372026953419035902006) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255266891) (lf 17249026170) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059465) (lf 918813493921603600) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 9372080980121890029592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 725164211529007112) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371723958) (lf 1107962482066341900) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 102814874558611) (lf 900806791725080606) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 9372062967922403770396) (lf 4228341791) (lf 4228341791)) (node (lf 51133398212635) (lf 1157515274254319638) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 8560027923010472411158) (lf 2105593) (lf 2105593))) (node (node (lf 95119098552453) (lf 963870381587324982) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839556) (lf 9371783751342576058408) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 729121) (lf 1157554857747251238) (lf 729121) (lf 729121)) (node (lf 3195173) (lf 9076545771971115532324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95117487743109) (lf 3375473) (lf 8707755023276515573828) (lf 95117487743109)) (node (lf 11879702671) (lf 9150485859658302554128) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849541) (lf 9150666026733141884986) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 90169080578056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 151738242203676) (lf 774702703288090648) (lf 151738242203676) (lf 151738242203676)) (node (lf 8120639541) (lf 7379454319987958022172) (lf 8120639541) (lf 8120639541)) (node (lf 1531274456747122756) (lf 1107974028146950152) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 68727732002875) (lf 137448349712396) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 85837127663781805736280076) (lf 927833887450095656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 7896026205547059920926) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 1125988427595989014) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023))) (node (node (lf 1324087980348203042) (lf 1135019264605519907) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127008023044231) (lf 9372062974519473537064) (lf 127008023044231) (lf 127008023044231)) (node (lf 1712289) (lf 135250735710258) (lf 1712289) (lf 1712289)) (node (lf 3359023) (lf 9224263839749136498724) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1106053) (lf 3309875) (lf 127554355527716) (lf 1106053)) (node (lf 127004935774343) (lf 1080977167783411779) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575865442438) (lf 9371864818334892130348) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892581) (lf 891820487016497220) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3506545) (lf 111063828348996) (lf 112711552835717)) (node (lf 105015105872015) (lf 9371873810140984098832) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 8855365006862502707272) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366828) (lf 91268592222216) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 47832447049751) (lf 837753098071392280) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 9297933718055750565916) (lf 12416639145) (lf 12416639145)) (node (lf 1745093) (lf 1157507577001721868) (lf 1745093) (lf 1745093)) (node (lf 67627146502203) (lf 82472901722126) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8117414157133615939724) (lf 1116985074618228776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 7379535385880762466334) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 88521021210650) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 111060741341206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 107763280150566) (lf 11208351879)) (node (lf 89464347826477860678565896) (lf 1144046255204073507) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 9372080992216517935150) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1062958374515998790) (lf 16577781927) (lf 16577781927))) (node (node (lf 1216014783430770703) (lf 3375485) (lf 129755660517446) (lf 1216014783430770703)) (node (lf 11879686313) (lf 7895918115857467949080) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 9150548944137946316878) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980418773) (lf 127552476479496) (lf 16980418773) (lf 16980418773))) (node (node (lf 6715326495144419672198) (lf 783712101566103580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325083) (lf 8043600157037493141532) (lf 12819325083) (lf 12819325083)) (node (lf 14430036119) (lf 1157554856002420748) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672121417788) (lf 1107963581577969678) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87421577519247) (lf 1144008871808172067) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 8855364983772758523934) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 1157516374705487908) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 9076545766473557393434) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261111943) (lf 3391821) (lf 9224480013630762303526) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 9371648630159615164432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 7896134305132256542774) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 17248878696) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 711647908310794256) (lf 137454523727976) (lf 9346855575561)) (node (lf 11363464596172608782372) (lf 8043618169236979400728) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436448841) (lf 9372081028500401651824) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537855774774) (lf 7231871351402665394188) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 32437673631771) (lf 1134992876326379548) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 8043708243428550230044) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 909815644944941070) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118619838) (lf 135249460641806) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1319057) (lf 900818886352986164) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 7527082322370501181480) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587351) (lf 91262820859937) (lf 17114587351) (lf 17114587351)) (node (lf 3195163) (lf 127553684439066) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793767399556) (lf 3162467) (lf 1107996566926999602) (lf 7379454317793767399556)) (node (lf 12684992677) (lf 7379517363785671557136) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 9150485882748046737466) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564993069) (lf 7231763262812585050120) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7674638256168252833928) (lf 963849490866135056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 6862900449926877265948) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698602709) (lf 882794046778015752) (lf 14698602709) (lf 14698602709)) (node (lf 113643749955258445145505848) (lf 7453376395475658784780) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073868947) (lf 963857187447529502) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228243487) (lf 7895963155152276619294) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 882794047717539862) (lf 16846135515) (lf 16846135515)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565637) (lf 1144014369366392867) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762355195970) (lf 9371846801737359360040) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827025) (lf 1125991174495322145) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 11006263332) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9463472261) (lf 3408183) (lf 135250937036836) (lf 9463472261)) (node (lf 1035927981531660455) (lf 1080980466318344227) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1157552660737228868) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3277175) (lf 129755526299716) (lf 918828891648401540)) (node (lf 3288719377) (lf 6198808653873847435288) (lf 3288719377) (lf 3288719377)) (node (lf 121509793800333) (lf 9298239987019668127816) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132188794928) (lf 909801896485994504) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1252047979033116695) (lf 963853888912908312) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 8043564128240474112028) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 1157515273583230988) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067032763) (lf 6125057700878335901710) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 810742495423397932) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 7896044219945569435678) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 909815645750247450) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 129752439291926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 8707755006783841157158) (lf 13356032135)) (node (lf 128104447402149) (lf 1144052852273938499) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 9371864822732938641460) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 1107994370789785670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938927759) (lf 3473789) (lf 137452242026566) (lf 96217938927759)) (node (lf 16174686377) (lf 7379454317788934766616) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 9372062995410194464846) (lf 113813078204559) (lf 113813078204559)) (node (lf 138555109966036) (lf 8559928838321111941132) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 7896026205551489900678) (lf 819740898585133084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548349) (lf 7822257242551085383708) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 1125988426924900364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598973) (lf 107761669537806) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191075032088930599054) (lf 819750794189783086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 8043744273325080887326) (lf 565315) (lf 565315)) (node (lf 6376087583) (lf 891802890870751265) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 1062934181702942746) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92919001325701) (lf 3359055) (lf 1062957271447273522) (lf 92919001325701)) (node (lf 1425580) (lf 6862900443329807499280) (lf 1425580) (lf 1425580)) (node (lf 58829979623499) (lf 8855401025763917086774) (lf 58829979623499) (lf 58829979623499)) (node (lf 9150666052579048063144) (lf 15838748780) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44533509398537) (lf 783705503086960656) (lf 137455463252086) (lf 44533509398537)) (node (lf 31339772796967) (lf 8043681219631762702360) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 141303082745889) (lf 5436416017) (lf 5436416017)) (node (lf 136905775440087) (lf 9224119711366920847372) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1270046982769180699) (lf 783713199668355102) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091061) (lf 9298122869240100470812) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 10805690382) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 693636809342795798) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 1135006070465789987) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8855256902879259574312) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 882796797234806822) (lf 17114587295) (lf 17114587295)) (node (lf 3326235) (lf 137449289236506) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42334217707533) (lf 3309923) (lf 15838576690) (lf 42334217707533)) (node (lf 15906218125) (lf 8043618164838932889616) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947140) (lf 8043735281518988918842) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 8707502788712033533960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3557007385) (lf 1134986279256350736) (lf 3557007385) (lf 3557007385)) (node (lf 1107986675685179542) (lf 7895918118056491204636) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14631485652) (lf 909815644542287880) (lf 14631485652) (lf 14631485652)) (node (lf 16712016089) (lf 9076689873965052117004) (lf 16712016089) (lf 16712016089))) (node (node (lf 981886983818403986) (lf 1116979577059827742) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 7379481342685233922078) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 1044923634303172630) (lf 14967070923) (lf 14967070923)) (node (lf 3285391) (lf 909809593067388950) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682362613892) (lf 1144016568389754938) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113812943986823) (lf 9150512894450206359592) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 111061479538738) (lf 1810641) (lf 1810641)) (node (lf 3424553) (lf 107763145932836) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221601413) (lf 3408193) (lf 1044926379994791974) (lf 13221601413)) (node (lf 1384489) (lf 1135024762163740707) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 7600959373956556062766) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 17248583748) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3424633) (lf 9224480030123436720196) (lf 1171471)) (node (lf 7583703085) (lf 7526974227183351070744) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 8855419052257054507084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153054011597586608) (lf 7453367386077380771848) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 100615985504407) (lf 1116976278524944408) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 7600869292068403839004) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 141296639819788) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663316666) (lf 90169483231246) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431771) (lf 918828887084204067) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9297996769550045495326) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 1062938033081122842) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 6125057707475405668378) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 111061815083046) (lf 40134926016521)) (node (lf 128104447402121) (lf 7379382255796850196496) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 9297996782744185028662) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551554600) (lf 1157554860163170378) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198697607) (lf 3383707) (lf 9076843030437243453514) (lf 113811198697607)) (node (lf 1378131176279400482) (lf 7379481339386699038744) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8191291231262545068174) (lf 9150666042126304673878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138553767657652) (lf 9076473701182937939980) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 84628054252200188107210760) (lf 918820090991370268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 9150422815860589019164) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 725164211931660302) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 108861181181966) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 963865983540813870) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9371927861033094037534) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 1157552658589745188) (lf 8523604047) (lf 8523604047)) (node (lf 3293463) (lf 8707745992987516633114) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 1044943972181000242) (lf 110511187435657)) (node (lf 26941055082509) (lf 8855148803294062952464) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328519691929477186) (lf 9298140897932261146678) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 9150666052578913616040) (lf 1126029660020228204) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907429036952849055752) (lf 837748700024881168) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 9371864807339775852568) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948559) (lf 725157614459142152) (lf 16174948559) (lf 16174948559)) (node (lf 140204310192311) (lf 1044912086343630860) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421711769747) (lf 819741998096760862) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1125988427059118094) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 7231862349700968775702) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681179164706) (lf 927841584031383587) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 954875284611965060) (lf 8043618178033072422952) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761945) (lf 1157536166049300518) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530069517) (lf 3342697) (lf 16778215474) (lf 1207006484530069517)) (node (lf 1360121175547961382) (lf 7896107262643771342864) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 114912724082885) (lf 9150566947541339553850) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 7305604282303086018568) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 151736094523416) (lf 711652306357305368) (lf 151736094523416) (lf 151736094523416)) (node (lf 3825655833) (lf 9297870667660967264284) (lf 3825655833) (lf 3825655833)) (node (lf 14631485586) (lf 1157554855733985288) (lf 14631485586) (lf 14631485586)) (node (lf 69827377979483) (lf 9076707888363561631756) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 4093878299) (lf 783718697226534947) (lf 4093878299) (lf 4093878299)) (node (lf 12819292319) (lf 8043591150937750011934) (lf 12819292319) (lf 12819292319)) (node (lf 16846119115) (lf 17248206870) (lf 16846119115) (lf 16846119115)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012546469922) (lf 1144024264971190339) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127008023109831) (lf 9298239969427482083368) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 141303082745906) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 8707755005684329529380) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 10134560903) (lf 3522881) (lf 7305793449980110340134) (lf 10134560903)) (node (lf 57727649128485) (lf 1117024657037197347) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 9150512897748741242926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 909835987185123398) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3539321) (lf 9076707920249398837318) (lf 43433863667727)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 9372026965513663807564) (lf 1695823) (lf 1695823)) (node (lf 16980582613) (lf 7453376393276635529224) (lf 16980582613) (lf 16980582613))) (node (node (lf 100615985488019) (lf 756690503801831452) (lf 100615985488019) (lf 100615985488019)) (node (lf 67623924949019) (lf 6863008536317934354460) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967038151) (lf 909815644810723340) (lf 14967038151) (lf 14967038151)) (node (lf 68727732019293) (lf 909805195020877838) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86440483642843358226989070) (lf 981879282806915107) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 8043681222930297585694) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 1107974029354909722) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 747682203894595610) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728896521) (lf 3195211) (lf 129753513033766) (lf 1188989886728896521)) (node (lf 6789194545579406164104) (lf 6641530507245635469328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 9150485880549023481910) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 1157560357721391178) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837190414786694) (lf 684626310546522128) (lf 137452510462026) (lf 927837190414786694)) (node (lf 3825639475) (lf 7896026202248525037592) (lf 3825639475) (lf 3825639475)) (node (lf 999912930287337614) (lf 9372026973210245202010) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69827109511223) (lf 7305649320498383061004) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972878685320454294) (lf 981870486713819164) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 9371846795140289593372) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 88520215904270) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 9076707889463073259534) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 1135002771930857507) (lf 270353) (lf 270353)) (node (lf 1459212463857246274) (lf 7600842277067709333544) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967070927) (lf 17248321572) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 8707755000186771390490) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7379382255801213173892) (lf 3473761) (lf 1126008766681628722) (lf 7379382255801213173892)) (node (lf 11068532865974057410572) (lf 7527028265980833103888) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13826097355) (lf 9372062982216054931510) (lf 13826097355) (lf 13826097355)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 927820693310300176) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 6198817663272125448220) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432081) (lf 738678858701897736) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 1125976880844259340) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603027) (lf 918821190502998046) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 9372080982320913285148) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978075) (lf 747686058896179222) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105585) (lf 90170020102166) (lf 2105585) (lf 2105585))) (node (node (lf 125905692598437) (lf 1080963973643681827) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 7600959370658021179432) (lf 1630279) (lf 1630279)) (node (lf 1056849) (lf 11141390374) (lf 1056849) (lf 1056849)) (node (lf 3260709) (lf 882795691481907236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 95118293082253) (lf 3408241) (lf 108864805060676) (lf 95118293082253)) (node (lf 97318524477583) (lf 9298059812248247402512) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 9372026955618059157562) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 747672308289945608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 783709901133471768) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 8043537106642709839900) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 1157560353292206088) (lf 14564368581) (lf 14564368581)) (node (lf 68727731871803) (lf 675618012786769934) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 121506572230797) (lf 954855485616971816) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 8043600158137004769310) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 738678859909857306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 9076680872263355498518) (lf 3514795) (lf 3514795))) (node (node (lf 100617059377319) (lf 1144026463994478627) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865450695) (lf 9372080988917983051816) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9445732885817342951584) (lf 141303753916466) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162419) (lf 8560199067492894195748) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1204357) (lf 3326259) (lf 9076843009546522525732) (lf 1204357)) (node (lf 127005875364007) (lf 1135020364117164067) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 9298140892434703007788) (lf 1646665) (lf 1646665)) (node (lf 1884388) (lf 1157533969039278148) (lf 1884388) (lf 1884388))) (node (node (lf 112711552966797) (lf 3539313) (lf 9076707919149887209540) (lf 112711552966797)) (node (lf 855780697969049742) (lf 9372026932528314974224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323589) (lf 9150512912042392404040) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 9076545756577952743432) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1252030385236410391) (lf 900803493189935128) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 9371720694350722990108) (lf 12416639129) (lf 12416639129)) (node (lf 14564368581) (lf 725164211797442572) (lf 14564368581) (lf 14564368581)) (node (lf 13946297033705294348346) (lf 9224047654872394416142) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 990895282853224588) (lf 1134999473396146216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 499761) (lf 7527109338470707314718) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 882794047985975322) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 9076707893861119770646) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 9076680881059448520742) (lf 13355835527)) (node (lf 97318121824421) (lf 1144046255204073539) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 9371765743541136310324) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1157554859894734918) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3391869) (lf 9076861042636729712710) (lf 87420906365063)) (node (lf 11879686289) (lf 8043492068447412797464) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 9371909873022863589454) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980418741) (lf 129751499767816) (lf 16980418741) (lf 16980418741))) (node (node (lf 7895918115861830975622) (lf 810733698323603484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845889723) (lf 9371765730346996776988) (lf 16845889723) (lf 16845889723)) (node (lf 16577650839) (lf 10805673996) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025498287898684) (lf 7305793436785970806798) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 105014031999119) (lf 1144008871808360492) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105521) (lf 9150512888952648220702) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 90170758414372) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 882790193923768346) (lf 3277077) (lf 3277077)))) (node (node (node (lf 84122371432581) (lf 3440973) (lf 891820483057057842) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 6198817656675055681552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 9150512902146787754038) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 1157562558757945448) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854093) (lf 711647910458277904) (lf 135255768875116) (lf 26939175854093)) (node (lf 12416622757) (lf 7527172385566955733016) (lf 12416622757) (lf 12416622757)) (node (lf 7583965261) (lf 9372081032898448162936) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672231) (lf 7453232280287582666764) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 50029859676187) (lf 1144000075715338268) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 9371873816738053865500) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 1044923633766301710) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 137448483930126) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 954862082686738484) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 7379517376979811090472) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 91270270042150) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 129752707727386) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155085) (lf 3195235) (lf 1062977062656868402) (lf 1155085)) (node (lf 11611185293) (lf 7896026197850478526480) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 8043699252721969889338) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 7305550239107557474312) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403111059) (lf 1080943082922598416) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552431766) (lf 7379409283991684235292) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14430150803) (lf 1157532865501102088) (lf 14430150803) (lf 14430150803)) (node (lf 13872528070709319761976) (lf 8560181039900245147660) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 837756402579759250) (lf 963857187447791646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341871) (lf 8043537107742221467678) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 891801246972297238) (lf 14832853147) (lf 14832853147)) (node (lf 3227907) (lf 9224119716864478986262) (lf 3227907) (lf 3227907))) (node (node (lf 810742502202318980) (lf 1144014369366499382) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1468220762757849154) (lf 9371864816135868874792) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2105567) (lf 1125991177113255974) (lf 2105567) (lf 2105567)) (node (lf 3260711) (lf 7305793448880598712356) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 11074084997) (lf 3359035) (lf 137449960325156) (lf 11074084997)) (node (lf 1035923583082487942) (lf 1144030862041055299) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 40136939708425) (lf 7600878309163263246382) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1062957275004371012) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453732493) (lf 3342711) (lf 9224434994127162933316) (lf 918828892453732493)) (node (lf 7583703087) (lf 6715317487938654404632) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 9372026963314640552008) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161131920359472) (lf 1062924286098292744) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 87421443301523) (lf 981868287690825752) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622837) (lf 6715425576528734748700) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822150) (lf 747686058225090572) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139654890217690) (lf 7231862345302922264590) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 52228882915351) (lf 819749693805658147) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 8043618172535514284062) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 1157536165243994138) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 9076861016248450646038) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3293511) (lf 108862791794726) (lf 1122313)) (node (lf 97318121824393) (lf 5756068777307456864272) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 9372026952319524274228) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 1126008769299300422) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198713999) (lf 3506557) (lf 9224480031222948347974) (lf 113811198713999)) (node (lf 16174686353) (lf 7527028270378879615000) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 9372081009808703979598) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555109966004) (lf 9224011624975863758860) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 7896026205551422750854) (lf 837755297094647836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 7896044218846057807900) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 1157562552583929868) (lf 1777753) (lf 1777753)) (node (lf 16980484317) (lf 9076680867865308987406) (lf 16980484317) (lf 16980484317))) (node (node (lf 8191210140627843104918) (lf 927837185984806947) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 8855419026968287068190) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 891802896977936420) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 10335174682) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187370117) (lf 3391829) (lf 13153894450) (lf 110511187370117)) (node (lf 1523884) (lf 7379409277394614468624) (lf 1523884) (lf 1523884)) (node (lf 58829979639883) (lf 9150548930943806783542) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855486620552901755048) (lf 17248911468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82208726765350394861289480) (lf 783705504496336912) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 7600977376260437671960) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965201) (lf 137449759055994) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 882782497342373900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064574955225115) (lf 783713201077731358) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12684992669) (lf 9371909845535072895004) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 17248141326) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 84672461881366) (lf 1056895) (lf 1056895))) (node (node (lf 29140078370853) (lf 837769590745808950) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 9150404808059149271080) (lf 125907840311429) (lf 125907840311429)) (node (lf 778333) (lf 1157532867514368038) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217805837) (lf 3342691) (lf 1108015258624950322) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 7527172381168909221904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 8043744288718243676218) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429734148749316948012) (lf 78074452492296) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 5704491033) (lf 1143993478645571600) (lf 5704491033) (lf 5704491033)) (node (lf 9076653869361651826838) (lf 8043492070646436053020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119861130461330) (lf 1044923633363648520) (lf 119861130461330) (lf 119861130461330)) (node (lf 9445854497302006923448) (lf 9224263826554996965388) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981886983952621714) (lf 1134993975837745182) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 8043564129339985739806) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 1157552657650221078) (lf 16846151899) (lf 16846151899)) (node (lf 3293443) (lf 1044917583901769750) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682631049348) (lf 1080973869248479299) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023060679) (lf 8855401018067335692328) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 127554154201138) (lf 2105565) (lf 2105565)) (node (lf 3457321) (lf 9076680879959936892964) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13221798021) (lf 3440961) (lf 1062940778772709414) (lf 13221798021)) (node (lf 22542605918217) (lf 1144031961552699459) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 8855337970971087274030) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876165) (lf 1107993271278157892) (lf 1876165) (lf 1876165))) (node (node (lf 25840603766799) (lf 3449251) (lf 8560199086184591867974) (lf 25840603766799)) (node (lf 3288670225) (lf 8043483061248158040088) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 9298140910026889052236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153054011597390000) (lf 8560172030501967134728) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118208171548823) (lf 1143997876692082712) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 8043591149838238384156) (lf 1531963) (lf 1531963)) (node (lf 14564384919) (lf 882794047046451212) (lf 14564384919) (lf 14564384919)) (node (lf 138555311210682) (lf 91268994875406) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 34636696838159) (lf 927836086473162787) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 9371783745845017919518) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1157554856941944858) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 7231862351899992031258) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 9076707902657212792870) (lf 40134926082057)) (node (lf 97318121808009) (lf 7526956208386795044880) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 9371783759039157452854) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598065704) (lf 13557309514) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198828687) (lf 3408255) (lf 129755928952906) (lf 113811198828687)) (node (lf 1378133375302656034) (lf 7527055291976643887128) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 936862535504150670) (lf 9372026971011221946454) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135043460841767092) (lf 7305604284502109274124) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 101715094462601) (lf 927827290380328988) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 9297996768450533867548) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 1157509776159227918) (lf 5973401625) (lf 5973401625)) (node (lf 69827243728991) (lf 9076689875064563744782) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270367) (lf 1080959575597105187) (lf 270367) (lf 270367)) (node (lf 11953868503918762827842) (lf 9372026940224896368670) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 1062939682818326564) (lf 6375989279) (lf 6375989279)) (node (lf 3326231) (lf 107762474844186) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 1062958370958917682) (lf 110512261177481)) (node (lf 59926672416781) (lf 6641584550441164013584) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063694914) (lf 9371927874227233570870) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255283307) (lf 17248993398) (lf 8255283307) (lf 8255283307))) (node (node (lf 79724190736521) (lf 900799095143424016) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 7896134288639582126104) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448465) (lf 1157503178686709768) (lf 14027448465) (lf 14027448465)) (node (lf 135805189939383) (lf 1062926485121548300) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 102815008792731) (lf 837756396606275614) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 9371927859933582409756) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 725164212468531222) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 7305649325995941199894) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681447600162) (lf 927841584031490102) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1026932878649892996) (lf 8855274917277769089064) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 761937) (lf 1044926383820439590) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 8707610890496253411364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1207006484530167821) (lf 3178861) (lf 7453376426261984362564) (lf 1207006484530167821)) (node (lf 1360121175547961358) (lf 8043681215233716191248) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 130306155323595) (lf 9298140900131284402234) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 84671522357256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 151738242007064) (lf 711652308504789016) (lf 151738242007064) (lf 151738242007064)) (node (lf 8120639543) (lf 9371657643955939688476) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 10805641224) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 129751768203276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6241361947) (lf 819747495654899752) (lf 6241361947) (lf 6241361947)) (node (lf 17114325175) (lf 6863008537417445982238) (lf 17114325175) (lf 17114325175)) (node (lf 14698504347) (lf 1107974029086474262) (lf 14698504347) (lf 14698504347)) (node (lf 3416479) (lf 7453367393773962166294) (lf 3416479) (lf 3416479))) (node (node (lf 1324083581899038754) (lf 927853678659469347) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 118211393151111) (lf 9372026945722454507560) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777825) (lf 1318962) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 108862657576996) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 11208302727) (lf 3547567) (lf 7453367402570055188518) (lf 11208302727)) (node (lf 57727112224777) (lf 1117024657037197379) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 9371873826633658515502) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1157536168196784198) (lf 15638257863) (lf 15638257863))) (node (node (lf 1215997190170869775) (lf 3187075) (lf 9224281872839343685702) (lf 1215997190170869775)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139655) (lf 9372062994310682837068) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980582581) (lf 108860778528776) (lf 16980582581) (lf 16980582581))) (node (node (lf 118209782145171) (lf 774704900767768604) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104750433446281242) (lf 7379517370382741323804) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16577716439) (lf 1044923633632083980) (lf 16577716439) (lf 16577716439)) (node (lf 14020102025499227553884) (lf 1044913185855258638) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 86441664234464075638292494) (lf 1080958476085461027) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 9150485867354883948574) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 1125988427864424474) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 7305658335394219212826) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728962057) (lf 3244363) (lf 9076861025044543668262) (lf 1188989886728962057)) (node (lf 8560118009301034123428) (lf 6862891436130552741904) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 9371846809433940754486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 1062977066213671016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837191354318991) (lf 684626312694005776) (lf 129757942218856) (lf 927837191354318991)) (node (lf 4094074931) (lf 8043600154838469885976) (lf 4094074931) (lf 4094074931)) (node (lf 1712209) (lf 9372081016405773746266) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 8560027917512914272268) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7969822190145161576584) (lf 981870486714081308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 7896125283639350624284) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 882794047180668942) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577273406) (lf 127552879132686) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319071) (lf 1144009971319816227) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 8855220874082240544808) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 1157560355171254308) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 108861986488346) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7379454313395251101828) (lf 3490145) (lf 1044946171204288562) (lf 7379454313395251101828)) (node (lf 90673421238059478307602444) (lf 9371720687753653223440) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14631403723) (lf 9372080996614564446262) (lf 14631403723) (lf 14631403723)) (node (lf 68727060930667) (lf 9076428662987640897544) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6493974569610265067656) (lf 927820693310562320) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802102669479) (lf 6346391615862070296604) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 747686057956655112) (lf 16174948553) (lf 16174948553)) (node (lf 1117028512710705334) (lf 7305793435686459179020) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073885339) (lf 927828389891694622) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 6715371534432717832222) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 1157516373765963798) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 7231871356900223533078) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 1116992771199516707) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664488512367419458) (lf 7896107275837910876200) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 106390194915959185433296928) (lf 17248337958) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 891802890870865956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112711552868493) (lf 3441009) (lf 9076689904751377694788) (lf 112711552868493)) (node (lf 12819226791) (lf 9371864802941729341456) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 9372062984415078187066) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 7231871349203642138632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650343447) (lf 783709902542848024) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 9371702679952213475356) (lf 8120639529) (lf 8120639529)) (node (lf 1777877) (lf 1125988426656464904) (lf 1777877) (lf 1777877)) (node (lf 69827243630683) (lf 7231799294908138962958) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 846764701413228684) (lf 963862685005930536) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516157) (lf 8855256897381701435422) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1157515274522755098) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 7453376400973216923670) (lf 3547567) (lf 3547567))) (node (node (lf 96218610196615) (lf 1144026463994478659) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583378350214) (lf 9371765739143089799212) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 876611) (lf 137449758998578) (lf 876611) (lf 876611)) (node (lf 3195187) (lf 8707773020082839044132) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 1204359) (lf 3391797) (lf 9224416962136467374116) (lf 1204359)) (node (lf 127005338427527) (lf 1135020364117164099) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453701) (lf 9372026947921477763116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 909834887673495620) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907479523460) (lf 3211639) (lf 8707908145663846449220) (lf 774704907479523460)) (node (lf 3288719405) (lf 9372080975723843518480) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 8855401035659521736776) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399170220) (lf 882780298319118344) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1252047977422454807) (lf 900803493190197272) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622839) (lf 6862972507520915324956) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 1157509776025010188) (lf 14832804037) (lf 14832804037)) (node (lf 13946306040904549089338) (lf 693632411296284686) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1302559) (lf 1144006672785104936) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 7600896314765679738910) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 1157532866709061658) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 8707908120375079010326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 7453376409769309945894) (lf 11208417415)) (node (lf 101716168335525) (lf 1144050653250650179) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 8043618184630142189620) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108013067185733798) (lf 13288874054) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 96216999387271) (lf 3416479) (lf 9224434995226674561094) (lf 96216999387271)) (node (lf 16174686381) (lf 6641584554839210524696) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 9150666037728258162766) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980287669) (lf 135249057988616) (lf 16980287669) (lf 16980287669))) (node (node (lf 7896026205551489900690) (lf 810733699330375708) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845856923) (lf 7379535384781250838556) (lf 16845856923) (lf 16845856923)) (node (lf 135804653068487) (lf 17248124940) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980599021) (lf 7453367389375915655182) (lf 16980599021) (lf 16980599021))) (node (node (lf 122606218043535) (lf 810743593928343587) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105505) (lf 9371873817837565493278) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 141298250432548) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 891797393312727066) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92918464454789) (lf 3457357) (lf 909834881834975282) (lf 92918464454789)) (node (lf 12550791341) (lf 6641539514444890226704) (lf 12550791341) (lf 12550791341)) (node (lf 50033081294923) (lf 9371873831031705026614) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 15838576673) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898509) (lf 756683904920084496) (lf 137454792163436) (lf 44531361898509)) (node (lf 103366442524836) (lf 7822320290746845429784) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436448785) (lf 88520082333708) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 91268860657676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738724379) (lf 756691601501478942) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 1157552657113350158) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118423230) (lf 9224480000436622770190) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 319523) (lf 1080962874132037667) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 7600878305864728363048) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587343) (lf 91268122558502) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 9076861018447473901594) (lf 3277083) (lf 3277083)))) (node (node (node (lf 24740957921293) (lf 3228003) (lf 15570108466) (lf 24740957921293)) (node (lf 15906218149) (lf 9371765723749927010320) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710733) (lf 9371864826031473524794) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 7453124191697502322696) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237139) (lf 1080943082922860560) (lf 1237139) (lf 1237139)) (node (lf 1107989974287311014) (lf 7526983236581629083676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14698586259) (lf 891801246032773128) (lf 14698586259) (lf 14698586259)) (node (lf 16712130793) (lf 8707754992490189996044) (lf 16712130793) (lf 16712130793))) (node (node (lf 981871590655615122) (lf 981871586225709086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341855) (lf 6862963501421172195358) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 909815645481811990) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 882787994900512790) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682631073957) (lf 918836583665786938) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 7896134297435675148328) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 107762944606258) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 7453367401470543560740) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 13221568645) (lf 3350935) (lf 882796790993535014) (lf 13221568645)) (node (lf 1035927981128999046) (lf 1080981565829988387) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 1157554859760517188) (lf 1941733) (lf 1941733))) (node (node (lf 918828892453707908) (lf 3375481) (lf 135253084520516) (lf 918828892453707908)) (node (lf 3288703017) (lf 6862891440528599253016) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 9372062992111659581512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279994892218925104) (lf 9127215112) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 100615582834835) (lf 1080947480969109528) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822102) (lf 1157516373094875148) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139654890217658) (lf 7305649321597894688782) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 34636696870927) (lf 837764093187670060) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 8855274911780210950174) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 1044923634571608090) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 135249997512726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 8560199068592405823526) (lf 22541666230281)) (node (lf 101716168335497) (lf 5829855753602429288464) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 9372080995515052818484) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1044946175029739594) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911367) (lf 3539325) (lf 8707908148962381332554) (lf 96217938911367)) (node (lf 32439284441139) (lf 7895963151853741735960) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 9372026969911710318676) (lf 122609439662223) (lf 122609439662223)) (node (lf 138555109834932) (lf 675616913275142156) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1253401) (lf 900805692213190684) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 8043618171436002656284) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 725162012908371982) (lf 5973401685) (lf 5973401685)) (node (lf 16980484285) (lf 7453376396575170412558) (lf 16980484285) (lf 16980484285))) (node (node (lf 8191210140627843104910) (lf 927837185984978990) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 614467) (lf 9150566932148176764958) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 909817295487451172) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 7305793443383040573466) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110512261111941) (lf 3424597) (lf 1107993268392067122) (lf 110512261111941)) (node (lf 1523886) (lf 7895918111459421437968) (lf 1523886) (lf 1523886)) (node (lf 12175256455500821782594) (lf 9298122883533751631926) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 9150634525732254580904) (lf 1108015261510713452) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82209907429036952849072140) (lf 810727102260609040) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 7896125281440327368728) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448525) (lf 725156514947497992) (lf 14027448525) (lf 14027448525)) (node (lf 140204310323415) (lf 891789696731332620) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1270064576834273307) (lf 810734798842003486) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091053) (lf 8855419025868775440412) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 9076491721079005593622) (lf 1056893) (lf 1056893))) (node (node (lf 10773132750418941878306) (lf 900819985864613942) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 125908377182341) (lf 9371765736944066543656) (lf 125908377182341) (lf 125908377182341)) (node (lf 778329) (lf 891803996489564198) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 7305658340891777351716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1206988891270283277) (lf 3178857) (lf 1126029657402867762) (lf 1206988891270283277)) (node (lf 1433647) (lf 7600959357463881646096) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 9371909862027747311674) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845393964) (lf 9076437670186895654920) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5704687641) (lf 702645107102547992) (lf 5704687641) (lf 5704687641)) (node (lf 1107989974220062870) (lf 8855148809891132719132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14363033746) (lf 1157552656710696968) (lf 14363033746) (lf 14363033746)) (node (lf 2056315) (lf 8707773006888699510796) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1144001175226966046) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 6862999530218191224862) (lf 17114325179) (lf 17114325179)) (node (lf 14967070875) (lf 1157554856673509398) (lf 14967070875) (lf 14967070875)) (node (lf 3318163) (lf 1062931982679687190) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1117002666804314179) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 9150548923247225389096) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 141302814277682) (lf 1810593) (lf 1810593)) (node (lf 3375405) (lf 7453376408669798318116) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 882795696314450053) (lf 3473729) (lf 11140481062) (lf 882795696314450053)) (node (lf 57727112241189) (lf 1080983764853276739) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 9150485876150976970798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876133) (lf 1126007669787672644) (lf 1876133) (lf 1876133))) (node (node (lf 43432789811215) (lf 3473785) (lf 8707773038774536716358) (lf 43432789811215)) (node (lf 7583703081) (lf 9371648634557661675544) (lf 7583703081) (lf 7583703081)) (node (lf 8707854107422429315212) (lf 9371927886321861476428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011328954544) (lf 8707745983091911983112) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118207768879239) (lf 711654505380560924) (lf 118207768879239) (lf 118207768879239)) (node (lf 33539064487963) (lf 8855247889082935050268) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415303) (lf 1157532865769537548) (lf 135804250415303) (lf 135804250415303)) (node (lf 139654822838458) (lf 882783596854001678) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 52228882882575) (lf 927836086473351212) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 7600959365160463040542) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 10805788698) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 7305649328194964455450) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188972293469110281) (lf 3490121) (lf 8707908129171172032550) (lf 1188972293469110281)) (node (lf 101716168319113) (lf 7895891089861657165840) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 7896107283534492270646) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 17248632906) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 783713206245908614) (lf 3506559) (lf 9076861044835752968266) (lf 783713206245908614)) (node (lf 1378133375436873762) (lf 7379508360984463310872) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 999913480378728590) (lf 9372062999808240975958) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2023543) (lf 84671790792716) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 954848888547205148) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 9371783744745506291740) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 738678859104550926) (lf 5973385289) (lf 5973385289)) (node (lf 69827243728959) (lf 8560199055398266290190) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270365) (lf 1080959575597277230) (lf 270365) (lf 270365)) (node (lf 1459208065542299714) (lf 9372080983420424912926) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523603999) (lf 1157554857613033508) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 9076680874462378754074) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 13288128562) (lf 110512261243017)) (node (lf 59926403915789) (lf 6715371526736136437776) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416455883) (lf 9150666024534118629430) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 16778535034) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316511015049) (lf 900799095143686160) (lf 97316511015049) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 9372026936926361485336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027432137) (lf 725162012505718792) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371723990) (lf 9395650572) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120407194837147) (lf 900806791724818462) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 9372026939125384740892) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 738678859641421846) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 7453223278585886048278) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 954863182198366262) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404100) (lf 9150422822457658785832) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1056857) (lf 1062940782329954342) (lf 1056857) (lf 1056857)) (node (lf 3178789) (lf 91270471270436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 86321394720901) (lf 3285391) (lf 8560181070686570725444) (lf 86321394720901)) (node (lf 11879702695) (lf 8855337954478412857360) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 9371927876426256826426) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 7231862342004387381256) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 151738242203672) (lf 756688304778575896) (lf 151738242203672) (lf 151738242203672)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 6241820741) (lf 17248092168) (lf 6241820741) (lf 6241820741)) (node (lf 68727732002907) (lf 135249326424076) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 6241361933) (lf 900812289283219496) (lf 6241361933) (lf 6241361933)) (node (lf 12819226783) (lf 7379517371482252951582) (lf 12819226783) (lf 12819226783)) (node (lf 16846119067) (lf 1157560354231730198) (lf 16846119067) (lf 16846119067)) (node (lf 3449251) (lf 8707745990788493377558) (lf 3449251) (lf 3449251))) (node (node (lf 1324087979945549858) (lf 1080976068271767587) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 127007486173319) (lf 9298275998224501112872) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105553) (lf 2105394) (lf 2105553) (lf 2105553)) (node (lf 3522861) (lf 9076689887159191650340) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 13355786375) (lf 3178821) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 89462576903014139050622984) (lf 1135039055815114787) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125765) (lf 9150666020136072118318) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 1044943976006484038) (lf 15638257831) (lf 15638257831))) (node (node (lf 1216014782356914191) (lf 3219847) (lf 8707908146763358076998) (lf 1216014782356914191)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 9372081008709192351820) (lf 43435743043599) (lf 43435743043599)) (node (lf 16711983317) (lf 111059801817096) (lf 16711983317) (lf 16711983317))) (node (node (lf 118208171532423) (lf 774704902311346204) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685107355) (lf 7527091322972686172188) (lf 12685107355) (lf 12685107355)) (node (lf 14967038103) (lf 1157552656979132428) (lf 14967038103) (lf 14967038103)) (node (lf 14020102025499227553852) (lf 1062927584633176078) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 86441664369572614550798350) (lf 1080958476085649452) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 8043699237328807100446) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 1157562553523453978) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 7453232287984164061210) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 135251071254566) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 7379400270195359711248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 7896125297933001785398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 1157554862176436328) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354310790) (lf 702640709056036880) (lf 9224435013918372233320) (lf 927837191354310790)) (node (lf 3557187621) (lf 9371765728147973521432) (lf 3557187621) (lf 3557187621)) (node (lf 7583965263) (lf 9298276037806919712880) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 90169349013516) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878685320454280) (lf 1080949679992365084) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 8043699236229295472668) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 1157532865903755278) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 9224416950041839468558) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319069) (lf 1144009971319988270) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 9150368779262130241576) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 1125990077601628196) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 111061009776666) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793297612932) (lf 3514795) (lf 1062960569982206002) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 7379481334988652527632) (lf 11879686309) (lf 11879686309)) (node (lf 14631420107) (lf 8043681238323460374586) (lf 14631420107) (lf 14631420107)) (node (lf 62129722712141) (lf 5534662808028219293704) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7674638256168252850316) (lf 954842291477176336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 6641539521041959993372) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027399313) (lf 88519813251080) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 8560172032700990390284) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 927828389891956766) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309023) (lf 6862945487022662680606) (lf 4228309023) (lf 4228309023)) (node (lf 67626072629275) (lf 88520752775190) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 7453232285785140805654) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 1116992771199623222) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512367419458) (lf 8043681228427855724584) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827037) (lf 1107976778603741222) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 909817289648783396) (lf 3326245) (lf 3326245)))) (node (node (node (lf 95118293049477) (lf 3457393) (lf 9224263857341322543172) (lf 95118293049477)) (node (lf 11745419407) (lf 8855364976076177129488) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629963) (lf 9372080998813587701818) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 7453232278088559411208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 810731500307120152) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 725157614727577612) (lf 14832804037) (lf 14832804037)) (node (lf 69827243630651) (lf 7453160223793056235534) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 990879889489084556) (lf 1080956277062172707) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516153) (lf 9297978755151535980574) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 747686059164614682) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 108861718052886) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 963883575726948419) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177416278150) (lf 8043618180232095678508) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 876579) (lf 891820483057057825) (lf 876579) (lf 876579)) (node (lf 3227955) (lf 111061680865316) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p36610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6462d8c5918ba1d2c2f683a707361dbc5e782fd052e478c372889111261dd43bb88a510fa1a3c2ea84cd0e4a299c19e807d2389478e3aa875918b617cc1d383a10a6614e429e854118a2312461e8abf09ca04fc8e4804d001147868ee8a67005e477e09f8abea3bb17dc1d383a500fa038a411c3b5104a450c0ea476f8eb61d5c34084610d0609448ec875513c627943ac82130d561ab430284f50a060ae40eb87730c3e36ec0e787d70fba1d7c3b787e110460eec0fb8dcc8ee736cc7058773039d476e3ee87df90a6208a3b9c7df0ee60eea8ecc7550eb2316c3ad8c590eae17dc2f986290c5a18ac5e78c3d0c1e1a0c34086ab23b20ef421c51d98eb21d5c1d283a10c0a1ab431281d70479475e0eb82c6a3ab013c00451d3988e16d45c051d1876e473e300881f239b227443151cb8c261a0a8e4c5f3074e0e8409d801b027d471e2f683a7073606128e2c1851649470e1cd83931c760ca2228c3af08a147060d18166a37f17dc2f980130016110a8dec7e10f0322743c051bb800a17b41d3839b02ce01dc0c251538eae1d5438685771c751fa63f4915307c546e616781f8a36f148c20151b58052100a8d9c0e9001146c63ad87570d0121463aa85c70bf5143e29985b10ea21ae41b3838910221dfc428850ea35f0a8c0eb823a960746bc199832f160546be57f833b16690d76299875105ea0d7435e83890dc6463c40a51a389ae468a8d6c5e5097130d635e86b9164a30d40a38c54a3570e4c2f281ae82b3056400451a9837e06028d3c349037e056c0c051a5837e0d0c1b483a8a3470ef421d519589a216ec8cf91950bf6115c2a583d8a343345468b83a88d331d6c34c519f8b22164c1ec519d88ae12ca8cdc8130711465626891950bf52dae8cd8099012e2daa8cdcb97012a304a8ccc23b048a465e30f8210a307460c1c45195883e12ca8c9c3eb001146463be8860a27307ec17247ada2721eb28c7c7771125463645387f0a31706fc2d0808503052136453884c90bb1dec42e85dca313178425948498b1619ac12e84710fea217c424518785e21afc8c2c3890e7e460e40888b1916622c28c0c7c322ff227c3d64807914e201a6e0c243005611023e2c8890f89342e30583d69a13342c68483a89b7f36fc6e083a8a2fb07048b885f3075145ee32386aaa2f3181c3025177868e0a8c1d451758a96135c1de8442a2e706f40e08a98a2e3070409e41a9837a0db40d4516f91121e4a39fc74d0e7d45b61c4887f1102205a8b5c8a710f545a621083faa2cf099404351658c2e18128b1c8b310a1212e43c88b3109521d644e8874a2c344dc0fa515f90ca18025ebc7e50f6321dc3d84bd581ce06b25e8c5f70bda006c004800f0e07002c24c46fd874a0e6c00a801304d91be62fb83a7074a01f406f46f18eae1d5437886f90dfe1c0c65e46f78eb61d645eb8bd10c562f52378c7570eaa1bc463b86f718fd1bc637e86f118e94576429882ca2b7006405c5159a23a1f828abc7650f89453e3ad8759229d1dce3b98824a2ab1dcc3f451538ee620ba8a4c18902a2028c3e18791913e1e42894c523005204b2400c3ad093e45220fcc1c7225207e23b5c8010ed61da63b48000a2a3003c00447638ec620a262bc75b0eb218bc3188c56a29f18bc3188cb2a29b00648a5c0e70011452632b910a907b222441e4e3b8eae1d5471d870ca28f0eec8a2c81f0ebe1d763ae8000a243071c89051438ee61f7a881c75b0eae440a8a0c01308fa0f6289ec75b0eae44f2878c00121e207523d1c89d0f45053e0b8814ea27f006c004513d84ce1a0a89dc285049d44de30087e3113e2192898c2d11ca9440e23d86809c7707bc0e387570eaa0e841c985730e1e0c54881860522560b9c6fb913121f644ec89b913d1c760ebc88a513da25e0ebc71b513b85a2448a89bc1c7225244da89cc89f0ff944de0e38e370cae393430986071b76390c89ac21703ed44c686a8e372262195c899c60f1c9944c672a912f838e0b4488ac601222a0ada896c013001144ae3ac875507420e4c36b86d90a4a0b92881c7570eaa1c3c2b99102a2531f8c3b1c7630ffa0ada893c6030eb61d642fb85f30c3a10ec329512582e203e2159c2b30ffa1d8c3f181f6a2470b3c6bb512185a20ada434c8690c01447e3fd911d913a1f5a88cc2c70d59440e30183150aae1d6c3ab8d991c6e446423091031c9a1a0c128826b1a4e05c40a780750f821e2644e8788a2370ebc32b8766a233180c2ab875b0eae1a0472691038cae0ebc30187590eae1aac27a85032206384a88bc601056a4456434911390ee20023b2c8890ec9444606a80190175443e30d8e54a21b1af4655510ba1ba115241fc853107d442601280088ecf114c41e8767220f1d9400050dda1ba20f2882d0df1075440e2318453077620e641c9101913a207a87fc7590eaa148436b50fd875e180287dc5f3074e0e8407380290a461004094800921f3013409f50f783f2439687287e2a1eb1804435876d8ede1db400050f3800243c63eb889d0eb943be12b846721db05c403a50eb80320022874c3e521cf20a4872c7630ec31d8400050e38c020f94870c86521bf227c41450dd8ece219c30050db8a4613ca86cc89f0fc5435e2058e12a1ab0eb41d78e1ca1a7071c0fc42b183920ac2868c1c90565433e26482970c5e1a32866c3e70871) (ReplayFast.packedGroup 6 0x19424f1cce919ca102c67748358dca106c44b888110691dce00880088edf20cc44a887c8d6b0e941d0823d048614e600690ea833308e40f440ab8eaa1d6c62c875918b602ac61e862b0a7a13243b7875718ba1d2c2f985ed074e0e840cc86090d5a14e45fe82930cce0cec347887b10fa1dd43bb88a511261c94372858f0b02162c17f8b2518aa310455f91a723e114e60cc86090eb21d5c3ad80ab0d5a194c1d0839b23ad06660cc84f50eaa1d6c62c875918b602ac61e862b0a7a1dbc4f1875718ba27942fb85ed1c7e199c3328bfd188214e424c806500fa02145338b2523c60bf417c8bcf184a075c3b945398a0606663aa875b18b21d6462d80ab187a18ac3b7875718ba066423886fd17fa47743338e3e88e318541eb41998eaa31248ee85ed0bee1dbc3aa875718ba1d6c62c80ab187a0664620849900ca1d6462d862b07420e6c71f866717fa01f40428a67164a14e417e82f9179e475c61241998cca0ecc70740ab8eb21d5c2fb85f3033200b462380ab08e247ec22144718eb21d5c1d0839b0c2a1ad41ec8015058d02ae2fb8199005a17cc05584410c52449c1d887550eb631646238c41098a1d5c62e86650b161d2c8f0806508e2210c42387750ef221ec455868f070a1c92055d127078a0ec43b787550eb631643ab8c5d188e31043328ccb098a162c0cc802d0eb2316c3a583a5074210846288e3f0c5a2f3c12282430c4a08448f0806508e2477c421877510ae177405591d384ca022a055c7550bee0e9c1d280e1015a02ac8e951e18eaa311c6208199005a17dc1d383a501c647a45335127833200b42f985f7087631443aa875b18b21d5c62e8c47188219943b783a7074204fc55f81311ade039c291812898a31d543ad8c590eae31746238c410cca0664016876f0bca0e9c1d283a107360e4c012802907de06c48be8d6f18a22e0407f8abe988f0664016875b0eb217dc2f98c4723c20ef4221912723db182432551e18eaa1d6c62c8c47179e0664016875718ba17cc1d383a123da199c8f08bfca3db1d543ac8c5b0eb631646238bcf0c5a1dbc71f91dd8c1247b2623c199005a1dbc3aa85f70be617b41d383a507420e6c62391dd0c52110c2208243077a0f040158c49027e2afc0768131164a35bc0c091ef81ca00228f6c7590eae1aaa8eec76f188e38fc31ec63f0c7a1812623c199005a1dbc3aa875b18b21d5c62e85f70be617b433391fd17fa47745338c470932110c03280850c522c948f191df833200b43aa875918b617cc1d383a10a82477a8f1c7570eaa317419e858f0eb63164266829903761d6462d874b074e478a29cc7570eaa317419e858f0eb63164266829903761d6462d874b074e14e48f1c6e51122224c3ba87770f9a1e6c42c8179019e17740a08191012646ac5c04c478eaa1d6c62c875718ba199c5fe8199005a17cc2f683a707420e6c1de8c49027e2afc07691e283331dbc3aa875918b61d6c62c875718ba17dc2f983a50742311c314862d179e06646798443048a199c332861917fa31040eb83bd0d6906663aa875b18b21d6462d8c470c5a2f3c3ab8c5d0e9647cc02b8055157e299c0dc84cd0332310433291e900ca034c3cf877b11061a2a8f4c7550eb631643ab8c5d0cca1dbc691806923dd06663aa875b18b21d6462d8c470c5a2f3c02a8a6700ae2afc8fb91f30ede17dc2f6819909320ef41df91e923da2ff403391efa38e2c928f6c7550eb631643ac8c5b0c5a2f3c3b78757074a0e6c13681d70d6947a63ab875518ba1d643b7875b18b20e941cd8d230cce1ad45fe81d704d906663aa875b18b213343ac8c5b0a8206e43ab8c5d00ca034c3cc879b0f3a1dd43bb87790f9a1fc43dd881710b604cc0cc8b25010a2ff4333833b04b5066607d87570eaa31743a585e5074e0e4c2c7833d0bba05e41c48199028206b45c04c478ede1d543ac8c5b0eb631643ab8c5d0bee17cc2f683a70742311c333866517fa31048fe91f523de1264032807d010a299c59281bb0532163c19e91e90f321dd43e6817923da14cc2a08c51157e13948f8d1f117a204ea8fec7550eb2316c2f983a707420bfc8fb91dea3eb1d643ab91f519de47ee30486aaa3eb1d543ac8c5b189214e43ab8c5d0e961b9444b87790fda224c3bb879b0eb6316462386651882199c5fe876f0bee17b41d2839b23e647a424c826d077e072c11186b503ae2f3a8f4c06500fa299c0dd91e8988f1dbc3aa875918b61d6c62c874b19e638fc216843723e6311c43e8777112647dc8fa8c490a721b928fac7550eb2316c3b78cf323ee38fc21684371c1e389420289e509ea47d429983e3077247e68808826a3ef0bf417f8bcf00ae2afa8fac76f19e638fc21684370eaa1d6c62c91f3188e21f43bb88930eb2316c3a586e4988f1dbc3aa875b18b21d2c2fb85ed0bca1a3c26284bf099a31046238a670932035425c51f3852e0a645e7805514cd47c62f983a7074204fa8f7c76f0eaa1d6c62c875718ba0ef4620866519e610dc71f51ed82821dbc3aa875918b61d6c62c875718ba1d2c2fb85ed074e0e6c0c08b250dca47640b888930cce19943bb8bfd18821e6c24c807d14ce47ae14c91e9899a034a3b7c60f0edd479e14c84cd0d1d479619c8724a3c72c940428184a3b30cf42c786e50e4a22448e2c8a711491dbe3ad87570d021a0c8ec865b0eaa)) (q (ReplayFast.packedGroup 6 0x1d6466082ff0a8206e4032874b016202cc5da8c2106c60a2c6f080cf019a174409881a10fa61dfc44786e49bc31d543ac875b19820bfc2a0874b0f361ddc44986e499ab1d543ad8dc115ae2a141108cd50bee46b411087550eb62a146548dd9184202646a64dd9874a0e4c0fe828499ab001c001875b0eaa1d642f283a7074a0e841c98029004a00ac0d8824304762ed430e860d1bc2192465a919301fe32a404b8d3084431d543ad8a85000e000c6e08ad7037201945fa802f052a38fc60182210eee1e6c06980cd0982024c65491931bb1088614a802f0eaa1d643ad8cc105fe15040dc874b0bee17cc3dd87eb112604cc07d8cd5088218a411086e303de1adc6f94cd5800e000c3ad87550bca0e9c1c99193004a32a466a81b1012e2ed271fc7550eb62a145fa82951b822b5c017875919820bfc2a081b900ca17941d383a10726006400d801f003a06c45da8e3f01a61e6c3bb87bb0266394607e82e5015538fe3aa875b0bee179426084b9195137ee3dd88950f3537ce3ad87550be617941d083930a560bb465a8101015537be2af8cba9bc31d6c3aa85f7074e0e941fa801f07de32a40708c8d150a00c404b8cd49bb31d543ad85f7074a0e9c0708a850be6179426084cb098e32a46468091096611f421d4dc1a39235bc0738db70011202645988089b6f17cc1d383a1001604fa6b7c3a7074217cc09d4c678c5e319a64bc0230011309608c917093c730944f18e05081e382a5f1c75b0eaa2f8c3158c9697c71d6c3aa8be319190c76316831c99e733a442a479d8bba1eec44a88588ef31de43ce419f8fa6067a674c8b30fa5221e3fe889f110d339618d9114999707140e48da6993b185c3564c9b8eb21d541d0839305ca0b9c31085290dad0ace0e382b298570e941cd808904d930964f1841318492d063ad87570eaa2d046158cc2839f0eac0e791db077127ee6f98e5107420e4c4fd4c978c622fd2640c61703d52f965fd862b17c92f8e3168be298cf00cc6774c5b8eae1d543ac8cc50eb6330c2fb85f308863244315803119dd31663ac87570eaa331435e8cb888131d5c3aa85e507260e9c0d88bb70eb233143a585f70be610e46a38e0b1c4235b4648819708121774372918f10b130ae3348c0896831d6c3aa8b40984b10347104c038eb61d64329875519822b5c5fa8c8d0c622f9601a8cee974337ec8918de0968319943358c0684bb1d6c3ac85f70be60e941d0823b0876187c32440918122182412e8ad387360e8453ec2c70fe527f61d0839b07260ba40fd80e5101b0ca412747a187420e6c163477d886e0f5232ec75b0eb2187c119864a82b71d545e7875b19361d5c64f839b074a09741368c030cce36dc1d0815b1be517363be87a0863b00bc67740918eb21d5464e875b193602445f2862d1bde09746d983a10736056e163831c812309743ac8755193a1d6c64d8091074a0e84122823d003a056c640862b1b660e6c1638def063b0afc615415b979e0e6c1d2825d04da002c3aa800900ca00b43ac8c9d0eae327c3ad8c9b0e9617b41d383a10726015402b8a7d01122b4c0dd8299099a034c2a082ff0f2e1e6c3bf8777101a1eec44981330dc203ec35b8181028205640ad82c705d2319c64b8c2b01560ccc15786fb0639024612e8bcf0eaa1d6464e8757193e1d6c64d83a50742300c3338e3f0c5618b46408be5048a01540278a7d01222d0404591c684bb2f3c3aa8759193a1d5c64f875b19361974008825d17ca18b42e68c0303d2199c3068e3e8b9b099432e43dd87ba4384300425d8cba01940e587550eb232743ab8c9f0eb6326c3a585cd19021324315825d1806075c0ed87f38eb21d5c356425d8526199c19d825d0d1e45ac3f845cd8eaa173402a89fd14f91fbe01080e08b9b197400887550be60e9c1d089fd14fa17345a0808f03ae316461545cd8bee0e941d380e10126197403281cb179e1d543ab8c9f0eb6326c3a585f30bda0e841cd807b18060a4c333833b199633cc12e87ef0fe61dfc3bc87d3115604fc0c0872515a604c40a085cd1ade06740d18ba093fb030432e801123a519763ac8755193a1d6c64d85f30bda0e9c1d0839b0cba18ac3168c8117ca27f40eb8c2b030a309262cc13f01d62b4a62ac5f70be60e941d080431b813146015824293fb1d543ac8c9d0eb6326c32e862b190218b45f28b2514fa2f3c3ab8c9f0bda0e9c1cd8c030cce348c03389fc964b17dc1d383a500aa038a4fec1851681197632e875503961d6464e875b0bda0e9c1cd8185168227f45f2865305fa1d541d385f30742314453e8c55005a2c9262ac75b0eaa326c26682970e96088c3f5877710fa1a32628c75b0eaa326c14b8759193a1d2c2fb83a7074a038c016805304462b4c3f685410ef2225c37249fd8eaa27f4615865d179e1d5c64f875b193617dc1d383a503ae077411c8c0301c6024453e4c498c1a1d6c3ac861f0456192a623c7590eae310615c86ac93f727ec6ec49fd8eb21d5c15c865d0c1a1ab24fdc2e705a202aa32ec617179e1d543ad8c9b0eae327c71f865d13f627f43ac86ab09ea140c70591cf077530f64318600984b2d040758ad300ae04fa5fec5330dc92c960178b24979f1d6c3ab860f0d0121fe3bc887e964b04fc5694abf874a0e6c00481e114cf002c136409182de094433380670122348a329c6530c06) (q (ReplayFast.packedGroup 6 0x1d5c661833d0b1e06dc2f685e501660ec41de809100d2131c0bc8d0f08da050471d84451a5a15ec6f740b38c1a31243aa875b0bee0e941d380a501c62a140588775114a1d5c661858f0eb21d2c2f985ed0876187432580b300ce01a4603815b03ae1264616865b23c902ce2f983a70742340c014813f01ce148c64d812881631d5c3aa875b19860cf40db80a50eb233043a585f70be60e9c1d287b9112202c461680b315ae150417f8133005a03b40718caf150a00bc0188bf5191a03240e581d7180e019c08680c70885043614883b1077a0244263884881931d2c1d283a1048a031e31486e4816717cc1d383a10276224405287550eb21d6c660874b0bee0e9c1d280c9196a14cc0598a8501c60674028805317ea194c17e8d1f0dc605c406340b38eaa1d643ad8cc1019232d405982fd021a2fd2059c7550eb6032465a87550eb61d2c4488759198214cc2f983a7074204fc08780b30dc9043e8e487550eb21d6c66085330e96002408786e0821b0e9c1d085f3027e47243aa87590eb6330429988570eae330c2c781b70e96015c0258c8d099617742d88bb5021a0022064c7550eb6204c3ab8cc3067a06dc3ac8cc10e9604540888119022e2ed405582f506be0e243aa875b0faa06dc0528759198217dc2f983a7074a0e8409f80c905f22a1402880df033a194c0498d1f02e2066a17cc75b0eaa0a545fa828780960022064c75b0eaa014c02b8a85052a2fd2058c8130faa1d5c3aa875b19860cf40db80a50eb233043a585f7074e0e9417c80eb15ae02c42e785330a7a32d46468d6f022a04645da80ab06be0e240d0809301be2a14064875b0eaa17cc1d08381052a03145fa81a100ae2ed408a917081931d543ad8759198202c429e8c8d0a6632d42e780eb15ae0be440987d50eae330c19e81b7014a1d2c681811502322ed4055835f0712068414a80c917ea015c668419d80a2014c5f140c790ae1f543ab87550eb6330c2c781b7014a1d64660874b0bee0e9c1d286bd0156044c5da85b10bba067404980c701be2a12087c7550eb21d6c0878cc081631d543ac875b19820be43a588910dc21b940758ad70be60e9c1d0813f027602cc058810f8222043c65a86bd015502ce026804b17c502c68e48008814b1d543ad80b1185a02cc0528dc115ae03ac5ab91b30bda0e9c1cd8180816302c405983a107360b1c30b826503d1047629082e8816302c41d0839b058e312430b822903ae04740aac7590eae140c355411d8eae1d543ad8cc3180e0cec0598155176a02c405287591982370456b82ff0a8206e43a585f70be60e841c98443191a278c31283ff080217440fd8c2106c60a1c1c488150eee224c37086b705d2047400445d18eae1d543ad8cc3067605545da80b1014a1d646608dc115ae0bfc2a081b90e9602ac10880fd06be1744542829100621dfe1c48133102a1c4644a87ba8ba317dc1d383a5015a0382059c3a507420e6c008800b016609143048a7c8167004c0058dc10eb61d642fb85f3016505560528dc1074a0e841cd839302aa1744174811b0012004400582c70fe618248df82451805174605880a50eaa1d6c6e085f70be6188c2e88009225a004400590ff0876323460189e30c1209722e8c3930bca0e9c0aa80b105c61dfa0aac0ab014a1d543ad8dc115ae17b41d383a1073617440048011058e30b40aa818101d62d5a0abc815071105563ad8755014a1744004839b074200441638c2d1b822b5c3ab8cc301d62d5c03f808102aa055c048868718f632ec3888b410df60abc837477f81d206b22e8c0e90bca0e9c1c98bd482a717b41d3839b02a606022dac32918f5067e18d8c7a816302c40cf80a5229502c60cf80a50eaa1d6c6e08ad71ae6002405882218eb61d643ab875507420e4c30b82e50d5602ac08084e5196902c66e087550eb602c4052819f00121e84110875919821d5c2f683a7074a0e841cd83930d5e1ab43018609047a016427380e909ca44ac06a870d03020ca465a82e51a6a30d46a842218eae1d642fb85f3074a0e8411d8c030d5e1ab430483c30885067e3ad8dc10eb217dc2f983a5074200440058013047602ce60191bf087618748f640b19ae61d543ad8dc115ae17941d383a10726024c0d88e51176902963aa875b1b822b5c05880b3004235cc3aa875b0162370456b80b3014a2ed4011802107420e4c72840b38eaa1d643ad8cc10bee17941d383a507420e4c070801b003a010401f81b117c6194c5da8e511ad902c63aa875b074a0e4c5428221016200b400c801b003e00740218c8d099602cc314819f050a30820cfc7550eb617941c983a703622ed43ac8cc11b822b5c17f8541037201943a5828b012a034c698879b1be61ddc35b88930dc502ce3aa875b150a08840588043191a132c00e802d074a0e8411e81cb0eaa1d6c6e08ad7037201943ab8cc304ca301c19d829104b2034c3f888a70f3102c63aa875b150a370456b80b1191a00c467b40b184421d543ad8a850eb233046e08ad705fe15040dc874b0bda0e9c1d0839b18aa18a466a8093004602c465484c10ba230840578bb50b6a02cc1c08291180e46bc61680eb0dca2d5c44781810efe05040cf40b38eaa1d6c6e08ad70372019405945d18eaa1d6c6e08ad70372019414580b39bc2033a058ccd50126088462a86290eaa1d6c6e08ad7150a) (ReplayFast.packedGroup 6 0x11b424c41558c2a0552262c7570eaa31642628cb88eeb17dc2f985b188060ff430e844281671af405880b3236607843f944c5820235da059c6bd15a502c61cd839301660ca471d80b1098a1dea058ce3b0dde02c43af84c58c4a3772058c0a5012213142f6839b074e060c3ad87590eae1d543a58687168216c46918b5916b62c14058858b0e3a0a4c52188a50eea21ec347862d0c562bf45928b3a8f430e6c1c983288ef717dc2f6875f08da12643bbc6150c091d7e35e8604822f045c5aa8b3702922bd20cfc3c10011045e08b8b95028a31da059c115016617b41cd83a7030602943ac87570eaa17dc1d28393049a093c35e86ad0c0a188431282850b9e1e84133849513f60244332819f16b632f40a38c7e8d7b0e941cd81cf8c2e056e307826c822b1d5c3aa870e816717dc2f685e50af60934127811502b61854059415b8bda17942bd824d049e045422b846104a20e6c1d38183014a1d643ab87550e9617dc2f983a507421ab435581550c0a0ae427a84e309ce1264312861d07fa002432d8267047a1014221804d02b6073c5ac8b5b168a2bf454b8333097e0a5c31681b91b22391418c8220839f1af429981711afa36046c381c5042e073a35ec3a507420e6c1c98d171a120eac0e288228a67347c0b88d9082b71d643ab87550e9631fc63e8b3718de056c5ec853305fa476208ac3a50726045422d8617095618142e8c6250509173e255845e8b6b039c86d45b19b2a05c4691446d8eb61d5c17cc60f0d05088631682fd033b45b4347415b814a1d643aa8c7d0c5a2f6208bc14702862eca08ac3a507362f3c13640c78162290c0368a5c816301a40358b04814b1d6c3aa85ed074e0e6c05280b1030a2d5a058c0a50eaa1d6c2fb83a7074a0e841cd8393016203ec06380e322fa2a1456b819d012201a40988cd082231a1c5a08d22819346c413640c781921d543ad80a50bee17b40638caf0222056c2818490822306dc3ab87550eb6330c2c7833d018e32bc088811702f2045456b80eb185a02c407d80a50bee0e9c1d2839b00d201b45428c0701be006417c826d001a075c004822104fe083419dc10d04110be62308bce822f1f443bd88ad0f9a1dd444887550eb6031c657811515ae1d5c661858f067a1d64660854105fe03ac61680c9014a2894511874b0bee17b41d283a107360e4c37287210e4a196c32a8601092a218c048875f1682207c13681d717ea2f8c31883b9022e140c8d04117814a03243ad8755018e32bc08885ed0bee196c24a8091033e0e6c1d28b4104da00340748116833f36342338d06822302c407d875b0eaa17cc2f283a707420e4c0a081ad176a05140888cba818f1d543ad80b101f617cc1d383a1018d0326064875b0eaa067c2ba8cba833f155c22e819d816203ec052875b0eaa17dc2f985ed074e0e841cd813b15ae03ac0768c2d195e0b1c30b913d0337140c24c410d87420e4c172862305d1032605880fb0eb61d5c3aa85e5074e0e4c0d68bb5019232ec0a2810d0e1a367a086c7570eaa1d6c661839b07261bbc37d85b4819302c407d87550eb617cc1d383a1021a1d543ad80c901da32ba08ac0b101f635ba088c0c9021b04ec56b40c98eaa1d6c1c985e5016203ec1d381ad176a03fc2718cb4818f04ec0768ad68167183c24c40b18eae1d543ad8cc3067a163c3a580b10eea22940868111014a1d6c3aa85f70bda12640598d03022a2f4406380c9195e0ef46464115814a039c68140b3822a1d543ad80a507360e94059826d180e17dc08883a700ce095c5428d5901be038c5e8824b049a039413f91c31b4504563aa875b01621dd4452875719860cf42c7874b0e49044605980a50eb61d541d2839b01222f3c1368c07168201b469140b38eb61d543ab8cc3067a02c43ba88a50b1e1d2c059810d8cb61c92059c10d01661d543ad80a50bee17cc2f683a70742045424c83bd195e03b456b813b02222f4208bc75b0eaa01a454280410011045605980b10eea045445287cd0eae1d543ad8cc3067a163c3a58721022e1bbc3ab87550eb6330c19e858f036e02941cd839302f20504194819f1a25045e3ab87550eb6330c048833d01621dd4452858f0e961c9408680b3001a05c40348467150a010400481170233139c22e41179b1a03946b44115801a1d543ad8caf0eb61d540768114821f18641eb410d816600343aa875b021e043461680eb022b2b5c8e4800902230e9c1d085f301ce04ea087c0b3001a02943ad87550eb233045f186531ada347c00d817123de3642086c0b3001a072c0588775114a1fc43ab87550eb6330c19e858f014a1d2c2fb85f30bda0e9c1d0839b0726075c603810d00321c8439286ef0cb62d040ad84950012092c126832901ca058c09d845f015a016a086c7570eaa1d6c661833d014a17dc1d383a501be2a14033829104b102ce3ad875501621dd40638caf0bee0e941d380a501c62a14452875719860cf42c7874b0be60e84392813f15ae03ac616810d0166110c1de809100d22d0466881d7005e2fd2086c7550eb60e9c1d085f3027e2b5c0758c2d0bee0e9405280e3150a323460180c903ae019c60340c78eb61d542f983a7074203b406340c98eaa1d6c2fb83a5074e02940718a850be60e846688031018f04fc56b40b398921d543ad85f7074a0e9c05280e3150a02c43ba88430f9a)))) (q (q (ReplayFast.packedGroup 6 0xbfc2a086e51126226444a885f0f3621f43df813301f602c4592864b0c3614ac176813c816306dc0168629014a1d5c3aa874b074a0e6c5438059053213348f382390162034a143c3a702aa17cc1d08286844705543ab8755074e17cc1d0822315b20a1e8a5813a84470194048802d00f618a43ab87550eb23314052874b03720bfc2a086e5112622543cd822323d62a1a111c7570eaa1d64662854105fe024401681b900f618a43a586e51132217c3df813301f60604216806d0eb60e9c2f985e50726035402a81b10c962edc30d80ff0a5632e20c0c39b074201ec048875b0eb2194c11c806d0eae44620aac091005a01ec314806d0eae1d543ac8cc5014a1d6c3a583a70bda0e6c002800b0fe606145ad81b702aa324432984c90a7a012c0238ad9150e0bfc14c86e5112622543cd887d01a6479c033865b157e30220aac7570eaa0e6c2f683a7001606145ad81b7001a00b403d86290eb23314052874b074a01340248ad9150e0bfc2a08299099a1b9444988950f3621f406991e70163019c32d826d1811024603d80910c3a02c2088c4e5001102c60368604812302442f985f702aa10ea048c7570eaa1d641d383a10be604fc56c807b00da1d6c2f283a50726194c324861b0c3a187c356823b03ba0b9c62e914b0a56131203dc7570eaa1d6466280a5074e17cc2f683a1073602440c0818500f602c409f8ad9022232443158cef006204c45438d6d00ee47ba088c5f3016217dc0aa8442816301ec1cd85ed074e02440c28181001646ca03dc3a70eae1d543ac8cc5014a17941d0839323922b6403d801d003600640d88bb7016232443158d6d01fa0b9462e40b180f6007c088407b8eaa1d5c8e48ad90eb2331405283a70bee17cc1d2807b192231542208bfb004a0c740708a8681231d5c3aa8759198a02941d385f7074a02448e48ad9044601ec0588c9101c63154543831d17f5088e3ab87550eb2331404891c915b2001c5ad80a5074e17941c9801f003600640d88bb7022232443158d6d1a8e03b407f8189196232e46c8817789c6059a088c5f70be6055421c40b18eaa1d5c04891c915b2000c5ad83a70bee17cc1d280b100f632442208111004a0384044407b8eaa1d5c8e48ad901620ec43ac8cc505fe02943a583a70bee0e94315807b006204c454387ef1ad902c63ab8755074e17dc2f983a50886316c6488a8713c6009407040918eaa1d5c0588c2f0eb2331405283a70bee17cc1d283a102aa024409f844315b232443158cef006a04c45fd8d6d048a039c0ee8008812305543aa8757016230bc3ac8cc5014a17dc2f981770c5618b46488bfb0872013c02a809107420e6c8eb808682ef1d5c3aa8759198a0a1c2a082ff005a2d6c0db874b074e17941c986e501da2264658885f0f7e04cc07d81770016002407484e7035a364465e8145176d05de11187570eaa1d6466282870a820bfc0168b5b036e1d2c372889910be1efc09980fb02aa382c0588c2f0bee17cc1d0839b012214cc68f84391c4203a40bb8c91080e102435a8229058d088e3ab87550eb2331414382ff0a821d2c372889711021fb401680b1185e02941d0839b17f60a5c11181cb058d0bf60058008850f00b40aa87570eaa2d6c0db8759198a02943a583a70bee17cc1d08ad902760a1c21c805300ae02445438bfb00ca0a64266862d05fa034c3cf852310be32e444c8bfc850f0e9c1d085f30eaa1d5c56c813b016230bc3ac8cc5014a1d2c64884c90c5614f4073828717f60a5c17e86e51126225443e868f0cb62afc5a08bd1193d0a1e3aa8757050e2b62088c7570eaa0ef40768cb0816301b4623407b899218ac29e883480db1d5c3aa8759074e17cc1d083930c06185c304806d0f9a1dec3548c2f0222302403d8b5b0162002407384e502761b5c56c82e9027902c63ab8755239203ac56c407b8f9a1d5c3aa83a70bda0e6c03d808503022a1c0748009016207362ba845c82231d543ab877b0d5230bc30b860900da1f3430a8759198a0e9c2fb85f30bda0e941d0839b08da07340c080e90012007c00e8439047a0442236c7570eaa1d6466285f70be60e941d08245088604465fd8be30221073603686170c121f3412880870eae1d545ad877b0d5230bc3ac8cc5014a11b4648862b1b6607340758bfb00a22b62236c6170c121d5c3aa8759198a029402a877b17f61aa43168c2f022307346d9406d8c2a1d5c3aa83a70bda0e6c35e846d030a302464f811100da2d6a3e6c7570eaa1d6466280a5074a0e848df8db70016324456c824517c91dee1cd83a10c2e1d5c3ac87cc827b131462e40c78c1202ce30d860481631d5c3aa8759198a02941d385f70bca0e941d08393016202cc00e801b003208f425981b117f632b45db862d012e351a059c0a50eae1d542fb85f3074a0e84122844117f6319c64840b18eae1d543ac8cc5014a0e9c2f983a5074200ac014801f047a04f45fd831d15b1024605980b10eaa17dc2f683a7074a0e6c0c2877b01ca1f440488111018e037c07181a300121d5406380450fa7148c09247d18fa211b2088c75b0eae044404847d18eb21d5c1d0839b00120f2c00a87cd858e1aba3bdc39b0bda0e9c0c2877a8f77003c21183d48ef702cc058875b0eae17941d3839301d2055423680910d0e2d046918e0f08ca38cc2ba81670b9e06c2236c5f70bda) (ReplayFast.packedGroup 6 0x2f9437b4b59874a0e8411e8243150b003489f49fb8bee17cc21c8441112f003c89f4835906a38a243ecb59176a2efc3158bb88eeb1d643ba875913f6453c44b4835893e38da048cd4d0eaa1d5c542870d012218941d385f7074a09fc011824b17d200242b9883510fa02ec006826501c52fa6048802304fe2a143aa87570e1e0c9c38683a70bca0e4c2b980e7106a06b405f42b783920ada5eec89f10522d5e1d683e0950b024431186250bee17941d0839b0726353413f802317ba092c127800906522a1417481a3114a02dc5ab84b0950b008c00486230c4a17cc2f28209150a07642958b5510f92b660928ad9016d2f76048839b072609fc12780e906511f5e03c826c8eeb27ec644862d17b91ad60ea8601239a1f5a048c7570eaa2fbc04886210c3a17b42f283a107262fc41738d4d004a1ad40048bf909de13cc1e283fd0eea12ac5a2857a8eeb0e4c1d082e717d10f1630183e9078a1dd40068ad297f318841c983a105ce18741f6852317d32afc5f44a7d834629f405c4bf5895635325f8c0910c061d643ab8bf109ce1aaa5f9c5ed0bca03a42bd486390c601045f94bf18c422fc25f9c7570156218c37a8c5297e30e4c1d082e7073639646ee8e551bee0b4407483291b320c6c431409181221d543ab8bef8e1e0c9c71d8ddc97db00540f4487d8c061d6c3ab83a70bee17b42f283a5073612c405d807901c609b400784910d01208e86c88208f2717b42f2857b0eb61d5c7268e370fe6208c3c9481f87ca209c44e881f0776384a048cd4d10fa02425ecc1c922292b666db83a70bee0e9456c4af582e201ba43ec61b0eb21d545ec80e90d6a21f457a86db0a4a2fac5f44b598eb61d645ac4beb9bba37dc1678d7297d32a5c7214af581d217dc2f286d5021a2d540d184b115e92f6630d87590eaa2f6436d810d01ce0e6c1c983291cb2390c6fb8d9906362fa25ecc39b07260ca4127826f0a4a2f625f4c7590d6a21f437b8bb70c5e2f963168c6297b707246724bd99cb237746fb8d991ae60c6c8dc4091812235325a2c02116892f561948bd5049d0246714862707260e8417385f30bca02441378bd901d22f6c2958be387260e841738abf01561d5c72c8ddd1bee0d9462786f503f12f6e1d385f3074200840d1800902462f6c025813e97b71d6c3ac83a70be60e8487c865297b302445eac26f044339646ee8e551bee3664168831b03f102461c983a105ce17dc2f985e5074a0e6c125824f065203a4542852b157e2d5427984b102c2057405e80bf01220064132807d047608845e7ce2906cb39542858d72844302ac3ad87590eae1d2c6278c43181e31346258b79164230fc5e484bf06ca0a340da833d0cca08825e6c26f03f12f2e6218bbd8d76328a5d0c75b0eb232cc35d8c4a93f71d6c4fd4abf957e35745d082d31b912ede052875b0eb2224437a86f718f218c463048918eb61d643ab889093f72fb48a78c86814b1d643aa80a517c627ec3178c8e976b18b43178c1696b704c45554b59983e2ef43188c1496af15d48dd4b558aea13ca542c1a300422a1420b4b4581ca068c0964b418eb21d540528cb70c5a2fc259dc4570d012cde07281a302d92c9635d9114960b14248714afd875a43a257ac3a70bee0e940108125001202e46db8ad9808a038a54bc75b0eb22a5c62b8c390c5a30ea56bcad705a2369c0068ce095af36f40068cfa957f2e8416882d51ac12a5e3ad875917962f343158bc4950f44dc0fb4a85801229f61d385f30742048c022813e94bb312c5e4862d1899290e5f48beb0c562f6a4fdc7590eaa2f8c5fc49e38eb61d6460d8c190c56304a452c021034602fa44bc62b17dd21b64368600912700340044891997e2fcc3188c8a90fb17dc2f984390882219e00c915090c71d5c0558c310de630ca020c7010df60102424c01307a920d62fb85e50c4a12c2411cd2708ce3932409cbff0dea30123f9cd990abe39623f8c86721f91fbe0e391608f273254649866718011d965b58a6e80c7062405180010eca1e4a030c063000601823f6c6a30c091fa61a68184852f1d4c14b862f0d1d1f5615280de8b7b16f43a4443f82da13cc2e281b0887b10f42f8843e8fa30d4439847cd899e46723dfc4d70b2617ea3cfc7530d191df626f80de830b06fc0c2477b867a1c8a35ec00f0c161df229ec61107a914ce2ef85e3092913162a285c109a217ea236c39d071a174220bc021016d10262ee8cf30341101e29b83b3082d0c761cc85ef074e1c2c39842878002455c0a542238a9204ea0c0c02123dd05563f481f6827b0f4c1eb8611092902c613f824e8153188487f40a78c2644f203dc47d011101b642f879e80831d5c3aa8759198a02943a5807b0c5201b48e48ad905fe15043728893112a21f4053803f150e0a64058403f8eb61d641d385f7074a0384020803f0ca5029e09e80650eae1d543ac8cc500da472456c82ff00f618a43a585410dca224c44a887d0f3606e40528093019e2a1c05380a9184632b414684bf0d19033e14c84cd019d04f605287550eae01b40488a8705321d2c3ac8cc523922b6417f807b0c5215043728893112a21f4058c4cd0d1902461d385f7074a038c00c80de80db01ec314806d0eae1d543ac8cc50eb61d2c1d385f30bda17941d0839b07260244016865d02aa06042168223030a2d6c0db828715b2)) (q (ReplayFast.packedGroup 6 0x1bdc5db83c50c5e1d8a4fecb8b18d2025c53449e3807e17dc2f283a507420e4c0748c05097209fc01186f110ca092c106800905d204840ec887c8fe737dc0e48e550dde0eb43ac87550bda17941cd839313a638dc4f1857b065236643f9831b18ee2c9463949e39c6e274c2fb85e5096237dc0e483ad01d2278c6a68835160a0eb46fb81c913f611542ab84f293f70eb486e49e3807e0e841c986f1103e0ba243ec245008e02da432c03f07420e4c13f80230de2083417489fd03462b64004481f84fe22923f1c26d01060022378c27f00460842052c0a522a63962110c327049d029671481ef007e44ac05281ef074a0e4c40f824f04de0a1411087e31c85088637786f10aea088240fc0a5238603a42ba881e821b0eb422f845d09e2126c23083c909ea0f940868e12903f0eb405287ef08be117427884f30936118427a83c90a12207a052ce2903de00fc895887d038e1fbc4e990d50c02219444f882903de0e4c1d082e70bee179425880e9014a278c1f286db1ca9278e2fb85e5096220d47218d4d0fc609bc45249d38cb238da052c39307420b9c2f2875b0eb217cc55f852b1c8613bc0528365186e312c3158c4c8fdf00fc30247e3875a07bc0e386010fde219410b8219113e1f8c8698abf01ce008456b800890fb38ec72c85ed1c7617942bd81ef23860e4c1d082e710c620b68988df68f2b195472647758036475237ec3c108751ad686f87fc876b17cc2f2860d0c0e13cc1da852a87c3439c1f043c390a61e521dac3a5074202445e8823a8677071435a410d8816209c88083b48193142c1f240a58bee17cc1e18438812300fc3ad87590bee17cc328864b0c0e182c5e8843a807f00fc1d08625014a0e9430e8243003e08f4006800901d20e4c048809314b900fe2f285f70122024c01f84b9014a07fc101861f0c0617b41d283a10736092c127810d01d2301400481d9048a003c0058491019104362f285f70122024c01f84b9014a07fc101875b0eb21d5c3aa83a707360e4c8d5833b06521c3460188350eea00244fd810d13c621f437e47758bca17dc0488093007e12e431180e709d22f3c5f3403f8122024c2fb85e5074a0e4c25c8285049e00fc41a8ddd180a470a01fc09101260e4c1d28285049e092c2f285f70972029430183a714a62a0c0748c0521aa38a4887803f03620584279811f00120764569403f81220e4c1d0861b05ce024c1d28285014a084c3ac8755074e17dc5fd86db07ca20b442987e7007e08e407087750dfa1aec4e98a96807f0e4c1d0861b05ce024404983a5050a2fec05282130eb21d54665823b007e1dd437e86bb152f07dc6ee403f814a0244049803f008e0022541c3930122024c1d28a5d850a2ee41274a538122024c1c983a5050a093c12585e50bee12e405283a7074208f41218a5d04ca076406f8ddd238603a4004804314a6278c7214a538eb61d6452986fc94bb02940488093074e17941c981b117e22d62529ce4310fb21f404a8a6f0c5629fa43ecba30c562e5a3bacba7012a2a0a37ecba5012a2a0236dc7590eaa1b6c88680aa8db71ae435f8c44821b0e9c2fb83a501c2002c06f40a5821a187c0528e428677187c72140a5821a188c72a810d0676081c10286250bca17dc048809309721d641d3839b072621f405283c5152e20d435f86bb08b6117c6018c050eea0ca48d584e9049a002437c86fd0db6435c714487d821a0cec10382050c4a17942fb8091012612e4311861f074e17cc1d283a1087211044fd800f01ce04ec02c80df10fa20d4521c47d08b521f62f285f30a561d64714836516822ef452e433b821a189430f85f70be621f422089fb003a039c19d487d874e0244049810d0c4a17942fb84b9078a20d460291ab08b61d6c125887d0df2026404d8a53149a18bc52249fb8c4a187c2fb85f30872110400e9150821b024404983a507260a140864763976e02943ac87570db62ed431686f517c11b6e5ce809714f10f163ad8a43078a18c43168c82878b1d6c3ac8ca70c5e3212086c3c5021a188472a410d9bba04341e2824f0122024c2fb85e5238612e460288351776443c721410d9bba0f14127824b0122024c2fb85e5221e470c07486270972390c36d810d0daa27ec5aa883517ca290a36dcdf71c520eb431391c301d2071c18a87590eaa2efc36d840513f614241f18beb0ec530162ba845e97f730343ac8755183a1aec60d43c5849e0f146ee86b707260e8417387590eb6194c202861d062a470c7148df7075a0b44602850917f60f8a602c0ab01d217942fb8091012612e43ac8b55106a310c35c8c44814f17dc2f680a704ca12621e2c24f180a0f146ee4bf981ce04b21e2c6b707260e8417391c317f2390c6fb80e909de0b4454b83f1078a0022602c6b70c4d300e3ab8755180315cc3864bfd8ae60ca25fdc829113e1ff4890488b90ee222a0eac1c503a91bf630191030df92eee3ad87591776306c3168c1897e30e9c2f28393035e03940d84be78c46187c3ad87590eaa32846528ca31caa390c35d862d188608045f34bef9caa37dc1698d7297972f2c6524be98bee17cc1e0843897cb086410b8cf7150a36ea43ec75910f92efe2f285f70122024c25c861b1c862a5c0f88a43106a026404d845b08be1be40b08a4494871d6c3ac8a429773470c6ee4a5d8eb61d6452e4bb58eb2) (q (ReplayFast.packedGroup 6 0x101a3bdc74f0ef520563a891e490230c248bb480f860644e21ddc3ab07751b963a886e48dc71d443714179836e05e239dc74d0e751cf63a6873c8e731d3439c40cd837603321dcc3ab07710ede1d583b68dc31d44370471f8e9e1c7a0e8c1c503a10f7e1d683de87c70eb41f141d3838a074a069c1bb01a51a3e3a9868e826706e409947218e9e1c82392c74f0e491c763a7871c8e471d3c3914453875e114a227c3af089d11561d784548d171d4c34547f7903a1fda406c85f106d00064078000900b203c40247cb901e1f2a3dac80f0f691ea640787a88f1f203c3c74787901e1e1a3e4c8530f911ece42987b28f4f214c3d3478d90a61e323c2c8530f09200644088468fe7225442747eb912a20ca3f4c8a710851f1e43b87c68f4b21dc3d2478b91121e2a3c1c89f0f051f5644e886e8c0321ac30045dd90c217723e8c85b0bb91f3642c85dc8efb215c2ee477190aa17721c4c81907111d8e40b838880031dc400040d18376034215ac1c905691d2e0e381f683e7071c0f941f5838e07d21f2c3ad07c906860da81a0852f132414b407f80fe1fa23a4c5bb0f9916f63aa85bc8e8f1d5c3e8474583861f523a1c1c30ef901ee009807a84470704111410f802a043a067c1bb019d1d063a991e68e6f00a48db47318a96468a37ec01122cd038e0e180e281bb070c06e40e18386038206fc1c301bd05fe0df817e82fb06fc0be4183837e060a0d8c1bd036106b60de81ac8d2f1d6c34b46958eb61a52349c75b0d251a463ad86908df31d4c867413f838204fa09cc1c1027104ee0e0813a8ddb1d543a446d98eb21bb20d5c1bd035506be0de81ae8d1b1d543a3465d8eaa1d12328c7550e8512ee3aa8740896b1d5c398449d869a462a1e2c389102a22543f543b5871217748c8881a86cb20441c4425d8712207440d4155834602e208ac025080502ae06a808a8123071c89a40798976178c25a404180f2031c0204079808200fc3ab875500f21c3430285570ae61834303860b1996024470e8e251c0a118c88d409180f2010401f86050c1a332c3aa87570e1a15cc2fb85e50962181c2ab91531bba02440738027015638dc6a688011c9902ae1d2839b04fe002412587d70175024603c91530eaa1d5c38685731bba00fc2f285f307420e4c29582e90de20d9203cce290bca17dc03c84b9015601041d0839b07260454602845b0652093c0aa82e903f6039c0484155808202ac08a85e50bee01e425c845b074a312436c839b07263014194824d04da11f40aa8083049e0ed46ec800901ce09721dac041007e1d6c3ac85f70be61944107801d087509761cd8393180a0ca41d68e591bee2fbc1e24155989200fc3ad87590c96197412e411581560e841c9815505d20104304802701ce00240208c49007e1d6c3ac83a507361924325865d04ba04540fd801323621bf20aac03f01560ed40138041041e08cc0aa849d0a1201040558c4919960eb403c8e591a9a274c41a90e2893b0e9c2f983a1027e04a21dac5e500f217cc29583658bca17dc25c868c82ab0e6c1c980e701d22fcc1948e5917de218a03cc0ab008200fc1d0839300461bc417480e7001200fc378827f0df2048403c40ab9c5217dc2f283a507360e4c055815509720a14602880c82ab02ac1cd839302aa15d45ea41559bba071c24e8e5907260e8417380ab075a010401f875b0eb20e6c22e8863065203a41da86490c96101410981550a122d141b246db875a1d8a055c3ad008200fc0558d4d106a39644e986db0a120f9430288290c1a227c665915e8db717dc2f284b107260e8405582e70d1b353441a86db1ca912764168ddc815717dc2f284b1008218a42f985ed07420e4c17387f30af62fcc432852b1c6e395472c839307420b9c6ee882d01561cdc049874b168a1b6c5f18365093a2e84146868d04ea21e43fcc8b30ff11fce1c983a105ce377472c882d1bee274c43183150fe521960108a7d00111fce72a83ad225d1e5686f87d88ec7071c0aa46fd84da092a03cc03f0eb61d641d385f7074a092c20b807901c6011c02486508db300fc3ad87590bee17cc303847b0c92197421d41158bee17cc3ba86fc8083010471440a5862a09441264041814a1d643aa803f0dae14942848757074e17dc2f2839300820454386912b062a0c9c2ab8573035a12c408683ad1ae636646a6883503120f940a88829113e1f0a086c27f004602fa020c0a5007e44ac30287590eaa1b5c28486d905920eb42fb85e51c8639646fb810d016212e46a68041078b07241268c0508b6366433e831b0f2a4452020c1c9075a38dc4e98835222a27ec0208454821b39646fb81c9075a0e6c1c983150652445407489d30aea0432052c7570eaa029460083c51cb11be613f824f07360e4c4328328814b02941e28ddd0bee1794258803f0eae1d5472c8e371bee0724302870d0aae1be46a6880122651be601f83a507420e4c13f80230de202fc05d824b041a0ba408d81db0012011c12246db8db61d643aa8bca8def09ac12643c58dde029401f85f70be617941d2839b072637743f989e30652093c126827f0972117c22d83c50a5613a401386050012078c33e808304d90f160528ddd1c861fcc377839b0726278c194824f04fe09342f285f70972116c37c83a7035e35346fb8d99063627f41b2802701ce04b400481fb17d2) (ReplayFast.packedGroup 6 0x2e560538cb70bee17b41df848e912313a438647e3880a0ee23e1c8690ebf444c868475b8fbe0ee23acc6150c2e029c71b8cb71c9a384c23185f70bda123c3af8e430cae0ebc3ad87590eae36ec0e28c3d223a440442783b709ea224435782b90676074c333863119311d7e3058e130eb61d6432984050c1a36ec0538e37196e393423183b70fbe071432b83af0c0110fe31781d0879f09bc12543c9831205448c0810a874f0eb487a4159803246ca053c7e3014e0e9a054c01d0011029e1e480a90fc605642ab80a7039a126c1e78d731b3245240c4826f02a2092c3e0825104ca44746dd86091c8632840e843c9814e07346018e591b320c6c6fb40a98792024c3f181590aae029c0e6849b079e35cc6cc818901520c540a887c30f22028c137875f049502a602080a9079e32dc01f83a507420e6c1c9824d049e09b4660828503b6330a1e4c7e3074f2fd4020415988ba029e3f180a702b212ac02041598bee17b465b87e308ae03a427883c9093213cc1e783a70bca0e4c0d8843f02ce02040ac83f50081029e020839318060e6c053832904991e863798b94814f1f8c2558d4d1b32300c1e78d7309361e8465b83a50736093c053826f04da36ec23e81c51c260eac03147e398060e6c1c98c0506521f8a053c619014d1f8e65b83a507361f8c30c8a4304da09323f1c03f00820934127845b014e33042018cb7074a0e6c22f824d08b613a43f143cf807e0f3c39b8040879f0f3c2918040879f039c2778d1300120f3c07384f3007e344c00485750bee17cc2f283930c1201042558401035e110c02681249a2700a40204d0f80b218fc02d43dd8d720f72683c02b0801340e132801103d133ee2fb85e504fe12da67bc01d001a08a402f4cef801a33ba628c03f074a0e841ff801f18a133ce6e68e3b1c312fde10b81f4912310143ac8757112218bc3158bf699df08a40f44ce581520102670c21703a233568ac81f48ecf0ebc3b34c3b842630ea668c01f05f9332e0e28cb0998b44041dc4cc385d2083a660c3a5072600940158284997b11841db4cbb90060ada65cc01f080132de01f8cb58c1e1812659c26b049532c68e783b8995f184c3024cad803e0022024c04901c532a68e2877c84e71fe41394ca783a232963ec90d90e95328e135849097bb43943a5483b88a22f7441d478796ae1e1c4174c9b8452326a650c03f042e08741098ddd193633da64fc48308b5326e00e820c992b102c5e74c93a3f22d5a5e7cb57179e209a648c40b23a1054e1d283a1048a08f400e800b01aa02240048153016d323e18386d8991b16442bd4c8b849e116c05a8c82991300541ea4c8785421a52642c02b0421320e1bb81ae80af015c187813e98ff152c2a183fa98fb34f469f85fa98f715dc07484f098f302fc05c8c77853e038a637c30105d131a66b68d6b0751319e2a4813e98c71c848e2919a9803118c6004c6189ea155c2784c5d8592083a616c60d047210b461681e907fe0a9c5de4c5b85a21d2a62cc0e71ee1315e16a874a98a713d42774c4f8a12313627a84ea989715dc07484f298930b4c15b4c47835a02fa622c34705360ea260bc3af182d310e16881f2987f0a9c34a4c3b857207aa5dfc2d10e96084c5df488b91161f925dfcbbf03d530e630f822b04191cf68c1873c986b0c241214c33858a3202617c4db0e8930b63068239085a1932611c509080130861738122983f18741ff4c1da332082260dc38f04892d5621b8b549833148c39b840109a21004279842917c9305e8838bcb107a211a60ac4f109de14445f24c138e2a1c3c1ba85bc981f0b4c4304879876e476c0e842ef89e213ac002850910f10bae177838d05d5303620583b698130c548904c0784de434a600c4530aae2fee27884f507751096212842917ca13cc278851b0a0217ea5f9c2190e952fc630a850307b1211e202884697df155c5f5c50909e52f465e884f097d315142954be7847a01625f2c5630ada17ea5f1d11d16b12f862818bd589de2f4600283d8979f44041db4bcba28a0eda5dfc2b921a11fc6228883d0fe12ef6269869497770e3c1ce82e89773444c15b417b82ce06fc0bd85fa976f18243024bb5857e444c15a4ba780562b5a5d2c78f104920e620184010936101441c4ba3801e108c1eb4ba1883a0ffa5cec61d08420ffa5cbc4d509612d6610a81d096ab003c6854b41899e0f5256bc61d15ad2c9601280291df92c1616a90d295b3126c0c380be95af10842004ad38c16004c68583d50a8616642fd4a978c161812541c40b07c529f642b873c94d3103c1f14a5d8592084c1074a53845207924fec49f08a244141f249fb8262278e08487b10ed1274e3b688b390064342453c30305d1227e16282271901227630c8842912b168c1a881849113122c1ec4881893e2bf243cc3d7080a0f8a43bc2b90d6121be20683e2908f211c1ff486b843a0742432c21303a1218e284849b0805218615f885e80e7030c883878b00e5217e868885ba23e075241cc45110720eda42cc2bf21e1215e42e88b690ab18641ec48538c3200541ec484f88c60eea423c49b08a1210e00a81ec906f1d8441ad0df07c520ce211882d803e016a414c49f07c92076345881b90fe1f42157c2af03a910fe074843e90330d848c341f7838a07da287c1b50a1d1d7e01f875e902f1d3c8ec44078986))))) (q (q (q (ReplayFast.packedGroup 6 0x24fe015840280a3361c0e481c704c60144309890f067e0d140f386890d0611846e68df70456405a487c263049919ae1a2824c852707b4147c33f049901466c38263072e07240288bbd0d2a1a4c4ca84d909c218344fa828f11b601ac76a866b05260d2c502405180a23732405c2630495201e67782290cd3180c1074497899e12da249c4970bd6124a161c2c313ee264c33389f8851f098c1474651872e0374070801109b607b41a4808e851f1bf4008834903d901466c3826303920934028906a84b30034529405186420d1419f83431b0e098c1ca838b051e1944161825913b6267451182d904fe014435f8a1b141e318c115812a84b3361c131834505860c841c58651067e0d0c0e482590cce26544c989a3099e0b6413f90730de6266c2dd8457096d096616183971282268450282591aee019c05688ea85870b0c334866513410b0e161899c85b307240e390168527361c0e481c70c1a04ac0f6822b002200547608469201d0a3e1908345067e361c13186b7051e0a4c33482c38cd6287a149c321068a0cfc1a18d8704c607240e3828f00a209fc80b428f86560e2c0e281c9038e26544c4898d1b820bc44d1836105b2202c40382c280a30e541958397071607240e38d7704b2276c500893f138e287c6e081b705e21d3c511836105b220241b280eb051e0a44078890f12fe2394505854f00a204fa12cc32b071607143a982930cce09644a089cb140a27848c681b705e237048cd8361145135de0328d770cce27e44a08a0500ce133c06f88ea9aef019450089f71aee133c06f88e49bef353434884d913e937ce20683b69437276c51186bb143537be00e822f041132163128c849bc304c401e40578aa6015a6eec40b0771376630f8bb69ba715cc2794dcd849e0d041254dc989de323427942a784ee0a9c1254dc18b8e1a321e2c34d0499087e0e281c7005e0bec1e2821e9b7b062408580a322de1eba6ddc5450f7d36de1348db3864209326d3c02f121d057613586f7011a0d0c0ae91a89b4711e420f85fa9b3318940158d989b3f092c1b483031b1936661068303049e0da46c8cd91049d36562e281b09b23092c6c6c2a306820ea26c3c1c9038a3f8a6c0c22b1afb187c3274d77927e019c4ce4d7383923c826b7c20915ab0da412748ef84be092a0bbc1c9038e06fc0de81c31b8a2b5437e8d691a22337c0bb80c31a76237e0118d5882ef23bc0e481c71b8a2b546b48cdf038606f40df81c1117e22ec076813111be357c01380e502ee0492477c1c9038e371456a8d6919be06fc0e186fd1a22360c47781711ac222fc0618d3a9adb355c66b8d698386070400e8d689ad705c46bf4d69801a35a2477c1c3037e008c013801d11de34bc6aa8d0119ae05c406188be91df070c0e088ef19b234cc68288f38262030c45d48ef837e07044798cff19a605c409888ee91e706f40df8189122e23cc0b88cce91e706f40e08189026223ca6b4c22900b135860e181bd1ab1357606188d49ab309fc05b4c458c4231126a8c0e902c92f8e202806095332f8c3f043e5837a070486f90d907ca1d2c080810315312b560e481c51b492a8e0e181bd03822b5451b80971545353626982a10d2d351e8ae88709a7f18941ff4d358c061a24698c6831a5b136434b4d278b8a06aa691c5431a3f17042fd4d1786da16fc0b081ac8faf0a943eb4d13875e442a67dc1c7059e2f72055c0d5001602ac044834d235133ce0718ce5853e092a631c5470db117662e985d70bb21bd41ad8c629987039c29284ee9983463412d4cb7822604ea650c47b08b532661a7867f096931962aa8313027d31562a28553025131462aa813a988b00a42948402825718340f34127824e001c0954c2b8ae61172424c48d10913066125836b049930562c9859909e1218e3c8917f0146218c085403f807e3112212c03f0849300e01f8c1895a700fc569417b807e05ea5fac03f18292f9601f8be48f7f00fc3df44c5807e13125cac03f2329204601f881096d300fc8d245fb807e17ea1d4c03f07511a4634b869105422d9e130824a95bb00fc125820d0422098418183a8957f45141dc4a8d88c22a1e24d845a91230c5412747ef8aae117a3c9c04f17611d660a28b348eaf0ee48ed81d28eab0eac87a463f892a004c247439387260eea2fbcae101fe2a322f9cb3f173e050c63245ed81d215dc0b345e595ba2da40a38b66874b072442c43a181aa016a1cdc32704990e4e0e291ce83bf071c5434153843207d201fc03f0fdd029e5ae8bc901fe2aa2050d0f316b1013e63a814316a501063c880a0807f1d640a9863f18aa01040ef91b3007e054c5ca87590082077c2f9863f0bee1864221805503b6022c0538cb70f2500fe3ac81530c7e01042f985f70c32110c1148439014e00fc3ab875507420e4c377870f064e339418a82e7238633cc87d8dd31b920eac55f8bf517b101060a9875907420e9431f8245009e08f462a85e50082029c01f87570eaa0e6c1c9824b049a002467d80e90806224419445e58eb2054c31f8cb707420e941228055009e31545ca85ed073630ac8d991a88157002c05541538c12029c3ac8cb70bee17b41d283a10c2a185c247823d18061d6405385f70bca054c02084b718a1054e65b839b074a09b41d0823d04fe054a601c759014e01046288cfb04952fd665b86571c99) (ReplayFast.packedGroup 6 0x7248338ed71e42415c747840f1ab909ce16c81771b0e07944cd8531043e09dc13f824d04ca01442e580dd054e072417a820f0c4a143c8338ed71e423a3c13980c3087a231c00a862d03d60c34474450f85b2087c13b827f1b0e0794126826500a205dc4cd85cb01ba0a9c13386930392143c74742f585b2087c13b827f1b0e0794126826500a205dc4cd85cb01ba0bd2298c2d9043e09dc13f8d8703ca0934132805102ee266c2e580dd0c06083c18285308b97007400685cb06160c1433481ea8e87099412645cb80b21d0c67b437b88861002028c2d9043e09f413b8d8702ee089c0fd805107510bc6790828da0c2127c82b425986f6172c0d7421f83ca093a101c5950969079616c8d8702ee080c13b827d04fe091c0f283a900a20cfc0fd861703cd079616c8d8703ca087c06e8011113d087e00e82590602201a0f2cd8705b20bc411381e5003a003402c41e59b0e0b641788227054e072410f80111a06079430186190602083c013802b051916962068bce843f361c16c82f10b4a009c10f45a59b0e0b6417882270a620b1616281e68a630b646c382270c06083c17ac2db043d0bc6113830b060a07940f380030cd1080e16c8d870406092c13282f10006008c013802b003a0bd2287c8e51b4e25fa17ac39d01ba0b646c3822705ea082c301833983d60c2c10f42f5873a03746c382d9044e0a9c180830503d6186421e827383923a3c76b82731e410bc66c382d90406089c1538177039208241068d9906020c1416d86030bfe07ac00a828d887a3a3c82b90671ee2103c098890484e7030c45d88d5006a231a10fc1c91d1e3c8476b88f31ee1080e12582a705b2361c0bb826304be099413383a906a60da4192836d064632146bb82030412008c013801d01ba1a4c6b988c304e612e42ef85e10b8212d40c191710882087a139c8c305b2082c3118209003a009c0118c850bd6178c2f884d1096a060c8b8852b043f0a340dd82730ea60a6410f82f5012a25444a3896d122e258c316833d06b9087e0dd89bb12e6248447d833d043d09ce4da809512d1080e0bb8d8704c6097c1d48369064a0db4191836f1aee099c13282a705b208a40ed81d7117e080c1398d731ab2038c26a810c84e71a4c16c8c8502ee0ea41a9809301ba230c46585df0bc616942f085c10b7612d40c18441051a09cc04a89bb137a26a44d389b9136a26c417883390532040c2874273929625a44ab89630a6209ca465c2d9190a024c46184b90bd612d435648c3919625744d088c291972344465809b11b5234604a89a1135922fe6c381db0c090bd60e488e912d62774489809501fa3bea139c28b03761d4c26682731452272c4a08a1313c20cdc40c427384e6163c2c0893a84e71d4c0e382730ee10bc617882f513910a3647288cb11a222fc46a88eb11d2238c14681b7067a18ac1ae4d7785b2361c1338263054e35dc0ed81d70c0a188c36c85e90a9a360625a86b29aef0b6415382090416001c31189898db2318c2a684ee854f0b646c381770c1a08ac30f82a70c9626244cd812b0496263612f898c825709dc123812a93370934127826304be09f41d442a79b0e0b640bb82a70c1a04ac131898d049e09f41d4898904ce321c26e8d809313187c115860d061a0c1c4c481ea931b098c30f822b0c1a091c61c820b00060da40f58301075104ae115860d049609344c6812b04fa0c044cd42c384ca0b0a69fc2670c261a12616c61d0c1a003411c801f03d2099c6164c198c1a02ca5deca230d190b0e125824d18320b0a335c59f0cd52b5613282670931294e2ef849894470de41b7824e943f15442a6810e94370dc456a4a0f802a18643e0466b993219ac25a485590aa116a150c2a10d31282e2dc85fb0a8a150c0874855802a186442a845d1912152c2dd859109a217ea502c45b1403117c1ff840313f316e46dd49f784ce184c34449f58b8a320a4d0c099012e252a48ecc1905090b0e00882651a060b0c48e81ec93370cfc1d4492f99521c82492c0030f83093412581e903da1f0419f8924925304bc079491d867e2472492c36b123b0a741d4480b8b4206123e5c82107711f060f6830903d11946006823703d117fe006823703d5104620983b6858709940088d03061207b2038c007004213cc27885430a55014632881c9038e0b0c6e18dc71b0e098c4cd805109360cac2ff824d08b6117c18a8343063e0cfc1a2832108c2155c7cd81ed2032004400680151d8239ec8078171029e24a448e892512821f043e482f10f1244044508071076e0eec38384c1052210442c389a08ca30b0c6c38263133607240e385ff2022194418a831f067e0c847cd81ed2032157c00880151d82403c232814f08a61f2c4204651921e361a161c99b1b0e27d416181fd1b990b0e6c3826313360a4c6c3899b13ea202c3788263131a01446c382631326194400a801109360e5c0e4824d06860c7c1a282c3138e3b5c49789f711aa27e48228e890826414a4fcce8f081e419a497c1c91e3a3c1c7308f19081e05c449749f781863a3a161c49b0392268c21e86830806151422184d7058641aa405c1ff101527d613189db851e079a4e3c02b1a7d268e26e8696932700341148992934316cc1b083b4933b414c20690489337185c6c349958b3217ea4c9c1e9068e07aa4c6c22b0c3e07a44c4c003041d)) (q (ReplayFast.packedGroup 6 0x6fc32c8e570bda365a36dccd7042a355a354c1bd0382039c3e941dd9ba233ac5ac8dae82f30e7c1d18245003a08f201ec1c3037a06fc0e08003000a238c0ee8011001600f451f8a33149a03b40758a7114c21a8435386a914f229ec17f8541067a163c36d84e302ce29d40a281791b0a33646bd87cf11f6463c10e86e48db7070c0de8a4d038228cc0df8a3f073e0e641d18391024a29cc07f8d5719ae358c47d8213043a08546348d7d1ab5081619e8720807b0774471820500060014008800b007a07040df8a91120e05dc36d80f1157d1b6e1cf839903821b6a3adc20f0c9f17d42f386230c4a14aa01ec1c1120e05dc6718da90c9e0c543b688030eba1e0401e8213042a08746e58e090c3e083c1648de7057e0ac236dc2c7156d193e0e081bd153e06fc54881651582050c6c2420583ba002c00888e3000a000c102864f19c604c46b186db057e379a36dc1c1037a048c1648177073e0e646f382c71386274a327c003000a0774008800b040a0eac0bb81c3037e00043ae8bcb104a447423083b9011a03bc12881d4840b0e7c0e181bd037e0e8c0e08cdb026200bc6ab8123040a2b9457c823b03f602dc3278b08840b07040de8cdb0262355c091802f073e070c1d180eb040a2f045b8823b03f602dc605864f812a34da102c39f07320b1a0eec8e3073e070c0de81bf07320e8c1c88d15040a193c5268ae510562d8407588fb16e20774684464f840a238c68a83ab02ee0e7c0e181bf07320e8c1c8864f122e28fc475882b199e0034472875c8c9f08144718d15038606fc3278a3f0f9603b468889210eb6200a327c20511c634541cf839907460e4436d882b0ed6343432788e911d60b2466781f3001a1f84472c93b1a111dae102882b11c634541cf81c307320e8c1c881c10ed6333c6b480611a1223ec47281fb11d11dae10288e31a2a0eac0bb88eb0f961dac4a049478ed60ada4a0c9211a2124ee880911d077203bc0e9492181d60ac2415c1c30382084c0178061199d08164718d150756001400181c3037a06fc0e08a3315222a7c32787cb0db62ae4559820510560b8c68089210a12100468c84ef09ea24ec662882692772d5c00181c3037a126c04b80b919fd24860bb89e2905707040df8a91037a2a7c48b87cb157234440028003073e0e4417481250a12148c68c83e3177220aa48bc005037a06fc18a814302ca34123e5c64f000a000c2fa85e7038606f40e082c9024634043e5821300c2083c66786230c4a34a42958d190a16231c0178ac88f97000c00281c1037a0b240918d0111e6193c4718d15122e08a40ee8ccf026200f455b878301e21f2a48bc003000a07040de82c9024634044718d15075605dc1cf839907460e4468488fb153e24840818ac909c62b1c07890f303a523ee07680eb0ead23ce0de81c116c203f455546db8006070c0de88fa8c9f070c0e086db00c2333c68688e3073e0e4400b88f3120a245c55582191a3a183449d82ed0c361b9c327493b922e248436d81c3038201846678d0d11e624140028003073e06f41c8812509c6330c1734921838206f454f8005037e059c56581451a09245e36d81c3038201846678d0d11e624140028003037a04c46808125073e0e44489c52505cd24160e181c1178a2ae40178a6291e7001400181bd038223ca36dcd0d000a000c0de81c10db623ce16481231a020b3c68846db8426000c0e181bd03821b6c5198a9f11e623ee1378095016e33fa479c8e31a2a0e7c1cc83a3072223cc667800d1a1207cc3f387e10fbe44741dc80f103a523ce01e91bd03e51b6e10988e31a2a0014001839f037a0e641d18391038203b407587571a12003466781311a02049428485230db63462475c02d11c634541cf81c3037e0e8c0e08a3f152200bc57c88e504de23a416481fb047634340ee81f316221f9c077875a91d307040df8a91037a2b94002800302462c7407e8d0091cb06fc0de8ae5038628fc00180b711c9238e0028003073e070c0de81bf0746070400a800f0026333c4718a3f15ca2a44098802f1a022be4091823b03f6105c472c8e91611238e0078013199e239410988e291cb003c0098ccf002a0014001839f038606f41cc83a30382239409880eb1a02048c1638a6116e22f0411d81fb082e302c474c09519fd23960078013199e05dc0e08907007a1e0c3b048e38026005447188e507220e8c1cf83991a1207041638d11057e2ada472c39f03860e64075802f058e2982471c39f0732070455580eb058e2f0246dc4130816339a46ac3090602083a468c3ab0ed90a4e30182370752098c14948cb885a007c1ff48c7949e03f451b48c3853213343cf48bf85fe15040998dfb01a122ee04a836303411f3626385850f99227e181829d03f6090a403c2ff0dc11ea61d583af20e906a60d4836d035e147c2df84f28cd3152c2a184008a63177c2f584b6867312ac22d42f58c46181216cc78100750a9e01382df042109ce3d48824843f137c07041e5841e0dc4180803e80a3361c16c821f04ee09fc028817703ca266c12682650b9609cc01582a70672186417a43399b0e01440bb82d903ca266c10f8277049a09fc13285cb01ba09cc00180270671143e30c81ea84e7361c16c821f04ee09fc028817703ca266c12682650b9609cc182820f0c4a0a9c298830b03d6005417ac43d01ba) (q (ReplayFast.packedGroup 6 0xa645e98acb18e108e629781c3037a06cc39f823902860cc452883170bae174c29d853f0a822ea45cd8baf0f362c2458e825d052a0a645b28a6717592c760de82f70d422dca584c1bd115e1a6c58448b78bce0e4436386ec8f3706f40df835506b62dec3648116862f06f411c814303862944198873f036606fc18b8b65005e0a5417d88b7022e1b8c5d68753099a2c441aa8b7b0d922ebc316817101a61e6c8c786e496230bec14a802f071201b445a48b78e7e0bec0e181bd0286294414a802f066206cc2fc83a30e9a0d6c1c4817100da034c2668b1c862f06f411c81430386294439f852f036606fc18b8b1106fe0bcc17f82f716f62ebc5b98acb175a1334364811711861adc3668bab0b5e1cec45b885d0d3a1e7a461c1bd0286070c52883310bea0e7c34e86d90f3e2ec43148721115621fc46146c98bce0e4436486ec962308e40a181bd037e2c441ab835506b62db45bd8b51022d2d4e2f3839116652d460fd85e7073e0e8c1c88667047a1bb4368916496671c543464b118472050c0e181bd14a217e41d18b1105322c7634a8bac962308e40a181bd163a2dcc39f81b3062e0cc412e88af16221a9c0768ba8963b08e4075873e962308e419881430a5e06f43cf8b098e422ec2533c5f90746191434c48b98062132c45ac17101a50c5e0de87530ea22eb45658bae84731cfc0df823916a60c5c381c69d0d362c540778b46862f06fc11c8b53037a2bb41ac873f0bf20e8c5a887030d322d3c45c88b5065e0cb418b8b01162a1a943028a6715f618b46f64a67873e0e8c0eb823d03fe093a45ac1bf0386290414c854105fe1d442f381b30722097444d88b4917306fc11c8b530bde0e6439cc71709691c0e2f78399096a1c5c333c5e70722031c3764239837a06fc57683590386290439f85f9066608e45a886670c521c0c2a082ff0e9e06cc39c466785fe1504333874f037e070c52081b30bf20e8c34c8b4f0532097438c8713113615042f38391116b201c35b86ec8ccf1d3c0df81c3148206f4576852f0bce06cc2fc83a30722199c32e81170b6e22d43148699169e0a6439e48b5837e1d3c0e18a4103661b8c5a782990e73097444d86e48dc717e41d186948ccf1d3c0df81c3148206cc2fc86b70cce18a4371889b04ba1c0e1488299160230fc5a746678d6e1d3c0df81c3148206cc2fc83a30d322d3c14c825d11361b8211cc3330e9e1c640de81bf15da0d640e18a410e7e14bc2fa839f036617e41d18b090e26045c11c86990db22d3c35b82990e7222d445c91c504ba1c8417b8587162a19963508b46847314bc72981bf038629040de8aed16222d3c33286670be62c0411c8cfd006200bc59c864715f508e60e185f90bde070458e82390c8e10dc38180588473070c1cc83a30382018402d823914cd2c7600c801b1aa606246bc4b11837e070c52081c11596190457d8061005e33f2584c7190bce0e4458487150cb92c2638c81bd037e2bb439f852f03821b243638b23024e03f438a8d788a5f179c1c886ef0d1a14ba547c1c3037a292c14c8b8e910b06f40df8b91028a2cca3acc1bd037e1d6242bc1bd037e070454781451539033e0b880ce90272d440a18bae8f3f050c2c78bb08e7f06f40df81c1154a050c54a452f8bde0e6437784b5038606f40df85f9022e2b1c5608a6b0a5e0a4414c8813187e31c2297c1bf165e17bc1cc86ef096a31d42c7833d037a2e342db836703822b0c0e18a6b0e9a06cc2fc83a30a5e097445c889b0e7e1adc3cf8c710d3218a442b8c730c82317c265853f0769215e0e08ac30a821b923cfc1b304ba22140e08ac3038629ac2fa839f099a230c1da86290a821b64639452f837a2e342db836703822b0c0e18a6b0e9a17d41cf81b305f60bcc17f82f717a630c46398c27159631c4266879f0db21a8435b86cd18d61cfc636852f10ad1e7e31486470f3e317c441853f10b92b2e2fc83a30c861a62563c1bd037e1c0437a8792958306f40df86f30eb31d645c94abf88fa004c521845d06722e541ea4ab7946e20bc5ab4ab3800e15cc61584eb0b322aae33485fa952303c41dd4a7b86f20a1431186ec94f30a6c13645978b2e46a21bdca3306f529ce3e2814c94e30c2c531c54f027d298613f820c949f048451fc5c503590216042880a8a0f0a9407145058a0a141c2fd4a37838e0002519c40109a2100a514c347058d284e22e84cf08bd282e23a81cc93c31c9c38a49dd801e0f4a4e5c5930929272626986969387108c65c49bd800a47024ddc593021e135c50549b9850209e41d44889802622224dac47d08b116c62f085e30b6126c615f89ad83aa26a605282b4934f0c5412649258c2624924d0c41f07ad25fe2678c1509e6348c2784973876e11245ab496d89f6342a4b5c7a50fb525a600590ea87270eac1c949638c362a5a2dec7270e2a1c3c1bc85bc92bb1874210860b0c99255e002808892a3095c0e8494ba1a6250615b893b84de2242490c06100b6003411e49178bde17e42f385f518fa0194005844319a6104c01e417983860704005817900b523ee34a865291d717e42f78a970c0a181c24c48e9838606f48ad48e58bea070c2fc81c100b20184007843891c7070c0de885b804a12ac05c4179803e17d40e185f9038210e40bc8060905710343e9c21510f11f3e42d82b48f970afc15a476b837a) (ReplayFast.packedGroup 6 0x34aa0b9c1bd02d2033c0a183310e7e06cc0df81730ba614d429d854117562ea435288b7163a045c12e8b090d362b1a0b9c1bd02d2033c0a1873f009e196c0df817305e60bfc17b8b7b0d4a2dcc36481170d3a1b843cf8ac70ef622b445188b10d1616bc5d586cd1026230c40e468b838606f40b480cf028629440d9885d099a1cec40e86b7102505ce0e181bd02d2033c0a18a5106621cfc0d9876323360e2443f85d702e62c440b480cf028606f45b28b9b009e196c2fc83a30d16207419ec6450d2d05ce0e181bd02d2033c0a18a510662013c32d81bf098e13342f9881d0cee17940338cc0819f05a402781c3037a06cc0df85f9074607045c68ac314d605cc350833d0d4a1d442a089e1066e045c1b380cf0f2631c240dc61b22f11e4e3c987e98c521a5a3c9c7510cb6205c3728c75113619d412e829117fd0cf60b4833d0d4205cc0e18a6b03822b0c0de8b8d009e196c0d981bf13c20cdc08b874d0f2631c414c80cf04ba174c29d88af18d61c9434d8c748d43070456182ff05ee1a9461386a1117105ce0b981688e731c942638ca8833b0a64266819c8e3b06fc0e18a41165e05a4027829105322c0433a881c8dc719cc5604641899a206c3a0446f898e01a43be87e908dd064e0b4819310ae013c4f0865b037a06fc37181170c821a6c34e8b2b01de2c3a320c1bd037e2b8c1b385ab038628f442b85f5073e07043ac8ac10b021c7445188ab116221fc39d86b70db218a43a08b310c86190439c8af68327013c4f081690cb617d41cf81c3037a06fc0e08147029228e454486e3022e1c042d4835b03262bcc199871f114622ac458887f0e761adc36c86290e822bbc32186410e722b6a0c9c1bd038206fc544869b0d3a064a40ec1bd037e2d3c0a18bac902705a42fa839f0db21cfc0e181c10c86190403087a119ea00bc01a8a748f4306f40df8afb02862d923c9c6fb0bea0e7c36c81c314d6070456186430c822f4c39cc0610e4300bc67a46fb8bf20e8c37386968dc7179c1c8865d0d8a32d2352c1690d4a31ca370c169037a06fc3c9424984ce0922352c1bd037e204a33cc169037a06fc6188b75028a2c6a333c1bd0382000c00281248c9719e4302464984de02f22ecc2670499163e1c883a3227514be29084f286c70a64266881c86bf120c22e403d887600f219bc5e707221a320d0c6090dce19220c5c6090dce192a0bac1750df61bd45d941758f422e320b4c1bd037e05a46cb404f837a06fc0b48d97037a06fc02781750292051c0e08a890bce0e440d0818b0dda1b3c368812715d62b840808d70834306840df804f02ea05240e181bd028e28e43718aef099a0a643a981c1151214bc0d9833715e616041998721115a217429d85350a822ba45758af10d4222dc56f811705ee176219bc3370d4a181219bc04f02ea05240a381bf037a2b7c0e08a890fda03bc57441a1809e05d40a481bf037a051c0e08a890bce0e442d385a915d6045c376868d0d9e181438a86a30d4a064e57480ef15bd05d60e181bd0bf20e8c0ba8a4b0326133434a8b8e8327064c0c5c52f073217bc39c818a8327013c42b8193110a150417f8337037a06fc0ba8ae30b06179c0d983910342217444c86ed0d6e1b8218bc65721e908162e688b48343013c0de817510ae169c5c581bd037e2b8c2f383910dda1a3436787150c0a1a940d04193866e06f40ba804f037e081418b81930b4e16a45c588b7022d0cde0de8175037e17e41d187530e9a2e3c08b86670d310c5e0de8175037e2b8c02788570a7608e65c486a1034108160de81c3149617e41d184cd09962e3c5c186410d31064e02781bd037e05d4571858303662174456804f037a06fc0ba8ae30b06215c2978192834303ac5b74193837a06fc571820517261a6c0c7c0ed171105d60ba85ef07321ce40ba852f03171c4c72b4175837e013c0a285f9074605d434a8b3082eb013c0a281bf02ea2c1c0e18a3d0b56215c2f383910dda063c35b88850a82064c0c588070d9e1b444478b2d163633a408188ba82eb05d402785ab028a215c2f381bf07460e4437686b7031e22142a081930316201c3678a7b0da2223c5968093163633a408181a08327013c42b854105fe070c0df8145147a13343a985ab0366217444c86e0831f06fc0a28857037a070436488b71636049c07e8d70831706fc2c0857d166a1fb45954175838606fc0278145147a215c0de838106ce063c0c5836306be045c5838b1b0dc61b245988885099a22fc0178b5115ed013e11c85f90746163c0e082391586013c639854105fe299c0df8b2f038629ac0de8b8d03660a64266817502e6033a0bac1c11586070c53581bd171a06fc1b3818f03160d8c1af8117117e30446188667005a00bc44f8bd2819f033c266829902ea0ed2067c299032606441c4806d019d013e533823903822b0c0df81c314d606f45c6852f066e0c5c17d82f305ee2f4c6188c2715961b246388117099a16dc0e08ac3037e2cbc0de8b8d03661a8434e8c6b009e162429d892e94cf08e42fc83a30ea6163e34a8c70862f08e419e8337062e14bc2c7433d837a2e340df836706be045c3648c30866f06fc11c8b2f037a2e3419b833d184e1a74027458f83822b0c0df8b2f037a2e340d9919b238a163c45cc0ed18d5175e03688b88b1f1a6c027858f0e410c5e0e18a6b052a)))) (q (q (ReplayFast.packedGroup 6 0x28f449680d100622c9c065857f0afa156c5948bcb06322caa065c06d02d206f40df8ae302ee070c51e885701a224b43b68031005e013c4f08337022e0d9c2d580cd05fe15043a8865b0366032c0b988991136217412e84c7099a2ca459886770ce62c0a0b9c87105fe15043a881b30dca0d8c31940cb837e070c51e816900da215c0688031164e00bc57b81bd15c6013c4f08337022e0d9c2d580cd0a821d4432d81b305320a4414580cb16622bfc583877110ba191433a8809115a1d6440a817281a306f40df8169009e278419b811700da2b8c2d581c3147a033442b82ff0a821d4432d81b304720a5459880d1070a0a4457f86770cea2ca439c875881a306fc0d98857038628f40de8ae30b560a54598836701a2131c0c986e316510a5614c84cd01a108e60df8169009e01b42c0857f0eb22ca4102c67f049905ce0df806d02d2051449680cd10ae0bfc0bb839f074600b4121889f0eda07bc33c880301fa0ad416b40d182e617742e680d08327070c0df8a3d0cb606cc2ea84c7165219dc3398b030eb209744578722831b18b43a040cf837a070c52581b30c52191406741338062132c069c2050bb9033e3208b8e819b01b40b480cd028a06f40a38b9103822a740768238819b01b40b48193037a06fc442814915e101b60b485f5073e070c0df80cd165e2904036829505322bec40e80cf0d4a190c37d86d8819f03340368169037e2cbc0e18a4105322074069829515f60a2c5858387037a2bb40e08a9507221504067813301f603f44078b22819f0334036871d0dc206fc0e18a4105222c040278169165e0a6440e8677167e162c1c2865b0f724714067872282e706240c8879d0265034e0df81c314820a5457d81c1152a17e41d18031067a2ce2036c1bd037e033457681c1152a070c5208b2f02d20e7c1d1817300da06240c68383065e0cb45808b150d3a1a942a080d3026600b4017803115f62ce40eb863d0489034e02781bf019a05cc0368093037a2bb40e18a41012a2c2c04b8b4306fe2cbc0c6832d162a1a743528169065e2c0433a881d022e0bcc0c880d306b2196c3db87bd116221fc198868f0c5a1e820c6c1bd037e05a402780cd02e601b40498aed0386290404a8b0b012e2d0c1bf81170e9a0624597835903822a540d9818d07121a9417d81570e2204cc29d869b168d0e262a082ff0efd0dfe2f385f9074629ec25b864b08b9063617981bf019a06f457681c3148201b404a8b0b02d206440498173165e0d640e08a95009e179c1cf81b3074600b4017803115f62ce40c686a50ea20bfc1b288b10662045c53d863d195e0912198c1bf07460e4439d86bb164607ec14242f3837e03340de8169165e24f40bb82f280db06fc0668b2f02d206f449e817700da0bce3778337022e1bfc87a406d838206fc0668a9503862904036802f15f600c459c802d009e17d41cf85f9074618f42208243048a1894657418d838206fc0668703152901b60b980d3037e033459781bd15da0d640e18a41009e06cc068806d031a0bcc35282fb0d3a278458a8ccd065a0e22179c1bf0386033452080d3037a2bb40e08a95073e0e4445f80fb01fa0ba4591418d837e070c0668a4101a603443cb88b100da2cbc0de8aed06b2070454a81690d6e0bcc35288bf01fa03fc0c68b2316921cec369811685e705cc0df80cd165e06f4576835903660bec1988389065a0bca198c1bf019a2cbc0b4804f037a1d4c3a6881d022e19c4362860485f707040df80cd152a0bdc179c69d162905ce06981bf019a05a40de81c314821b840b9858b0b0e17cc5a380cf16a61c4c179833105f60342198c1c1037e2a540e18a41127a05dc0188b3917960c661de8e1685f7033c0df80cd165e1b84199804f0cb61e648e2871e85e72d4c38981bd037e05a406780cd15da070c52085e70bf2024c0c480971af22d0c25c817580521aa20b9c6e102e6033e37785e7072206f40df81690dc203340678b2e82e706fc0668b2f06661d3c06981bd15da0d640e08a9502d2013c32d81b30e4622b4457825d05e60bfc17b8b230d4a2c5436481170b6e217429d866481a706fc0668b2f037a2bb41ac81c1152a070c5208169009e196c0d983a30bb6175426384cd098217cc40e8b430cee19cc3708b0301a61c8c457825d05f60bfc57d86a50c862722069c1690bce06f40df83910dde033e37a868d022d03360b4804f0cb605dc0e181bd019e1cfc0a18a5112ce05d429a817306fe0c641ab879b0d4a150406986e10f3e1dec45488ab115e1c443bc8331040a04cc0b884c100c60332198c169019e050c0de81c314a21cfc0ba853502e6013c32d831901a61e7c370877b115a175c5cd88ab10fe0d5c5b6835516f600b40178b65113e18a432287411039034e0b480cf0e7e050c0ba853502e606f40df835b022e0d5c5b6835516f6070c5288331009e196c2e9881d01a6179433d85e707221a2e37686d10c09034e266806704b61fd48c6806d10f6034c347802d005e18a444f8b648ba7179c2fc83a3072219c434b80b30dd914d60e181bd02d2033c0a18a51009e06fc3a9874f103a2ec43398675173e02340348cc682eb070c0de8169019e050c528804f0bce06fc1c882910532179440e86751666070c0de8169019e050c5288299103a013c0df82910bca19dc5cf80690cea1b8438981750dee) (q (ReplayFast.packedGroup 6 0xb3c3a542dd85ba08423bdc2c902151de609780f68ec73584301827f0de209046cf80b08ebf450c40289ac8eb3324c6f94757841a084418182448e8f402432a900c8e8309fc125473f9fd6184480445d3a286174a39dc45f0936325239cc869187a447488989b08e4b0c6c32a91168e470afc1c2471f92d603da38ec007000a343a389c21d0b970cf42e547118a9204e2381c66d0bbe178c2f080ab0df60efc21c8607091d1bee06a8007000a1bea380c40d16ad1bfe20787870dc51bee17f816982d20172377c5df0bd612c2139c27307751b9600380d50cda16fc05c46e18caa428a336c0070dc110fe21f866c8dc7103c10e8de08dc3035488886d381720ddc0d6408b810e022c2d091a88da316ec64646cd8a461002364c217042a39a2362c3870bf6128c22d46a9882608743ab46a5837e070c04346a180a230f2147c347051d1a7626d848e8d37102c1d58cb08d1f1e545ab468da1a2217c3fe825121b2301c125468b87560004417882512e621b233dc40d070511de1b483a8870f11dc1c346798952146c2d8467586d219d2332c6030cc919d61b58c848ce30d0c8d446658a2219a4277464b853a0912321c45f1426347a320c5bf0355038614f80e08be7115c27545e583a61d7c3ed45dd881a334a2edc3150ded175e3ee88030bab074c1098c5d21a1174e40289b08b9b10341dc45678ace117228cc0290852146420045cb8fba074a2d5c483193e0d7c2dd84b90bd613540ae45a98b22166422e45a78a2a13ba13ac7f904e9162e07385828b0f092c13781f48b07002c89f457f842a2d640fa857d84a20f3a2adc573185615064bf845e8a7716442fd4535803e10b420044c79082114a260c251134e0ac2237c33710d9112e43682cf07bb45545ec83a19276434a1c4d11d222626b21c3c4810bf50a4e0068292870b07243e1438387562f2a1c0c74d103101c6012807086ff1874601437d839200021b3c2290b950d8e0dd87cc86b3004c48b4355883a368a1a6c3ab220d0cf60e2876c866f0eb451b433184fa35ba197c50719e50cb66cc8c84863309dc47742ff80160e8217dc61517c103261d680c88343186c0d0418b8c36062a120c02314c108fe120839d047d0bce219896c85af099c4924295860a32da148c373149d02161a680848517189449f425d8c3a232a12dc6251a0d08e61d687a8840b1844424419d862631420c9c59f1931063e30c8c8880ff167403f418d8b461d1a0bbc46108b505ce20983b882d30c3c09d4149869e166c25a41178c4a1812069c61713b5034615f81d2819f140c277800507ad033628583e281970e741cb82c680db180c23983d500d7134422d404f8bce06f40df839102d2034408b8b33037a06fc0b480d1022e01b40658149028e013c066806b0b4e2bac06786050cf60932067c5e707221b3c37640cd8dde0cda035c1bd037e05a406881170bce0e44599804f019a1d440b4806d0196051c0a481bd038206fc544854101a60df4068811706aa2b840b980cf0fee0e040e18a390cb6179c1c8820515ce01ac2f2867b0d1501ae035825a82e706f40df85810afe2bcc57385e707221bb4368864a81a706f40df816901a2045c066806d0196051c0e0814915120bfc2a081c314721d44027865b0bea179c0d985f90722034c0b985e5065e033c2c0857f0afa2bcc5738ae90ce62bbc0ce86290c562b9437683bd0c96188421c40cf915e196c0de81b3037e177439180cf15e505ce0df81c3037a28e40d981730bba131c2668ae70cee2bba0b9c1bd037e05da069c0cd02d201b40658147037a07040df814915120bfc0e18a390ea2013c0d981730bca034c0bbc5810afe2bcc33f8ae681a705a40df81bd00da032c0a481b3019a1d440a381c31472070454482ff02e6179406881170a82013c32d85e7073e0e8c1c880d315e6033c3e8887f0cea19ec57782990c8206341da862915b60cb43768adf03ae1814311823c82e70cbc148825c81a703340b4806d0196051c0de81c1037e052454482ff0a82070c51c8751009e196c0d983330e46097445682990522217457785e5098e19dc57340d1819a05a403680cb028e06f40e081bf02922a2417f8541038628e43a8804f0cb606cc38085a906b60344579858106661c8c45688af10ba097426384cd05222b9c57786770bc90346065835b00da16a438080cd02d2051c0de81c1037e052454482ff038628e43a8804f036603442bf8ae70ce619fc57785e505320cbc39e40d1809e05a403680cb028e0524067835b0b521c0406681bd038206fc54485410ea206cc53e40cf837e070c0de8a39098e1334573867315dd032e066875100da05a4027865b038606f40d981bf10ae15044f080cb028a160c5258337022e16a40678031099604cc068885d070a0a4445687250bca19d43ac40cf80da06f40df8169009e183c4f080cb028a0cdc08b85a912aa070c5258583019a215c2a087510cb605dc0d98b83019e131c237885d0abe111c2258899170e201c1ee860507d238b2067c06d02d2032c0a281bd037e013c4f08337022e16a42c180cd10ae0bfc2a087510cb617e41d18b85019e034433987590fd2205a068c1bd0386292c0d98b8f151e133406940cf837a2e145c181c3149615043a885f50bf200b40178b5f019e110c1de818e8197013c4f0816900da215c0bb81c3037e) (ReplayFast.packedGroup 6 0x13aa319c43f0e0618cc403484f843a0342403c819057e201a40cc6572065201e30180072066118c403408b81aa022a403cadf100d18ce38188ad087e1134319893e8e0722b421f844d0c06001c56187028baf0a3c46a82c6889b07141d5876d0c06001c15f85d710ba43c440c84c104a2126c169884f088f07141d587690f8e0624126824b062a09bc0a88063088e1134525497f800e083c10682c9149d213e2018521206921162908402887f28040e283ab05461db421f85d7139110fe4568845038a0eac3b487b106fa2094420818908c6195c427845309ea155c2758509020e213c32b8463038a0eac3ae89b1087e094412680ed062a0a1a422c3ab12fe211451b49c98c1e40aa422c3ab038a0a8c15f884510ba409a422c1c5108925fe15189c912fe0afc0e2885c958f12bc25385fa915b2b1c0748fad0fc222b2559c0070c06100c5198ab295c31f740684adf8fbe20fc423c847076d2ace2548ab28c670afc1d586329597071452e4ac7958e03a47d04ac781d20eac0e2876d0bae3eb2561c1c507562112560c5c50171221644282b6953b07143aa4a9580a20002547c57d03a12a1e5338f2094fb0a8c82b4a7b88d205c445d83ba94eb1f9c3a543c587560f12535c3ab03121da48a387c708c2117422d85570936054449d806294cf180c0038a3e887f44041db8875223a10fa530c3ab228d29762318657149529463e38150949f09bc4314a4b8c06001c60b4a4184960c545e6444b8392112a28bc5170856100251fc4ab11c6281242fca0510be0cb251ec2a31fe928e622f894b08b51c0e78a8ddb0e0528de3f08a01854640b415187b91e65276e1b68a3e92830b3c301800703121db43b088031282218a4e4c609212926c615189b0935b0c54624497f854625fc3dc89ac9363182485049ad8c123cc24bfc609205123be301800711dd25b636e896b86ea37024a5c457138e27e414549258a2e1002477c5a915551c0e19c84ab1401174e2f485f1091e02aa1d3c051074d0a8e30b87030ba60a8c3078fe08e071c0c1518c589137039c7b3481381ce3dba381c5d30e060a8c47747039136174c3078925081603ec0e282a310260f6c1d680e900021d741c1882f0f0211945ab86e31daa126c24f8e8d0e063c7a492c2a3117123be30a860f2095226e2e9894a902f183c82f45d38546174c028881311de3f7a0d6c36d03591ce60738f6a8ba7174c0e288ee8ba7204c83082a38e72186415186130ba6422a400c2cf0eda227a39cc5d30e721cfc151c6150ba60a8c0e48813075a039c18b8f748c03039c7a943c3864a093a151c61710261ce42e98fe70cae196c39c85d301d23e544098fe703920eb440b86011f9a226c1e1883f05451ce607385d3124a1ce44b547d190021f424b5c6150c1e3dda319c6570392180c003886d070a450c31949258c2a174c39c89250f3e1f843079020924b072449248458eda175a20dc41b0fd621123cfc6150f3d259e3ee880303a62974158494b9026183c85a42a38c06001c002849f0312114404f80a308c20304137824b049e3734108820d054609b41818b69011124fe3dc8f38925f0eb449f47398e7224ba49fc49f00c524be30a85d31026420a465c6090c2a4202439c60f11951a2e0a8855709d5174e43985d30816072434545d38c1e174c49788cb8c2e232a497c5d3057e07241d680e70eda175c260892f059e18247c3492f8c1240da439c60f10e6174c40980e71f0224bc30b8ffc925f1f840e48813206224963db85d690e7174c4098872922f1ee478948738c12183c85745d3839223bc2e94663875a3242139c2732249174e30b85d28c67297406845d3922e204c7ff840b0392204c1d68603000e174c412887310da3034331865f10c218cc1648213042e083c8194917902620543048ffa89831f7440184c103a91ce632b81c9075a1ce2477c3ad062d232e30490009187136c369c6d3017521c60c48769050e1f1c18a814d049e155c43848bf80a2451a424c189109122ee5d28074916b084c09788b49173183c3049064916f2a4403a47f78fee1e622e4c5c903591f863bf82170fc2447406848b5880a017a458c46904ae01d240ac1c5102922be15f876d100d22b63048fc29157185430b8f5291533c7c3dc9014878b11a48a3417d82fa0d0c1e248a3859e227e3f388031295226e7e687b91e1922662348c0c911f284c24c48138c2a204a442c1510f92200a43fc803056921ee2b9845e8dcb1b9422f47f7881645743ef87f690e3117c42fc26f0936018a42ec8190312126c88390f108be1f141288557049a0c540a84857994a034240bc2cf102d2126285810a902f071c1d683dd87ba21b2409c8170c2e3fac40b80511026185c3049002902f205c02888152099205e40b840b101f0144407481d857e0b3c10a8ca503a52066878857d00c5205e304805120ce20563db87929027102c407c787070620bc404c461150e2d5a403c7dd100626b23fcc40b105e20943fbcb57151a30323fac2cf0fd30afc34647cd89fa13aa3e1c65517b51cee615857308c21cea3dec6df0c691ee600387628f6f0eb43b647a98caa43d23d0c76d0f311e7e304860f210d1e7602886008f3719548484799842e1f743f381d10afa2fda2ebc2bf0c06001c2eb47978c1238223c9c8030fba26c23bfc2170efd1e1e1d680008eff))) (q (ReplayFast.packedGroup 6 0x12e2287c0150a1d2cfe2d48b3e96d3164c22b857a96cb164c2bd4b5f801602a25a9c677187d2d467ad900b0a163fd25a7c5e90a55172605b85c901752d260118208968f138434b469b800e13bc0018615165907160e2869a9687140c27745418a82117259fc5430c850f8620783e08437086c0e94b3b8b22150c2dc85fa965b2cb41eb4b3988ca114a59aca1310a2117a599c301060e1ab2598c33f058d2cbe4fc8479098a117a596c3d913f213c2595c5bb0bf526561eb83d50a862652594c47d07a92c1e040880a852708d414943818b5e0e02400c01d10012ace5598dd280030ebc0004ab7875a2ada1bfc02906fd2a663078b06949f00745274367873a0d9a1acc62906b126ee4dd88528dcf182437347c18c261f0228bc6210a2d033e30a80ce85ff006417f4833801e20ca28cc61d0a3114d630e853480bb002c06a801900b904ce0dd81328afb195c60041f3842a15f415b8315049e09341378251153207ca214c4290f7d0ace0f682b303d1229e378824101620a0c1b488a6808f011c3ab4b278c1e045a454c26f03910b76393870c8393072445442838c46008c13f8d6105ba0a0a591c217194d0b0e00882c28ec7008c3b14b1d951a0eda0f2c60d03c928de0158a368463008c30f82308afb08543fe87fb21b244740f9857d16b12c6e582893b18912c563068604902f072440b4283848209fc1418d90962306241678884822b12ac08a4a3f804a28fa587c7270d1120268ae8808961702cc8384b0988ca102c7694b078e4e09ac3444b038e4e34d2580c2670e4e1a0a57fd11d05922bfc0e842319ac209fc058824104960c941188d8c910f0b6c6f74801932635a41148cef04be2c0a36fc05116010b8635986ab05721b7c86888870d81071e0e3880085070b84141821096070cc41d44b01875600020f2c61f03c91b9e37386aa95ff084c1044afb8de2090450d88a695ef196484c4af394961c9c59d4af18e4e1a02576c6591f952b8e3938ae295d719648394ae984d20c7c1264ae3849609e469a47e985a21fa2520ca4104990ace15c821305652b7e10b8a8e87430e848904a8f951e448418a824d049e094413781d122b2310a547c7fd0ff6436488e8a8f188507de10b915503ed16f62de824e8bb7176c6244a4b8e4e292c4f04acb88560ff2561c7270d65218e0c4886293a704c408447ad8f5a43424b5c18902a1250685a8659218d1ee60e487b88f7b0ae43de86b091df18844b547c1800a099c3e0456988fe15a422e48ad9f2219647c148078c421812392c6ed0e191c7e38f81d2862f274c4038317115a1874310872511de1d5483890670caa0b5410b90730e96208c4a049d38e4a3162403c8ad0c4a405c392c80711de07141d582bf01ce22b431286210c3a1d7c392882510da2b0c4e989411f221f8486149418ae630ac22f84611281274e7b1903f05a6274a561c65710323e0c3f090b0908f195c4128841108d201e40388ef158622b430e80e901ce3d347e187e11f412b0e31288ac915f0b4c4574a5183122a1c3b442af855e434a4b6c18914a21da236bc96d0dad21de36f8876950f1ec40854a7d86364522535c329009d293e6b48a4e94bb195485d43dd838e0f72527c993193608a4677820f03d60a6c1b888d50751211e231884683cb30e411581eb03ca07a24b5c6dd0dae25ac2014a01839244dc5004a4b8e1a0dbe1b786ec947b167c24c42c3858609943524a379ac209fc1964a01859e0e1461d874a93930b4444f49b18d661aac4bfc30d18c5251e0e390f491df22b44778316928325041dd48ef80a210fc4778fe31bea1d5432a9073058615cc76b845f078a25061f98c4c8eab01443aa48ef81ce196c21f83b111de19544a38f5b1ae225047c849478c4a196c21f83b1122e41047eb8ddb128330ac2b982c308be284c1f98499127f16a4275491780a20eac40048ef80a20eac1be886c862f01441d588ef062e4182477c8ad0c4a014407383ab0eaa195c40c88011f0522c632a8fca9073195c2318838915f3d3c1678fa2915b10fc30248a9859e43da438c469163d13060b888b081eb04bc07a443f898210fc62c485f81ce03a47a6485d842e0342260c61701ce072421f83ab115e3d6a21fc6170546130421f8ff48983130430b843f0c1e4022260c85d10be130242ec85d10bf014452e485d8c2e03a421f8f99087e185c42e8f1314ce3ffa42ec3ab087e185c7f180511281205e16789d2900f03a47d6444b8cae112a3dcc2cf128d1a2e20983828983185c260805101d210fc1d582a30c06001c7e78fd11f2636845338a051e16126c25484a314d6062403188ef220e1d84438826f0f8a45fc076824f020e0c54284868a8983185c26047a184de0b2464244c1898210fc48b8051087e18cc21f83ab0c06001c7ff8db910bd18ce0748f988983185c21f8a3c84e71194139444781d23e9a07bc13101ed10fe21f81c50756111c3d0860920cd11362098de0888f10fc223860f11521304565843f0982111c5439060888f130421f88ad038a0eac30181890eda1d843ee844d0c66205c223825103a2084c4bf860f202918ce22684c1087e2b2c830444d889a22b2260c43f14f911360e283ab10ba29ac0788870887f10fc16781c507561db415f84c0887f18cc21f860f207510fe31988ad087e11343dc860f1e811c0e2fd8be50a02) (q (ReplayFast.packedGroup 6 0x309e5ef8c269863140c2784c2981ce0e7c0de83910382000c333891302450f2e1e584f0984f434415b8315009e15cc15f839f07320e8c1c88dbf063635ea612c2bf1a6d307630f8a96867b039c2fa839f037a0e641c881c11806140c30a8cc307ae0f44163800300261ac409186d9067a0b9a60bcbc107ed304632c8e52981733d42078dd49807140c08745cb842a172a600c65515f91d961cf81c30746070400d89208d2b0e8c1c882850eca352a0d0c69503412ffe173802702492fde15f8da897c310846854bdf8eda200a5ccc3ab075e381a263ca95098d2b262fa85f9008610ea55cc39f07320e8c1c88ccf1a3210348d0434d907a0d3254fc1bd03822e6455c8a9f02062b225cccb99186e03fc5bb4b99820203f45cc4bdd954e11525edc13119d52f165e288db1c012f4e28583f6979f0b3c16a8df8979b127c6a74bcb893e34e25e2c8db1c12103c6714bc19c4e2ee624f8e3497670e943b64bb196ae2ea654a882e954f20f45794a558036016a4abc1c3037e255a3e9c3830fb91b6e24f8b568cfb0e7c1d18c1c874b0eb41d78e1a867b187c475407388c217e42f783b115aa19f403980e704a22ea41d885f5073e17e41d18391067a08ec17283a519b6355c6d28bb11b420b3c471843b1b5a103448243a587460e7c11d81c307320b1c1d28cd71ab61b6c6af87d3154e0afc0188a54874b0e7c1cc82c707560e941cf83a3047604c455388591b892a9e0df81c1042a2d645458aa70fba1f7c548433d838606f446f8bb103860eac12881bf0382216466f833d0fba2a5452f8b61117e07444128a9101de00cc5164bb187560e7c0de81bf0732070466d8d571a6e369407482c71af604c41be8189153620945488a889753001c00281c30382016c103c40514bd01ce039825108c2081c432c3ab0386070452f875d080a4474432806080a301445ee43e180a20f82237c05108dd1a2e028868a94a3014452843c580a20f12331c0510cc52d8602890f0925f0144497478780a21e1a3dbc0510f6d00060288000906f014441b4afd80a243d2440c05111012be60288d128ecf01443b347f180a21fc24f1c05113c50d36028834c93f701444fd476180a21d823aec0510eb92bce02891068ed301443b4486d80a221b2434c05110d119ee028915e80c7014403143f780a22bf2143c051050d081e1d885f90bde2b546dc40a1838606f446f85e70bf2045c25c407380a219f41d885f90bde2b541d5825108c2070c0de83f708ae081c33d8af30142237c68880731a7502866dc8ddb00a20eac12880a095e709441d885f90bde2b5433e83f708ae081c66f867b8cf6216466d467b8756118442c867a91a3014469c80731a19216602883ab10b119ee028839f038606f41cc83a3072234240398d3711be02e401080bd1b4222a46ab438380a22342103c67d07ee115c1d885f90bde2b54128846101060024103802b004a00a41c1867b180a336233dc051001200ac1d5867b21e62d646028d7e8cf730146bd438380a20e8c1cf823b0aae0eac33d87a91a6e355c3268189062a0e0c883824f22de09bc04e8031006645ca3d4c0510756070c0de81c107061d7488e8b5903a234e46ad8033006a0624517467b87561ea2103c26b075609440e181bd040e237c33d87a999b60e961d28cde8cf7014433d8af2840f081c028825119ea19ee33d80510756028233dc67b1b59081e67a8051040e15e41c180510756103471187a91c59081e6cb80510bf200242ab83ab07462bcc0138695040e093c18a867b12db35046b2864d80a225b2103c0510bf20ec42fa843b03fa081c1c188db0c121932579cdcf10f3103452f467d876216962fc85ef1946123a1fbc3b10bf217bc56a825107ee020c23081bd037e059c00485a508be013c1cc83910cfa0ca400483f51ba520ae2098e408cfb179c2fc84b88b4b117c24d81c3037a238c46f802119ea19f42d28dce8cfb19f46ab882b1ac919f633e85a51b5919f63e98215081a329c33bc2cf1bd10fde028845f093606f40df8167076217e42f78ad504a211841cf81c307320e8c136867d0cee2ea41fb88e311be008411d887919ae339c5d88afd0316142c67c487987460e7c11d804f0bce0e641c8887903162bcc194487987460e7c11d85f9076217d421d81bd037e236c5d98bad10f22d8457c8bdf028a35ea5d9cdb10fa637525d6c21d043236821fbcba908be126c1d584610c0a0fdc5b58bad17622ebc6a28c951a812ec66768c9519cd2ebe0288072975b347464a8d1897570e641c8832897530ec400b800896d7179c2fc861d097129862308a5e8ecb070c0de876494bf01441c1476d80a21db2526c05114c1236e46d8ced081a387a3b2cb6b0eca297c04d8a4c8ecb070c0de8764974b179c0e181bd0bf2008c5cfc4b101712e6e2ab8315009d088e1878222943f287c36c4635881e18d46a383e29727083c14e82109723080c5ba84b4971f15242a784ee971b15148664b8b8552038a0ebc1d703b61aca0ccc60d03310dce1b9812903550a662d9874d05324612568c0ed01e22b44614830b02752e2600d8122970f184c0f44b858c061a025c1c4d909212dee26d8490846b097c11a81e8949f18945274b758a0213c25b9c305184911de0c4894886030c0423b4b7197e608648de844c96df18743024b6d842a33540e94aab9556) (ReplayFast.packedGroup 6 0x7a41338d4891cb382421f831703d2099c71e48398af20142415c1c3037e1bf468a843f062e07a41338d2080a3070c0de81c1018623245228a3101fa014231ec1c3038201840ad839f07320e8c1c88cd71ab631a46808d2f0c7a08640618a588d2b00540e181c10af2018401785e70bf217bc1d18391050a092c56a8c2b096e1a54708882b19e918f60ad839f07320e8c1c88cd718d2104c6b14579873e070c1d181c1048608f400f800d00b500be1cf81c3037a0e8c0e088df005e006447485790c7a20e41f489209073070c0de802f003202dc1d1857904de23a424d88df073e07044728213047a003402d84051bb607d43f3915d16ae389a31ec579005e00640e181bd11be0e7c0df85f90bde0e8c302863d11ca2e7c11e8c2b0dfa32bc30c84988c7b18140de8579005e23a400c81c311be0e7c1d181c11066238c5cc863d001a08f403083e70c1e379c6f588391be12e6647181c1005e070c41986050af206f446f815b073e0e642fc85ef07460e445cc8d5b1ace31a46b1843f0a7225a411e82c71aae12446808217057e11945e14b99838606f446f88e3038200bc4198b99003202dc13781c91bb51c760ad8d708c7b00bc875843f1bcd15e601780190c922e7c0ad85f50bce15e431e861b000a14ac6e9463d8386070402d863d00b115e601780190c922e7c0e181c118561814475871d12d101c61938579009d00be017864900e12a5e30e8a968c9318745db4071838606f446f8ddb038606f446f8cf5005e009447180b700e2192254fc15b073e070c0de839103820b3c1728aa916ba295c07f803117920f9c482464982b60e7c1cc83a3072219246b38c691aae199e1d7876d0f3119261ef826f0cce1924717466784de199c6d78ce104a237ac1678a408ccf09bc324c1f507cb1f9c19ec3af0ed901c62fc83a30d2e0e7c121826f038606fc2f786fd00e2192424a8ddb07ca10140c7833d1c7a104c706433d880a063c5cc81c30382199c7178d1d08ce0cf40198797806a28d2333c4131c2119260e181bf0dfa17e42f782670c261a140f4801509210f961378e41043207d43f387851bc101c60ad839f07320e8c1c88d5b1ace31a41d78219067900be0ad8d71005e01c467a8a9f07ca186c4b1840d081e1e5c30243e599ea01c454f802f075a070c0de88df073e0e8c121866717661d840e181bd21b20f940fa849b0c912ece5e28abb18060f7a54fc02f157601c40e181bd11be056c1cf8391186e0b9454f4bad838606f446f815b073e0e441724abb8bea17e42208963087500be67a8071038606f446f815b0bea179c29587b70fce200c5d6802f179e3714532c2d31bbd00be5d681c3037a237c0178315049e09bc8698dda805f0e7c1c8815b05da00bc15b8df8805f070c0e0850b1892299455d8dc5005e1d2a5d6c1c3037a237c0ad8d751ab62eb4869826f049e30246af4bad838606f446f8ba982b635d46ad82d11abd2c6e0ad8d550a16366a038ccf5038606f446f815b0bce0e7c1c88dcf1aca0b946f482cf1636013c18a8ba903f209bc03880b69753056c6b28dcf059e32ec6e7839f07460e0c70089630486387c10c89750ed92c6e67a8b1b0fce15cc5d94b1b82b635940e181bd11be373c6f482cf0bea179c5f98e1f018e14ac7158b05163609bc40180b70eda001c6e983a4973f179c0e181bd0bf22e7a5b5c657128100f603285f50bf2004c01e4a55875a0cf619e81f49227070c0df800b0111056e0ad8df4916736243b2c1711a310f7e1ef8bad1ba9199e6058dce87bf085410c8db0867b1db43f34175829e1f14579415b82b605d471341a1979637420adc39f0bf217d419e8175034210e40ad866707be009c5e283ad037a0e440e087650a12049c16482e7198613d43b68a950fce20941dc8dcb1c122fcc67147658bf217d419e8175034210e40ad8667178a2ffa1efc5f90bea0cf40ba81a10872056c3338bc501ce0f7a333c1c3038229521efc1bd038230dc092415b838606f461488df037a0704073800302460b240ad86670a120cf40ba81a1075a0f7c2ba8765178a20da3b2c3ad0ec90f7e0de81c101ce000c09182c90cce14240d0833d02ea0f7c472800d0426305c61d43df875a2f145d483df1a9506860d08dd918511d960068c268b1f1db445942018c3e2c520d0c0e70012080419e81bd0382008448981270a121d94010815b0342009c1cc83910aea0ca42c74913804e0e7c1c880c705cd06860d0820181ce0e7c0e181bd0722070400d8b8900b20494119891283432dac073800901ce056c2b981750bf20cf42fa843b0342080427741a182b6039c1cf81bd0bf20e8c1c881c109c6049c092802722f206841734b6b82b615cc19e80e7073e06f41c881c10c3e186c173812702462e24100c50900421d920adc33d01ce13cc28485251842056c1008bb716d6117c3b2cbff07ee33d45dc840d1a790806073839f037a0e440e08b891bb20b9a0adc0e707320cf40ba85f5038606f42fc83a3038210e46218b890eca01846b48179040207ec302815b04953086073839f038606f41c881c10042237c6104c4382ea0cf45e280e7186e13ca41ac8350ff930f615f85e4987734dc61285e487bf2f041ef4c39837a06fc0b34c378a122ffe1d68836867b0cf42028503075a039c1cf81bd072207046618a95105e0f8c2848bff024d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f43dc8dd111be350c3b6880318920adc15a8e3905920afc3118cb50cfa36bc7188d1b1ad211a45ed85dc823b03a403240eb80ca082c70883ab01d6118c263863d023a344231ec1c3037e023431e826b04a236d44308df0898f01942e88e110e3a070c0df82c9098e0234135867d1be20b3c6eb44c78e3a344469082cf05a634346948623196903ae2e883ab038606f426388df12422414164876d10060ad433e8cff088a1c740de81bf01d6177233ec1c3037e023431e87970112091c001867c920b0eac48245dd8382070c51a81bd1542237c2f385f9012e12dc566420b80ca384410582c907561194482420b837a019470883ab08ca131c2e8871d037e2414490876d10060ad410580eb81fa03ac573420b838606f446f871d02b606fc0e08a93154228d4033810315622b3c123864f190a2ad41058211012a2b2400e8d410bba2b12263c4c712432a9c479490595e620f408e88f39bfa19644548452898f1c743dc8de50cb2131c454c1bd037e155c07481668ba306f40df8d50839f126c5ee411d97be0ada032c71d0bce070c0de83990bde0e44194804f0aae15ec22d824f093609bc0328de71b0a385c18d91491a7a237c8dc8dca80cb0e441cc83290bce17bc027857b049e09bc22d849b0e3a070c0de81c1075601946c180631a76237c4718dc51bd22adc52a8405081a084c0308cde80cb0e441cc83290bce17bc027857b049e09bc126845b0aae2414032811d075609bc22d849b124222a44e0411d84de126c0ad85f50bce0e7c0e181bd0bf20e8c1c888df12ea12e431e87970c4a00ac08b8609048a0dec08e820e80cb09bc2f385f907460e4403288f3039e18142e884b8839f0e641d181ce93831c7469c80631afd23ce1d588f2920b1c741d5845b0936070c0de8d9d00c624124bac71d1a0a29f467f4921875609bc47948a991521c72479c71d039223ca482cd5311be07246f248f3838606f446f8dda91cb09bc52a47d3838606fc3e9479780161e5c48948d18bf217bc30287771057183c24747d381121e5e03986a48d2b03a42ba8c388c7b06fc0e186fc87e3101408743c584a21f3a0bcc1c3037e0e641d1861100f609b2038c3a30722189401782850496179c31086ed0bea18741cf86d9006a0fc4301839900e21ab4355870d058e0784273800880e30e8c1c88625005e0a141278221049600d41f683e90c3a1c9c385845f04a217e42fa85ef09d613d42818443091e244c6928e111b2e29ec72440358c9200d412d839102b60e7c08e80350c4a18144e3802b005e056c2f3839f038617e41d181c1041e12dc10981790d2a0914016883300e235b46af8d630fa60342038c39f006a00ac312820f074618142f385f9138e00bc25b81790d2a0914038863d07891a563128d690c320e7c1d182450bf217bc3028613093230aa31ec02b0c4a083c109821104de271c24d825b038607044198d690d2a34ec6f383ab0c791a5616987970c7a1a546a747978756148470a4179873e070c0df83a30dfa01ec0bc82448c7b018c6bd80511b050f162f385f9006a271c017802b096e01c4312821104de126c12d850903820f146b4863d02621a6648089e28c7b334c6de8cd8878b00ac312820f0426084413789c70936096c284839f038606fc1d181c1048a20cc0bc85d7078a34ec6998cff184a05c458643c5878a360c6f383ab14a10f161e280630eda2b846bd43c587562fdc4e040518eda2b8201ac15b038607042bc8061006a014466f8cd719ba33b43f08cda80a3056c1cf839105ca00d42bc802f07be0f1431e805117521a5631085e70bf214841fd8401096e001c6e9463d8af20f7c0ad839f07220b9402888f31bea056c1cf839105ca0f7c31e8dd505a6377c20986210eee372a028c1c30382014231ec1c3037a0b3c54f8b5d14ae025c5e343c587be00bc0ad839f03860e440e08d391a5e0b9469d82cf00a3241452b8031155100d62bc802f02b60e7c0e181bf0bf217bc1c886fd0d2a000c41c83c500a2118424c84950c3201c40f4825105ca18f401a8d2f1a8a34ec10c82cf12ea33ea01ac15b037a00d46808d1d1a0a344410c8189059e2d7231ecd0d006a34e2028c18f0c7a01446e58d0d1bae104c2348a5e8c7b070c0e08d1d1c12351471e80c308d229b43cb8a5a80a318f40e0821900a2104c5ad4051843234f40288d14878b0e8c2fc800310721a640e181c100c233b441583c5031e338a41cc267170d0f160e181bf0dfa333c0018d3f19e20f14128861703d10f1623483ab02b617d40e083c515e6297c3c5807501da2b443178aac905700bc0e181c100c2334c66e815b19ae06fc37e839f037a17e42f78391092a01c466c82e519be06241678b7d16ba18bc5bb4695838606fc37e81c10af20184017815b037a17e42f783a30d2a00244158619031e07a4230825104ce1a6424a80711072234466b8cd319da333c66c818902e22bbc56d862f15c923460e181bf0dfa056c0e088d11a5e351467f8d33043204c40b88a8a91a3070c0df86fd02b600d46808d1d1a0a0864098818922e500d60e181c1175e030c46b88c9006a22f241cc1c3037e33746868d391ad6030c46088d09057070c0df86fd038215e4030863d105623944908a311072372c21f831703d2099c6eb4a3199c610fc18b81e904ce33c241cc2191071248669e843f062e) (ReplayFast.packedGroup 6 0x1962bd8a6a807b0bb434a82ed00ca00f4039848301de187447540ef81de0bb40328073090600f44718e11075603cc68e81951a8903ce07782ed00ca01cc241803d11c638441d584610d16131c20280f3032e070c0e0882c81e703bc708806508c21a2c1768073090600f447183ab01e6065e6678cd3032b05c407540f3800a131c2028e110e3a03bc01e83ab03860704030800d042615e44e3825b0936142407980630f422942079c06505da115c01e88e31c22118469b80f30fba1f7c5fd40f381a234ea077ce1105da019403984831a0a1c7401e88e31a6633241d58461038606f40d981bf03822a543b688250fba03cc66c801f040e018402d8213001a35ec1db83bb03a6219429b84f7066a0b040778a9104a62a245168197032a132c1da40f3807a384403284610d16363c30e82ed0aba01ce01e80651c2211842fc85ef09321e5c0398cd90d1619246c740739c2217bc2fc8065093201cc01e846114be0eac3b0917f117e1a94002800301e61a2c119409f8062027a119c4050e3a04c41ac818904650d66202871d038606f40e08107145e1424019840104b645cc30e8578846713d417688e300ca3514278861d08ae0ffa079c06508c20bb470880730bf217bc24c83ab0f2e00f447188bf09ea1d848bf86a5000a1c74669818901d603b4083850909dd00f60328e1100e617e42f780f309321e5c352803d11b6001470883ab00ca11840ad85f50bce14fc45f40f38e3a365c17680651c2201cc1d584830466123c309835903d2079c00682b919ce1d9409887690f4a03ca1acc48f05da019424182331b2e384423082130bba339c3458e1f0b4a08ac1ac8e2a8bbb38440328073075617d40e185f903820664006843900b600646a0876501d5123e1198d97073e0e8c6d685dd0c7a1694247823c8c7b081c6cb82330bba38440328461038607040308ce70d16169470f42079c22019423082068bbb384403284610386070471585dd0426123c6e78a5f042a2f8c67345dd9c220d64247c2ed00ca384403983ab02b6179c0e181bd0bf2093446f831512da12e43f743598e3a373c1c182d514e908ce6cb8e110756070c0e08359152a209424785dd0b4a18f420280610466070c0e0871d1c220eac54a882f104a18f4202806104261d8486c864f0192126c4748c571a7235ac075464f80ca384403985871bbd18f67088cbd00c9066600681988bbb365c1ac80c70bea1c7470883ab0eda200c0ad85e7073e06f40df83910a56131c2068cf90a160ba466f82d318922de40a18b208b4b0bb430d80650abb120c475448f9c220bb4032848308c2123c55c8a5e891f38441d582ed00ca120c1ac876d0fba2a54412846102b617d42f3848f000a0eec29fc4f5018e14ac277448f80ca384403983ab08c20e7c0e1839907460e440e081991a120edc202806100b6084c00c81d319fe2a44075435980ca38441d58461152a20946068a5f1c220eac57987c500ca118446d88bf09ea17e42fa843906b20bb40328e1100e61c74278855708ae23a46a289a712d50d660e181c1000a001c02d434d8816297a176c55d037a06fc2f785f900ca124429f848f06b20bb40b2831503863844039808700220e7c1cc8cb304de0b1c30285a5037a06fc2f785f900ca1244247835905da05941938e1108c237ac1a688f28b4b38441d5806508c21c740ad81c90eda22fc40184f5189213bc358864f0d96377a2aec5ef0bf220ac032453f8a7e019470880730bde17e4248848f0d4a1574468802f19660e8c1c88071007a236c30f82848abb17bc2fc80650922123c5d586f68ab30eac23088be8a7f17e42f7806509221e5c70844c79c222984032435980ca17d42f381c3037a06fc2fc85ef092216940bd8005010d0bb60b186f6843719543ce406580ca3842075c71d0ed21f1c075408d838606fc044406580ca30ac04641dd8c9a24ec031408d80ca02346cb81bd029706fc2f6408d8756019438e815b073e06f40df83910382023457987c5005e052c23281dd02e22b9c54980ff01fa459459e8b1f0c9e0bb20a5c71d1a8605c4075c18902962e6c07541dd87561d743c481dd1a6e350c87781711a9201d4128813283bb1c740de81bf031205c457341338c1e2c3a046c1c3037e14fc032802f03ba1c741d5839f038606f41cc83a3072207040468cc71a3633fc6848001031219343ae876d104a0a1c2ae8559223a200c6888c491a52031c1638d1d057e086c54d8a4701da04cc1dc408d80ca00bc0ee87d3011a131c1ac8dd91a89131e4ab871d075619342ab804f0cfa0b245f58a50811b070c0df808d04d6244c128802f0e3a0eac0de81c1098e06243ae911d0c7a17746d78cdb08c604c455045dd8bba216466f45dd82b62d643d484631ba1131e0ad8d431a6e352466984630f51077603284c707561d7488e8a95104a21040e181bf0bba34944ab808d04d60944489863d0afa077231eccf11b6a2d646eb45dd838606fc29f44c7838606fc263853f8dfa3492263c3ab062a1d843ae911d1a4a00bc1d581c3037e02343e98251049e000c1378db903aa074410984c7184a34ea263c71d00c62f043128c5d10c50bb636a82ec826714fc099420b89ea293208ec3a30722238c14240eb831229cc579406580ca03ac18a85d081d7384403281bd037e03ac08e81650d2a1c746f583ab0386)) (q (ReplayFast.packedGroup 6 0x22a401740eb915200c2053c61505e90286017803d037a06fc34a80e90bda30e40b28557062a00c41d6876d152a029c4018841014203ac07782b5057e140c4298dae81df00bc0748c390aae00c41d68a951082050424f876b08a903ae0188deb1bfa127c32c8454814f00bc0748c390aae00c401e869507b62e7c0018bf0814300bc0748c390aae00c41d681bd037e059418a85ed0d2a34ec6a18d530f6e196454a880311420ad43828841184a1c6422989f708ce3522032c0e9005d00c60188e27038200f40e188330a121c740ad85e7073e06f42fc839100ca03fc08080a100ea0b9452480a715ae065c04640a782b60e7c1c882e50746090c39080a6814301d414581c30bce06f42fc88df096d023630e916880e3180c1f483d480cb019403880758d2a00ba038c03d0a1201c40038b4280e300f42848ad7005e07040e188330bce17e42e88071096e0a2a038c02f0a1200f438e815b073e06f41d1839103820b9412180a7040e00540048163154a040c55e4065838200f40e188330a1200bc1cf81bd0746009405b8ad711be2eb42e88243048e029c10380598c322fb2018c02f0d2a00bc0de814b006100d63b68803189100c60188035074a386c7168d410cb22a544208bc108a900d601e871d02b60e7c0e18391038220cc01a83af17b637ac48585211c720ba41698698806b1c7401e802f01d2174418a876d100600d46f58c491c7214845a14035805e03a461c8af3107a395c0e0803d038620cc38e876d1006196422a84530936118401a8cdf18921ee467c807319b900d638e813113f60b2401a80591a7637145518521179d016638e82cf01fa34e42908aa2806b070401e81c31066056c1cf83a300560a2c3ad8b9d09c6214c1224031805e03a401e81410e3a070c0de81c1006200d4419802517b602e43b583af039d00d601e871d0262219c67340318e3a00c41d28ba51b9e19dc4f14031805e03a401e8b43038606f401280b907e6094a017c5e7073217bc1c8802f00ca016401e81bf038601ec0188d9b006a38ac1d680a1037a237c0d94031807a06fc0e1807b006201c402c85f502b6179c01a852b0e3a06f40df81c1116623c448c80ff127101c601a8031005e38b40388c011c4501c602c85f502b6179c01a852b007a11ec17d40318e3a365c28583f709360eb43b6803d037e070c03d802f08be116c650855708c200c401785ef073212d4579878b0eda01642fa815b0bce00d429581bf00e2394c0b88075169619843ce4071805e17bc1cc84b50bce0e4402c802f0cba17d40ad80350a5606fc0b88175169a1bd45a540319a56086c690402f80b200d4018802f1b122c6c038404f8c220f5a017c02f007a06fc0e1803100f600d438e81bd01d60624077808d009e1d9448c404f806200f40df81c300f603bc027808d811a1c72077c03d037e070c018807b00b200d471583ad014103ae38e803100b200d46a08d4f011b142c038c3f7093621ea018c035007a0e940388013011a1184246802f0062350c6a4865715f900c601a83a500b22a5442080311c7238ac727849f0cae1142018c71d006a0e94077876122fe1db440180eb152a210441785e70bf212cc02c85f502b614ac0188e1b1c46195c2298147189237a2018c71d038606f40e088490a16033406482d5118e22045518405034200c4675801d00b503be01a80590e3a366c6c48d8b1b2634cc285865713f9028669481951a9d01c601e8503006a0e9402c85f502b6179c295803d0e3a17e42f784ef000a04f4202802f009e1d8486f80cd16ae2f3471c404f806a362445980eb1a8100d601e80ef002a004c1c885e7073217bc01a8329009e15ec127824d14f205e465080a1023900d601e8071006a0f1c30240ef81de0e441cc804f05820ca207ec71d179e2992053c0fd014d03be2f385ef01de15ec160c07104a71ddc01e40ef8ae60e441cc832911c6056c02c839f05d20e8c12782850c4a00ac107800901de1812119c60507f2002207ec0fd0e39081e1ef8ced19b6085c66e40a78e3a06f40e080a681fb03f4081810122e503f638e81bd03822abc07e8b62832f009425b40ef854600f43058619073e070c1d181c1048a20cc7134059807a185402c82f5100e03bc0cb81b3875a00f40df81c300f61c741cc8391005e0ca4027824d049e155c128826f040e06cc6bf81c91b05081e38e8d11039234320d9c15b073e0e441728171075a2bcc3e2878b0e3a06f40df81c1029a01d4230845b09360fdc08185f6832f056c01e81bf038601ec1cf839105ca1c746f48dcf1b120b3c3b2892b038d03be71383a307220a142f383990bf20f6c25c824f17fa117a02cc03d05ea179c1cf83990bde0e8c1c880590af600bc142819701de005412782c70e161aca077c2f5007a01642f385ef0af6258c07785f907461a5c1c8802f050a0f6424a8b01007a17bc2fc83d9092a0e7c1cc82c7049619fc35940ef87460e442f385ef0af600bc142839f038606fc1cc86fd1966093c1638197063a1aca02cc03d05ea0e7c0e181bf0746070430289630c4203bc00986fd047a065c1eb84f11576001c02c41978a0600f2077c3910732013c194803d0bf20bd42f780ef092a03cc281803d0bf20e8c4b186970c0a18841cf81c303820f5c2788abb000e2c045f340f3800a0f2a077c03d0a062f42039c5210515) (q (ReplayFast.packedGroup 6 0x186450043e1875a0f821bbc421098d0be639382f882db185425940af80fe0c9c110800902da02bc1bb8d9488d7161426183b308d523ce73b8fe904323f32189c55506261b622f6c8f30bda3a0a479c215042e3a8a475c70b04050d261a48b0691d30bb42dc8013090e123a373c54509ae1474373859f02ad238e60691f91505068600981a091b7129c012841d07f9234623981568eaf0aac3ab435994862ca48a084d106b122ce3078ac28a53000c2dd85bf017d0dee62285290c421fac66180e70daa16d42ae837a81fb128c07e46758816033219fc33f0056189433a8b931165231e28d88bf89fe055a459c8d5029522a6429810f111b135c24a48658c2e140c429810f0d5615440bd40cb81960c02047c005010e1a7404748638c061ac2293c6210a4d216626884df01711c76205871d15051ea6252845a898f182c20083ff098e182c3d4437b805219a41bd8a330e6e039c29d85b5022a19e42b083c681e7185428183d101e60f5a09bc0e70a2a04dc09448558d2e2cdc1a1818490a3008489646dd8252319436e48438b32055a056c4d501591e063c087aa8f6b1ed4446483d8c4632ba416c5b90af520ae26d86848a0b0b5428248118be24622405c3ad02e91fbe0c3850902591fae00280030fa7188429087c189e613bc2018a330b761644334815686030cfc18047bf8b76133c0ab47bb853a0e741c782528f53170424747a18c16003c29a8b550f7609742a185990b82131c0ab479788421874305852108020fec001800717c21574279476b857e17521acc359077a15c422e476584f608221f8c40b0db503de00a8619108607a415c821301ee378427a83f08d6b032435a8c488abf13c427785610a26055a0b3c16d02ce0d0c40540ad815a03820fac6590abe1d9a01dc03b03e91d6e15480dc8e8b0b445f9468f881e1a3c435473d882e17dc05f41b182ce06c40b5471d8a12314c1dc411f823e05b203fcc7b0aee0e6c193807f02d50c7e126824b06460c7c38e4721a2ba1f7c58e8b568dfb15d437e84f2823b149408e8cc28dab148c36a471d84ee052a0a3c14709e51c1629085251ef91c0e23387668dfb15d422a84f08077026401d46d589e600a40a346d18ae613c210fc29f043d1b362f8854704b612e206fc29f01bd12de2dd84b68d8b0ca41b5824a8d4b18545e8469f89fe13ac34d83e708ba1bba34dc3d3000a13c234cc34502950d061a08645864a052a2d8c2ab0c8a268a21dc43b095e16c2203c5bf035d0d8e1b187eb080d06c61b681b08d2f26f40c046958b3219f626b81568cef136c075435b8ea60d6c37a85b30e79198630a83d08cbb146c07385b50b7e0492327cfc91e9a0b547d04643867e0dac0a5463d89f6055a2fdd14107be26d22fcc2d50a160422214c503085117de26a8b8a8beb093c6e683288bdf154426881568a4f149c20145eda07208747eb45e7933a103c20990448bbb0ebc57e45d1842a29522d2c1d523b60ee21b9c373035d168e825846520bd15e62dd85b08acb18941458a330b76055a2aec5bb0b2213ec1cc815702ca2d02032c125025a153c032455b8042068c092454180521b3229fc2a30c0914ee30e80290e6e16d429181b30a3216ec2628a330aca055a283c2cf0a0b434c27bcbd7021508be1d48008845b08b4117814a8997168c1a891a8898f133c21783d4898b13bc36884f28967140c01741a18c160f5424381a0805f13bc0178b2c891f00bc4ca4455805e2cfa229c02f166911460178642885300bc34d4425805e15021efc02f16750c060178300879700bc59743c7805e2aaa1dac02f0851079601781e4875300bc3e043a5805e252a1d1c02f14710e7e0178702873300bc5634391805e2aca1c3c02f0ab50dfe017838686c300bc3624359805e14121aac02f157d0a4e0178292865b00bc4cd42d7805e0b5a18ec02f13710bb601789f885cb00bc4dd42c1805e2632095c02f0255094e0178d90843700bc5074207805e0d520e7c02f1409070e017832c838300bc42a41bf805e2b7201fc02f007d06f60178424836700bc1bf41a1805e2b4a0cbc02f17e906560178be482f700bc3df4179805e13120b2c02f1729058e017885082b700bc4084157805e17ea0a5c02f0751051e0178603080616ec51984ef0cca14ea08ec60305c61a7c36e40fd88e6116a077c74d06c2055a075c07d0a0d029e1d5808987764404350407b805e18842c8852114662cac201407581be1d146724071824a0196182813e807b0dc405e4031805e039c00784230a460ff4200860300e20f5c2da8c15099e13ec595402f8bf206fc0de81c30bce17d401e802f00ca004c0448461091a03a42f6817b0aae00c41d68a95108201d422980a7182101d6032802f038606fc01e80130112118403d8087037a17b42fc85e70bea03a40bd855700620eb454a884100ea1db44018165062a09943e58dae814f00bc01e81bf0386019400985f90bce17d40de80e902f6155c01883ad152a210404484610cae114a03ac0ef005d0196032807501d6118401e871d075a2a54420876d100603f418a811d1bd631243dc8e39014e374208ec02f01d230e42ab81410ed6114a07ec5d1005d03ae075802e81df23cc6f540a1893e1142032c02f0d2a03f401883ad005e0284688871d038606f40df8d1b00ca0594077831519fe237c3dc8d0c81fb) (ReplayFast.packedGroup 6 0x22cc22e46c180ce11ec36088b308b2170434f81568d8311ec308806b09c61152035c06b07a119ce24284310a7b003c29e4297875a0ebc84c410982121ed436040678cb60ebc1d583ad0be214b42a285470a86152452c8611009e08141e8800f08f614447718e9b0a2a3df409889070d5619cc33f8895122223e4478829700ce23dc5c588bc94b31444452c3ad075641ea14fc51b213501260c088a501720a7c0244a558672164c2e7489d84ce2272522c50304c125b6308848909fe158c5e8495782ae065428f84f291e7210452245658c4a13bc2b284f28ea7255c4798753043a407a208c823082122ee22f88b38ad622ca445c96d08bd11fe23f847502ad1b0e16a8c5711161b0a1dbc8bb076d1d4e10a88f2844b0894113814a8ea337840988405184604223a7c7530e9e1d4465f43518daa1812134c6571de1060e0c1835104d21a1a4a0c9bd14ba250201fc279050200fc52a4a57803e06da527c14b063a0064523c0d70b91159601585648f2b1964436473d8e7a1e545344635843a18d24d4c49f053102a6043800d015106de04381b68ed7180c3b548b9804a46ca0dbc521028d05360da81b7029921ce32c90c28f3f21cc3cf83ab148e200c45c82bf13522d82523c3830f3d15fe3ee87e70afd2916412857c946b004c24383d2946307f41fd80250c3a007c2368242945f15244b6469986d61a624dac4db12d9253e01080be913f01f461746b7861604fa2c8c3030b2116a652184a50b51175e1c785d686ab021c1aa406d80da3f8a2d4c087228226d452185a90a9610ce256815680db28bc03684331fd2187c7e6443381ce253c0368433075a18cc44f8fd30c461adc802489f81ce021c002861b0c3e3f647a8850b17fe101451844339fe2187c7e7406d8c660504517894f03de01b47f88fe50c36039c7fb82eb05a2046444f8ebb02fa1db40b8892a80db28bc7f58633010e0014036850307b20f5c8a08479079613ac2ab85730ad6055c21990071d7a0c6c4054119810e450423e81189463140c1eb43a185a20e82517d0030c3e3f8c0738f5b0756071c7eb4a0589fa144c27546b79eb23fc435b850b05a6189c5288f11140327f4058849b0d6b0c5435a494fa0061874293c0870c0910fe003843f010e00141ff8527040e055c8cf8458924b107c28884008e7f030457a8ece8baf0aa42e4448b8bd2152417f813c88971954861443f883e2492151c48b07a505be109805c810f185421f80e7146a28bc502873f0fc2408c0738087075e28bc2258a450e7e28d44a78189057e072c0748603000e0a8c5238a01095206ac2eb408781d210fc7da8a310e7e28d415f844b148a293c21f8603000e00140c4876d15e62d843ee880322de0944068824d0496084c18a826f05620a1c04e82c902de05c4060820f010e3b0a39fc43f0e7d28c651a81c7149d253e0748a308a1b458c28644f7831213da028c21700a1175e2eb894e94ab190c1264a4988fe1142455c6171fcd1cfe30b8fea8897112c21f87632045112e51a8a05089610fc3f080e71ef1112e21f8a49075e28d407388ab0896185c39f4a4f81ce28ba524c43f0546299c8414a47887e420a151c43f054641ea522c43f1e5528e632b85dc946b10fc8264a31887e3ed2517c43f1ef128b61d7865710d9283e13e814a940b182450247f1800e03543f8836d016d281621f90889403180c00383ff0c06001c201845f05da116a4fec45f021a345c05849f9873a0e5413689e38d8a0932459c56102ad153635686b30a9a323a3b8c5930a6615ea398c1b70b121dc22c8c29d03f608ea1adc695077a1cc4012835a8acb164433485648d171194345473d843a074a21dc0210e790d6e2f1843a86670ccc1ad4299875a2ec20ddc1bb053122be45788b2815f15dc05745ed839617b2366c5510d9922be07d88ae8a77039c29d45658056159232ec0290cb904de00d813680ff001403f46a58a061a923b2c0230ec927060068a4e8ab703942ad4031803e00c24dec44516d526ee1b48c6e937313445c649b580262ca24d1c5bb16d108d600682348367039c0d948eb868a23aa3dfc5930f7d267607486fc8dab039c36a46958a961a5228bc01f0a2d11be1d6846e906f0ebc41b427784ee2d9a117c2d7045d224e00f88928b6300542d8818e92eb001c00283778c3a0dda42cc007000a02fc05c885912ea31da4cdc54702ad24761b6832890b3001c42c8c788edf0afc78944c9853e247214bc4c90c5e0a5c3b784149057127c85a44e189c220aa4cac2d105a63d8a1b1c53706c506be0d78e6c931b3acc1678ed8855b0ab45a3497589b60f52459cf4905a23d3a341c19509e506be10a8f1482c316fc1b68161035d16b62e1836e82c7133c3df816305b91026609836905cd0d1e51186ec837306e42d680ff08110b8616982e084c322cc341860f0e4e1aac186834704c2052c192870f049e0de401f496d8b2616e40ab496b821e0b1a341c60f0c0a04cc30787270d561a0c31b84d90d21255e4798e95042e39f24a5c6210a420fea49fc029146524861d58bb09227002c8844845804a1884422490b8c42148430283910dae17bc2b0893e8bdf148425484a30c42055c2f7854d0802001c2af490589b22d4a404c3ab0816198c404879c8fe3006406a85c88b6320e42d88d3e898f11943f8420d8056189410644b3802a)))) (q (q (ReplayFast.packedGroup 6 0x2fa20c6c503075e0eb40058ee31e5e042474d875b018623840c686150d661aac4bf8c650c8e22f41eb83d101da0d24460418d91c2022c033818d118203c407688cf117a0c2463341098a06002c084800f032107ee1d783ad1dc60f641eb802f09ae1254074859f0b423ee40b8894283230ebc1d685211dc63cbc382852500ce18545f883d7005e135c24a80e90b423ee4693818905c904261d783ad001614847718f2f0e0a149474d875b01860642005c3af07560eb400585210a3a144c084410b82ae1e04085860b088106861d783ad0a42147428983ab0213010c83a409f80261e041ba83d68087004c30a850317e21e0433e83d680170ebc1d6809f0212002c021836300aa3fbc2478111875a0ebc84d82131efa036e1d783ad20a20b4c61e40558a22148c28d84230216055c06d82231065010e04f81090016084c1d783ab0a1208a40218239210a3c9c80e8523003e3dd48d982d518ae13dc7d84043813e0424114800b075e0eb428486190f02300c2a284230862015402181791e5e426c81381572366171428f8fb91efa0624358826f0a0904261d783ab075a3a6c74985110a360fbc085810902ae121c0c741098a36068411f802b0216042204fc02d05e61c5c288851b0e22027c0858157090e063c11f802b0211042e00984ff0545042600985110a36055c0888a34813f1c4417987170a4600b41d783ab0a1242147ba9081013e000c008823f04461894098858d120e0424480862b03f61d5c488409f85e61c5c016809f00560fe48b2823e813f0ebc17983ab1e4e1c5c2918f75210a1c4428891b31a4e3ec40c4809f203a0b541758952813f25640168509138e163424d895302162dcc3d788f522de027a388c2f30e2e148c10983af0756142420283ef210a1dac7ba43ef87de146c2888013083a055c38887808e2f00b41d783ab075a41d4009842f0a8a11042438bf0885f0eb41d783ab20ea10bc247c0e702d910be1d783ad075641d4217852b0be21854247442f8b7203ca179c213075e0eac1d6871720ea426c009860b0f020bcc2818d0a85e70eac1d683af20ea0bcc2848405085e055c28f8f7d075e0eb4828873385a61cca3c0c4ff11111dae2c6873393a61e046f047178a360d8c0d0c4210341064611181908e23021c00446318c6228744f7862f130518c631889770c562602318c6310c5a27b2376c18912a51b0e38a85ad0e191ac60c4895f118a02644a64609883a0f5c1e880030c111a8e20e801f174627743018609899e2e82265c1570b72114223bc3d905da0f5a1bac43102ad0d66002808707ad0d1e1d683af1f723b8c0bf82e582e22462047c3470c09022e1728359075a0ebc1d5907501161ddc367808f01150d66172808b06b22edc1ba4379884203ca1bac08b05ca0d641d783ab06ea1ddc8404375811614842e186ed01160b941ac85210a461ccc284837506f2321430283af0756185445590851eea407410b86c286b314842e183af0756180c1f6861d0dda0e2c1c68c632106140c4b586b085cb0b941a3c087070d0b96302808b0d9e023e2e1834681170eac1d682e50116023c2b9838708ba1c3438b808701ce03a4272845f0902132c302845107e6151c2a48a0520fa41147b986b105a626ec48089d701da24aa047c08f06b231ec2bb86a30e190d6604786090c2e0eac04583af0472148c7ba8fb106b200ac00f8025047e1d4c69384771e4d0d661d783ab01163ec404788ab1196021c11c8521210a148c7ba82e50a1216341ac8f2712263a4c10e8c3d208d0d660c4810b0f561ec48bf911d0fca1ff4048901d0ed6411a047c08b07560ebc11c8521210a148c7ba851105ca1424047904705a619bc8d9802b003e04e41758e9302622402047c08b0472148c1ac808f075e0eac04582390a4242142918f750a12411c17084e30e190d661d783ab1f623dd411c801f004a3a4c3888d271e4e04c40c488f4811f132c39483af0756022c11c8521210a148c7ba82e500ce142482382d306b2094404780090cdf0ebc1d5800b00223a4c7f389d3057e1eb21acc3af075621841618fe681170b9403383af075a142421486150a06004c8d9835911122fc401783d708c2121c47480e70a8a055c28e851b053e425c8288f7d05c20b4c38c872b0116312418a871681170eb41d78fb90bfa1ff43fd917f10ea274c085866f1d360624128808b1e5d0b963da87d105ca1c343e885030c2a1ed417286ab0d660c342dc886516621c3a172c50300ce1ca4395888d05ca23ac1268a79049d2236352888d01e51f461b187b58ae611742b983cb0e1a1ca4033888e87971a941e580f286b3004c1ac41a98da6038c63b838f188d01a623c88d080cf019c03481a90a361ea623f872d88b6117425188b28d8318748bc458d87560ebc1699046835306a41b1c3af0756420a0d4c06900ce06a424284890a36055a0d4c0690c22019c28183d10842107428d852102ae1cb44d84191826222f20c1c3f30c0901a632d83af07560eb414b86c11bfe380c3da85eb097a282c23a8faf0f523c9422d845d1856134426984d509d2138c83f815d1dba060c44a806903520d8c46c88c511c2235c460858d032214dc3e8846a86c70eb41d58e03018605c44998937123224c40c8836280d3279c4698069125922561d583ad063641123dac29700ce22cc524829700ce) (q (ReplayFast.packedGroup 6 0x63408584cf09ae271c8118521211e0b5404285090dea1bcc22f80fb09b6133c2f185751f6a0f240848f2a8067136c26c84d7099e178c1d5818d010a036c04f800b1442267c4c089ed1406239c37a86f3006627a450b8247136e02640858e991e5603ec2ba801f0da5064626b8438810b021404585c31779021606d89a5010a241451240858116036c4d28193032202144a28455141a13c4076808701ce24540cec19d0d55064604580db134a064c5158191013e0eac1d681fb20fe1c6c005898708ae0bb42718a0913e6283425f862f0a6e076c20a41fb81b626940058987013e0eac0fd845705da28244f9862f03fa009460f908883fb18bc25f83ab075a227c47680330832203444186f883f7022c06d89a5032628ac005898707560eb42e78a19113e160447684cd08be0f9c4f98455006618bc50684190a6e076e41881a1909a13e20c8c3ab00ce027c84540db831a027c128824d04960dac06d810a831b229404fc47308f2004c0bc82ed08bd010e00982ed008611e40bc845e8087004c2a2804308820ef417683bf0782022c03383af075a42740c6851d02ae027c60a85a10b3e3b8c0fd80e91f7205c4355893d0d8e1bcc4a2418d875a0ebc1de82ed20a2022c84e83bf00ce426c618813d1362039c07484b51efa3ee41c58395068a0b4c18d82e91399010e00983bd0a8a146c29082a28027004c1ef80f28027010c1ac818d002611c20c6c067182a1252021c4710086117c459854706b216e42af8a2f0aea11f423c818d00d2043c005808b00ce0f340bf8191032626c20c8c3ad0322092c15086311fe23b9412b909e8323266447c80ed123d0636265800b00ce151c3298c87187e092a021c359182a019c021863f08e1010e22b83ca8017002c021818d0b8206440ec81a108f2115c0bc835909e10686021818d0b8206440ec800b034215140bc88b30d3d07662a188be8343010c0c783d113ba182c11f8043032206342e0800b00d21d8c25c4191831a002c021808b00ce1344267818f03221a6c1e88a3513ba15d430589f90c9606820c8c18d099e002c271845c831b022c033800b008606342a2854308be0644521860b0aea0d64087845b079a00244fc81a1053a07f411e41a184a6092c6e6838f04d906460058043031a17c42a2854308be15d4087808b00ce11dc2fd800f0c0a064411f81ff13f2306c1294191808606342a1800b0be2151422f84770aea17ec007810f0116019c60e89f904760e3c14e8252831b010c005818d08e6222a0c6c45b001501a6288851b00d2063428d851100d2128c1f388c711661a6a0c6c0fd116611620c1c3552259010e02188a502170eac2918f78821300943694043914a146c28880fb00161cb4021810b049e093414e8183074a26d422b818d0c060fe430e81090da60764236823c831b0a740e78a3f0c0a007c14281db071a08ea0c1c00b0a22114422f83f3027f149c5ba410b801603ec021808b00ce1444396851b06fe036c1c5838f0d8a09b40ed81d90212060c22f410989d208ca06dc5110e5a03ec28d8043035a04240458329072e036c6e641098b9e26d442d40db8a221cb414283a508a22dd402ac087022d010e288872d0a3603a42ba85cf08a216840d84037875a41ea005c36300ce002c2f485f10a8a150c01b863f0cc100de00585110a261514217400b806e13fc00580db006e13fc0218521084204f2005c00b008601543058619146e08fa021c03709fe17ac2ef810900aa084c03383af075a425c74d8f7d0a56042c77180431fde25443ec87830c2a13fc6f0840501b70d6460a83d08087043c42986e7088100de08480550016084c1d783ad0a12140c09f8e9b1efa00dc021810f10a61014243905102161474399829e808700dc00583af02120eb402a8503027e3df41098fef075e0eb406d8042806f0ebc08483ad00160154281813f1efa3a6c03390970426142477188a91fde25443ec878322fe06340ab84290c2a04c46f08037020e1014060818707a2133c05c418d875e0eb406dc51d01b60a7a09fc51b004a0e640ab8b9d17421074312810f047d0426281800b0042039c09f85eb225a002c010852501ce147c29180550212022c0338191186200542bd81a30246164421d413f8a4a039c28f81570c2a04f46188c150b2a45ec1e841118042452a02ac1090016003c0c68111229a0152088c00f0a8a150c2454055801604240c6805509fe231c0ab851d0221015602a83af075a08e409f8f7c831b003c00c843101b2016a09fc3af075a01547718067212e003c109813f1fde254412b87dd0f1a0ebc1d6861517e200bc23080e921da3ee209fc3af075a019c02a800f0452186481381fb0e32414416781d7056504461d783ad00aa019c088852b0a063fbc299885280ab002c00c810905fe068402a80d50a8a04fc29585c1158104262a483630212088c09fc51f008504261878549027e088c29283630212019c007850303210426291822280170d8c281818d0a361444084800b08421074151c157027b18544d8859f0b2a1a92005c18d001604f430a83d10006146c151849717390a8e0c6800b047218541e8810f0a3608fc24b89c6827b0d6408782391a160f4c11f8c15138e133c09e4239801e108c351835907a6305409e418d8212002c0338503031a003c0c8c61517e200bc1eb853301ce) (ReplayFast.packedGroup 6 0x427418d810b1686155c2c987490af6039c2df8f7d012e0624246888512aa259408088eb033a23d206fc09501360ef404c80bd00660ebc01b83ad01fe3cbc04284eb0ada13bc40884350aa6039c74d8f7d035604c4070409b817a04e204bc033075e0eb47dc80371e5e3b8c0bf834702e224d404b809b1182037c491414589ce0d6204cc0ff075e00cc1d68095090e3b8c26d84cf0bc617ac7dc80371e5e05fc0b889351182025c04c83471906248a05ec033012a019c04580bd002617ac2f184870af6223205ec09505da02f461840ff812a03fc0a284d70842010a0a2c033012a03fc28d808b002617ac2bd80f281ff03fc01b809502720efc1e08165021504e6067809481ff025407f80ce822b04c475040e1806e242447a818d013622f407088fc81ff02541458033006e04541d783bd083e108c0aa8007080604e431084eb0c82051479c82eb02b2062c16a895313b203fc480418b875e40447cf82d30dd905661d78f8282ab2d0c04a414580660ebc85c41158a46039c014811507fa0ef42774115899e12dc2da4095875e0eac0199082806f00cc1b183af00660eb484c8095006e133c012842100262b5a084c5990c79025601b84cf008602541de80f1095e107c0bd84ea81e300cc14b4095806e133c0218033075e0eb4078859909f60e6484c4037806600dc14b4085832a13aa01bc085012a236c4228025173a00dc201841f077e0ef421184ef09d6164c0bd81950b7e216424680ef81da1b641ca830d1b0103b643180ef0d5503ae0738b42817300840aa4085812a02f404280210172067c00940b9810a008428f8095017a022c01985eb09b630c40aa857a810b02e401983af010a3e0a05cc033075e4182042c095006602140128b9d0086135c26d89c70a120ebc05c80bb030e09bc2839032810b025428180ed01d6140c005806700660ebc1d685eb0bc617c424384d90a5622a40c58fef010a425474d8139043a04c447b40eb812a02f4075801281db02f40458067006603ac0098a350ee213c2075c2ed09e102f60458033075e0eb427484e501ce0d6407484d70a8a010c210843720a23ee474d909d1efa04e418d8131121a240c08488f1028a276c47a409580660ebc1d583ad20ea411c4228025210a025428480670a36148c2498f7505a619bc00488b909ca02f4369859f0d3902f61d783ab075a41d42918f750a122114842808705c102561d783ab00660eb483a8845210a009482380370516100c80e861d05a2420404a80e71eea1f847f38a4104ca0ea4249409589ae305427784910a9625a41ad4085801e056201bc02507f900ce01b8085006621ec60280ed07560eb405e80eb049e37341258329113e288c1b48095135e26cc4df894d1356233435f8103012e3cb477e8c451e490256019808501da00dc05e80eb0756301443d824f1b9a0ca41b4824b113e0eb408a89ff11ba257c4ea809502063c9477e8b2517f104560768037017a03ac1d5824b113e3cac04d8099118903ae05e8037010a093c0b0845e817b00dc04280eb017602f4010811481d700dc042887b180a03b41d583ad09b606944a780bf0006009400c80231f5e41fc74890451ee603ac80d831b059e0adc3fe90d90e962fcc109821520ee3f9430681e8834b00dc042887b180a04540d285f4822b093c68b845e806f03b41d58115006d063647a80971211038626d80e0822b021401980ed075604542f884d709b20fec1fe894b0c3a00940c6846d0db207e208ac033010a117c2b581db180a22cc0dc8115004a180c30e83fd22ea154427780e70352021464f887b0cd61aaa0dcc033010a0eac07681b907f60ff44a5861d08da001c0c68691131207e6318908883730214019828b0756117c2b58c05190622cc296887b0b26076c13780ed0d2a0ed42a88553043e1a440fc8127062a093456a829b032612743a9823f050a1d3c4648981123625ec4be8979129223dc1a984cd0b12025c0dc41f987564132093c3ab204607e416782c9024e3de20edc08503fa135c0ed83ab075a03b483d41fd87560eb40768033010a41ec0fdc01f07f9076e21588ba831b0a7451840ed810a11cc076845f027f13ec45940ed81da00cc042845f0ad6081c078c35909dd03b623c847308f611f40428c0510f603b40bf845f0cd615ac45984fb01e20c5409f824c81e313ec43d8c05031a266448f898f0d8a0a3c078898a831b13ec22f856b10f6301409fc61510ca1acc4fc8a2881df0d2c25a40ed84a20214019887b180a11cc23d847d075a117c10d824d0cd6155c45983150a5a13ec362832b06860a3c0778ecf1d760afc4e2892701da23fc2a980ce81df0eb407790551f763fcc0b882bf124d03be1d583ad0bfa095412b8ff91f2e3f746d58171029e250c49b89270f8a1f2438d84f905761ffc45087f3056e03bc3834085810a115c019810b8a0613aa042c085114904262d0867081b718842f786d6813f289c50886bf13bd021622b80330f9a00cc22b84a9099e055c2cc84ea80670634019808507e612a422b8511027e055a042c033031a144444540338756021406d809f011612f426784d709b204240c980332121042600583af075a25c44cf8997132216cc08540338066063426784d7097a0eac042809f00161484847873502120ebc1d68985140e27c4085c4a110961be2084c09f0756))) (q (ReplayFast.packedGroup 6 0xe7a1f3c5110f990efe1c380e7077e415c7bf87e121410efe2b983cb077e117424084611426117c1af82c708a213ac105907a858f180c27e86eb09d61aac43181790e560b1c1ce830911f50f2e1e5810a877f15cc0f78c2b08be284c1d583b58c4e058e50281630bbe1ca41cf86cf0e19058e0b184988757284c22f861b02020dbe0b484990e2a1c342ef836e874b039c1c342a782aa14ac042422385aa0d0a10ec2030f31040e1df81030c4610047d041039f923efc1d58f9915da0a9c7df83bf07ce0eac1fc8f9907fe040c1198fb48207100c576828721be040c07383b504460b4c42f41038c060e947ce840908260874081440983fa102475a43ab9f7e0efc1fc8401082a10647da83a7148a0eaa20cc4031f79105620183cf1f7910265af8e72880718947d0440187f23e640288fac87ff0fe47cc82171f5a30f41688fc887f30f9c7e143ef81ce255a1d2c40b052e07f40e2915d09ea1b6c277850914d20e921f5c50317450f9e1df861f07ce3e821c4c29b057e0e2414f43e7877e186c7e48f990fd23eb21efc291034e37221dfc777077d0f762ab810a87ab1e5c0d043d3804644b2174c50b05d10f3e12a882f05c24404205897301e10f36128825284830afc12043c987ee2fbc57c42a988162a7414c844914bd06fe0df88a684830a7c150911322861752023c8df04fe0904154804700110a9e0738fad04460b4c7a641bf804e09fc1538dcd037d0f063b18604877f3efc65a8f9907562a747da43b59f4e19d47a543b3893e1c021d2ceb7074a39d21d7c31706f10eb616983628757195c7e243a592d23c221c5c25105f50e16101887e86fb440414d437984aa23ca1bac2030fcd002e005879480a3002c028437380161c4a0bac00b02e90da600584b2806b002c01a43638016163a0eec00b03b90d56005864c838f002c0e341c9801607221a9c00b102d0d2600583dc868f002c3dc43438016294219dc00b128d0bfe00587c285f7002c5b042f380160df2176c00b19f50ba600589fa85cb002c3b042e180161d72159c00b15e50a8e00587688543002c436429f801621a214dc00b0d410a5e005879c850f002c33d425580162a52129c00b175d018e0058062847f002c19d423d80160a1a11dc00b17b103ce28180f3019e0f442dc8b648473108430584290a060de45ce89a307a108ce2818b43186204f441641a58016172a0d0c1a10349059610a81648143118c050422380161c8c7d6421f879e2c12101c00b0ed907fe2328c0c83fb11943b38c61072507e65998408825b0094096840083bf08540dc41db89ea09820ecc12313ea04a20e9c02b0011040e005886d0d42040c8a187d509ea1ef40e941b98016077a044c00b08d2022208ec623023a18120dac63510ee1cf20d5c00b07090696214810b05f624943df84028343148428d85110c2a140c09e860902ad067e312916482e705cc4118152825b04b41ff419d84ce29020c6c6170585062e18b8cac82ff158c5ba416988ba284c51e41658e961f9c3c287b30ea1056615f871e82ab133c42141478a46039c276405b82d2016a09cc5b9133504c623583b3083504b628883988207002c66540ab86e6049202ec0e901ce1bec02e82ff0bd21784111854f015617cc336410185ba171c52540f180162bf2009c42702ad002e005801306c5038625b84f2813f00a4073852307fa16d420e85bf117e13ba04ac34f0406117201bc68901e21a1a009c0370026038427e872c806f004c22d809501c2128c4598511006e04041d58013185603840e68095094622cc288806711220c54126829b0ad6322c2b080db09760ce412d82850716286c045809f142a25bc4f281031ef1027e045851104b614b400983ab0b2e027c09c8147025a27440988932828f0eac4eb8131126d04e61d589d91272050c4578fa4825b16dc0da8597075604b44e7893102631afc0a18fb6825b16143a683ab098606843be409f8e9a004c1d6895b12ca25644b08953123216bc26186bf0a1a1cc201bc013185602542b580e10ac2128c459851101b612ec0e683390aae019c096825b006e027c0b08c8a806f00dc4f589bf06d60ca4093c3970509027e288825b013e155401b83ab024e413204fc25b09de039c1758131013e1aec35c89d882630eac8278f2d1f6e3dec5889024825b1444080c3e907d601c430240ff8abe15ac27840f18c0e3532070c01307560eb422d845d0ac241ec06fc6150a060bec0bc83d0817b1294219409b827e1172038c087028d00de1d783ab0016420c005826f00260eac1d6907b012a155c2b085730aea0ce47958071094622cc28880db211e093c6e68161209a0c541d58fb5075a41ec01b83291ef20da4045c0e72251002e005808b0026025c17d817908b50266002808707a9025e2b0869f08b1002e0058296812b004c22e40718026116a005c08b083a004c00582fb002601c428d852103b20a8a045c0130c2a140c1e8407189f6107c1ac83d107a6000c332406780d20bea021c0710259002e009860b084218741e883d500062e7456b86690016257426988c680671864681401381e2025401980670116002c2908511002613644ae85eb0c2a140c0778608806700cc0748154802702540218421002500de0c482d3110900ce01983af075a03fc05e809501360ef482883bf01323ee401b8f2f01be) (q (ReplayFast.packedGroup 6 0x6c03d81150286330c2818f2a8287080c3f38143112e05320b1c00f0c2219cc4b6802f02b313ec1f7414d9cde39843648c5a82873c5c3f48f2c822b00ec00d8255104a045466184f50772102c79e41158036023203dc01b00f6045404689631e5504561bc808d0c3645e47a0408d9e861fa4790407b803601b478d82bf0862031c79d403b803601b401d807b042a00b40a0808d0286080c3ee80d1042a0b943c181151df63c74290844d16863c5a0a1c0290b6a148c2b684ef01560194531838d080d023603d8215152e1b0429d808d04061f740a180d11e2d050e10187dd06f2034478f408d9dfe207478d407b82c6085410187e70e96031c1fc90568077006c036803b1cca398403d86c91cd21f8472f837b151e39ba03dce67152e1b0473183791cd500ee00d803b001e32b4799403b803601b401d8f251e2e01ec15f8f2d05a20d4c8688efd0ff614ec88e885d1e5100ee046801b0076058c00f82fd1e420afc0a183531e05050e15f81410b6a148c2b684ef015613d409782731d56085c0ac41159e463c7477d8107842e028e1ba8c56811b006c3248f328077006c0368f2f003601b403d8f3b1e360afc16885e5042e192479b401b8076006c04680a3042a080c57040a380a23a8a046c41b0077006c036808d020e028c17290d90f060bcc41784711d3e00ec4b19082820f023400d806d020e0a8c44087c70a1213cc2ab814d066e210424f88810a1213cc2ab844f08c20f2432b82030fba0b9486c83db0c5201e474782150ba22d640d2874b04e2094419a838106ba41ac8bc86070d0a1a2431b87091955041e0369060811b006c036808d0916041c54b86c1018e0bcc17290d9022a43141bc908e822b316c51682151d49041e3f490a90c3645e408385090a4a121c7bf41079686428c1bc907a811b006c036808d20ae09543608a2d20d5023684c861d0a7604540a181dd03120a8c3d8810709de13cc3e08003208e182c2ae808c83bb3e143cb8f74822b14ec30e814303e2062412a82a3104a1ec408384ef09e613d42ab83b9080a0fec24d81dc820f14242908115020d07c629d80c71f09050e7b582e521b2315c10a8e8a81f3455440283a080370ed4204806d00361004051c49f1102142427784f504061f7417287910546444c3d282bf01a203e41b182b5028607c405144018fd2100403d8051214112462ab852e8803014486043e7857e1de4055401b85e6210400d849f11020f24284865709e6155c22784610d7a0efc0638bb7211e1004862401b8036031c3f48f8f090e142429a83e7176d006e29d801b05fa031c159878b0fd20f9c775917921de42921dac40900da122c1da448f9f061dfc858448b818e11c63f490b888db0afc1b1440980da1024830849f08da11c4440850909e608742ab81dd1ed911c600d82fd20c211b424f8337079222044d488410cae142420284f30aae113c2308b09209a14f4835446d893e11b4440850909e6155c0ee8f7088db006c17e849f066e2204420850909e6155c22784610d7a41342328ed6832b19cc27d81948813102420d44519ee2315c838441b843a419a03dc01f0a5e148428b807b09dd102620487a120ad1026016806d08360954159878b20ae14ec36085350a12148422888f321de1022228cf6f044641b220dd0510a7614d428485211ed6088c83144099d0e334476640a18cae02821f9c6571e810ed602890b082c70874798408f86ea1d12036c57300da117423e8387011e058c2388fea82c70e1c073846b011e3f740e38f5480db15cc0b1845f070e021c302845d142605e42e781ef011e01b431483b482c7058c0478633070d058e1f98337105e106c1f9846d011e0e1c0b184710c023fb42288f0c87e70fcc1c381798ae605e21f9c08f0ae611b41709101070e021c0738c2b08be18142308409077613d4275850907e63c3c7aa8487859e0d0a23bc5c107e612e2238c73b023111b60478fe285b30b64170446b870e104e043846a82f3117c22e841308f20d640bc84ea88d70e7c30240818302020434b446385b2209a22cc2d10691115e6db814b063a2d9a22ac42b02f510ee54682988813023c7f543ff80523d6a1d5c02101750dfe2068720858f187451f411980da14fa047c1ef011e0f6c1d5811906fe15cc1c3853f058e281431342c78ae6117c1af85f10bd20b1a1bfc3ff08b6117c2b8837e87ff12b405e837f0acd04661d5808f0876115408c407d80b601f41ff4119870e046410e8409211111561c38119070e021c05983bf0812423a228c2cf13921ecc424443b8756023c1c38573023230ac22f8a1308c20f6c25c843b0b82313221dca4d209910e68ae857e886f1b944b444358ae60f2a210c0bd08bd0eae0478421011e0f6c0f783ab0ae60e1c615845f14260ed429f44338afe3a9a210c387010e1082218c2d106c5106e1c38087083510be101879288430cdc417841b8ae630ac20982ee8833186c20ac53f070d104e239859908f6066a01dc2150e02103401d44098ae630ac22f846109360fde5268c4f07ed100e28582228757023c2b9838718560eac29f41638ae614fc6158a1302c6117a200c60304c21c9c27a8a4d08c204cc5c282510c6e310417d43ff8992092a1fcc2d11e690f9e30d90a88787293c18e83c2877f080c4e4408f811e0efc1cfc57307ce117c50983f30952) (ReplayFast.packedGroup 6 0xed627983b509dd11c6228843286fb0df41dc446d85a20672228c38101a20dd41a383150bb2113210fc267043d0dd60688375003611c431083511eb61484310801b067a1f9c7f182cf08da3fac3cb89c308a111b619e87e70c42006c167846d0d8218148018a5717e639e2238c0d106ea006c80580d106ea006c19e87e710060e847f1446d875e4022228ce7917e6400a227c65921951136222894101e110e61d78fe086eb0e04068837500a211321bac43901e2195c1ba444d81e210fe32c900c8873187443980f08867111445680f0880f19647a24401890a0f421dac4f50aae2be414d849b22021f8c1fe409f8aa602aa021c55d09f6027c02140d181a200ac1da81b705e90ed6068819f01a20ed42038b270801101e59384070805106e0e1840984de018a203cb2701e218941a8802b088a195c08b90c51f1601ec03882d30327064c0814403947241aa200c3f30bb90fe60db86048003000400543b581a228e412a83b487d700448d943e7801641ba1dac00b164e431a1c0caeb01e106f6310916481a30e041da838101a20ebc30b83b1088a40ec39381bd04c227dc28082c317050dce137825984ce092a068cfd7202e096419e87dd0c4219240d08cb506e60ebc068860514ae1d4a1b9c64907ce188415f83731d02295c30243e78c42068465a901f075e40da12cc38104b20ed612a8a2d20460d0e522903a84b30d0c78a41618a4616d40458c4b04b2058438743439fae405c1c08a9d0cae40fc1f385090a460ed422283431ec10f9e15187a507d6312c07380290b6a13bc2b684f507cd0fae08a8f62876b0984271807e868701ec169834302050e0609480f086ef00541bb437b8f120b821bac79f0c09064e28483428263130c098404980420122079c61501e502560c9809481db180c076413d8a0604f214ec29d0bad0d76310843e86b7021c42c416381ce058a035c47300d50d4e2a5835a866b178436643278b7215e217ec60f16010bee054880085db18541f5409788f2025a00dc1cb00350ac631281a082531964820411585a611b2070c2d305fd02ce29191b5127e038201dc02b174e2e7428d8531092e037a00dc21d016600ec00d820305c21e8c15882bf086204547c480210d1a0b248608525198604a427a8778856302cc101821d0076039c15881151f110ac615f80b2822b0b3c08a407b81d201ea06bc0d7082d02ce059803b0cce419a0acc5b50ac6148c46d81588167087405940cd884e0ff2059c03b00da4172057c657211500ee05780b30076071c059403b81ce00ea059c0af010e039c15880b3000e001419b82e5040620bc8bf90d90afe316483884511d1e033445a85f8856302bc00d806d056203a408142b1810e02cc003814101ce2dbc158905905aa0b9417090d90f12434c62b826f042a092c1278e8904a20c943f8873f0b910ac60738f68855f417c18b9046822b1f743f38803022a0ac2139c7b7100509c632b8ea483b70b444c64197857e2db2057c07b015d050e34b859d10a901260d18048815f02bc30580b30036219c10187e71006050c1d08432828715fc74740af80da040c00d80af0286080c0cb857f1d31065e10187e71006065c170878912d2076c1d080c7211d076e76690ef2095065e30380b3209a0e848474143a08e18a415f8431119602cc84240af832e01b4081801b028602bc314837904061f9c40181db1d1e0e843cf80b31d4d076e10188030fce0de4314896903b60e843cf80b31dee431415f81fd84c213d413941dba0d63b5c23281db1499050e05781fd1d161fa40638ea0815f15fc05787df028507f64b481fd05c21e2413882bf0fd20bec1578257018e3bca157c6290f3e02cc85b42719da2130482f41fd8c0e45e4059820305c21f9c40187a303fa0e8415f8ef303b644920fec2e10f46181c76882610e4e06f427a8637188244920f8c261026613d42ac41bd84c21c9c27a85590d01065e00d81970c3a05fc0de812c832f065c74e81a5840615fa0cbc01b032e41ec00d8197003601b408181a520ae25a40f8821703fa0de477342178cae428a0f8c26109ea3ba415f827283bb0afc1c541b584aa21042328b3918c229320d2c06d0c9242620cbc61d04ba10b429a84a7025a14840cb85630b361b0a08fc2bf10c243441288803049a1e9c3e48315224a31840a74115862a0934127825104de0aba057c43910dd006e036801b020603a4046c06d003601ec081407f93c216b416e407b8aee312c03f8327015e047c004401b80da006c03d80e7022a106c0038005011a080c40181a5043a0afc78082cf039224ec15841a5843a26a420282e522fe07bc7c482cf03120bb40828213025e017c2f64115803601ec0d2821d0fd204520d2c07b0835045685090c1010e201a046c21d216101ee08a807b0036021c073806d034a06d4059808c836b080c401803b125e0b3c13782bf11220ac201dc087057e10c401d41a587b6021c07382f1034a3bec5e98b0a834b021c62c84031615045603d801b010e039c08a87f516de3dfa08ac255000e415c4ba86c10c3a4134423906a80f701b400d808720c202cc238403b81663e3a00dc01b0076045403d814d042a080c3ee81a50c2a2d0c2818509036a034478e41a59e52213c78b414d881a09545ff88250287142462985cc822b006c08a807b1e063c843f08f3c822b))))) (q (q (q (ReplayFast.packedGroup 6 0xa436a809f112619e400480ab035e319431284ef171e027453887a9012a1ab201ac03500620fd4068800300aa00ec04e82671f5a3f147d08fcb0c9e19541a4403580620fd40688003028200d429180e70052224c0048679035e02ac3128c65171e13bc04e86b70f52052464e4035800603440a08055013a099c1328251021200d40628f711f1e0efc7b140c5818a41ac80b86550675031618d81f3068e3b2481e831708d2224c1298e84806b015417580d120e63e4401a90ca813b092c126836b024e1b1201ac3bf05a606240a080d10062000c6f1817b04de018c01a83ad05660b9424d831522de45fc22f845b049a1d0c04e81050ad619044828267012a3b2c17b8bbd16fe2df40628333170105ee12783150069042602a9023209a0efc847410387fa15ac22a40d188d600c204fc5750b6901ce0d7893f0e6e15044e081e5088612a404f402b8fd61484310800300560794039825b036e23bc51989c1066a110a01dc99d006300c401d90b9037a000a01dc03120c20efc01d407184d23bba02ac19f000500ee0188003033e40ca001c00300760154038899d01f63d6c0368f99201a10247f140718206015601d8003003601544ce823900ce11e423d80db00d2006c066401f80ce01a407e801f001e108c0fd807107ae12a40844055800600c406890b9000600c402a80eb8a4603aa09fc0e9022b18540d08503168604f4288851b07da055c20080ee820700c47ff403b8006040c01d806900ce02cc81f80db80d2019c23e808d08f203f406d835d12960ef407f4103800600ec4ce806900ce11f404680b301f63e84820901703e63d8a07dc06901fa039c2da813f09dd033630a81a10a06033c20f80ee8167096c14584a9040d02360bc8dd28077000c01d803120660ac40014055a0c204547c1403b806200ec8194003811a3c8404680550062000c8308f71133a00140664003811a01543f58fe320e2000c1118fad0062267483040038062418480b899d1f5a1894001833d039d023602a8005006202cc79c808d02063c0a046c0b300aa00140188f39070e3d1404683d5133a3c22046c05501660014001862500623ce404681ce816701543f58005006202cc7ff900b01f63d6c081c99d019b033421240fb80623ffc1c3900d03e626747cc40b380aa1fac00280fb0166040c0bd861d133a10940c980cd8ad6158400280030199064e10e8f8882f71fac0d783bf1f1d040e02a8003000a1fac07d80b3020618944ce84251ec615842b580cd8a4602ac5c788b306c2005c25180cc8207015407d8003000a1fac059817b035e3d8c0c98575039a0e8c50984a90205064e00181c91e9905ee0028387208206c47c840b380623e0c85c80b30c3a18948588adf206503ee02a87eb000a064c1c380fb0fd2432c204817a81f7064c02a80fb000a0e1c3f58003219640fc31281c902f726747e440fb80aa064c07d81f307f600141d1808d8952128c04640fb80aa00140c9838700064104312838701f60e8c24d84a30952106c0bd8fca832700c40e98055006218940c98391164e25021c8c0030481064e3f590b905a6064a0d8c625035d064e002807b032615920d7c0050006148c49f85410e6e12a42da8575013e22ca0bdc575039a040e0d885a1078e055c28884ec811b1594288872d182a055a02ac08d020601540d7904d1fc6405c0bd8c5907223dc20bdcf2102f6021c0748fad0446201c838417b81f641cc790817b1f5a15d400483930caa301483584a915d215a41af8185036105ee111817b20e1088e10187e705aa088c62b80910a12085483385351d1d0fd6310852702f506be02a8103011a06bc8068fd707ea3d6c1ff914a87eb0fd407484091f310fd60bd83b5877e402a0f9c31b006906be02a8103011a06bc07380e903e60ed43fa837510bd0ed61ba8fa083e741041da8f90835f07cc0d783911e0506be78a82cf0012007c0d7885687ab102478a41f387aa0fd44ce81f308260e447a6441386360a8c8899121001205ec0148f8e83e70b3c2048009003e07cc73a440986360d1a1fac3f507f726747d043f586360fd41c88f6287eb00d41aa8491207d0f5682083b507223e421dac2e521b21dfc32490c2872715d40e68461072613d427683f5180905ee31085210a5e242c277856b08b60fec63f817a872300a400441c98636080c0e44375857e0c6c1c2433d8386126c2044103811a00c419e80e9020641847ff82a3222642ec1b9c31b0f950cf60189061067a015401881d2867b00c400480291f05074e0e3903283930afc4b3405580aa074a046c08d08260e1c04641178ae618940158117036e021c1c886d10fda1b0a046c08d00aa0722046c03103a63ffc018808d2065072601880e704061f9c0438b6f039107e67ab801b1ebd07268199061091e3ffa0b0c3150475034631083d4808700341174031806218848b28374806300c41ba80d103de0cf40b080431f1e0724838404388da010c7b841618c261c9c0fc816083930dcc0e4433d81a203c432b906b218a0cf44e4408587da02121a8d06517e63a32142c28504b1087e00a82670b6220e48e582ab1a59010e19e87e7043d00c622880310c420d44219403186ea11c40188043209a010c57584710052039c29183b480871134068837501e211b422740318daa00a40738523002a00c42798043005d) (ReplayFast.packedGroup 6 0x1b5427e83ef07320ff420284dd09ae2bc41be80318cae40ea008c00b01ce000c012852309de056427985630aae15940d987d30daa13f41f7839907fa109c26e84d715e2408c00d8feb0ee6423c05780111dbe1c0c8434011a09a1d9c15091550e8a004474b401fa05e39fc7e8901d010a1aa2005c003004a002c31083f880272a1c151401188ce396a005c01320e2002c00f8003146e0094009803106ee0bb400a8011001208bc80b80351ed628e44094035800600941bb803520ba00ec745403585aa000c00a88b9004a0ddc01a805704060b9415982e10fce1e0c3c587a317e60d447d4846701ee094487640579da600ee10c80a2806b09c42ee4031801600ec009800b000628dc1758031006a019c00f80571ed60b5405540578006002c0098a3705d600c401a806700ae01a4133824b04de020c7b68e711d5e054c232841081070f94582406980ae3dc483382d5075e2dc474640579ece3a1c82482d500ad019e00f8003001a22e41178493209a062c7b78fab1daa0b540b885a302fa2c7a01ac01f2022403c76080351cf61a2c01d9012806b00340c5822f202900c6001802500531dcc04382c28017004c83880131fc6002c01880350026418400d83808017004c014800b00ce4184001802509560ce42e7856b180a230c0d44067a0c2000c176802509560ce42e78a550ad6301424c80d90da5002e009800b1ee1015e1f28bf28017004c01a80a500263dc4005800305da00d40098fe305aa111400d894100ce4132005c02905da00d4009904d1ee210e416a805720ce006c16a80911646455412b800b1db5015e00d906503ee0f9a014c0350026000c012808300d2015c014818320c1015e00180250c3a015c7ef8f6b1d160b540b240298026020c0348f71006a000c00982d5005202ae745904716e24172034c00305da244c0748069055d020e01a801301063dc40098035014b3f8c16a84450026006c4a081df1d1d020e222800305da244c07485d30df610b40418f6f062e3d9a041c083062e3f84083906481073f6c083904880d312ac21b40358006004c034901680230fac008877304ca021c0f4803503d9007e018801e8027020c00981c71f1d007e0018025095628fc19c85cf14aa007a041c013000601a481f403b8c3a2c52009c6490025007e2b58603133a1b4c161801f09b61262009c01305a200ec04180f90062290412882670542218404fc43f1ffd020e001803b010600a44a0408388b2004e001806900263d8a015c2b5014a08fa009c00300760b4c0098a3700620234015808302c21762018c003004a12ac6028030811b04a48194083800628dc169823b03560c5437b824d04a2020c0148085857e3f42041c2970fbe0a843c782d303560afc75c8465116d004e169800300760094015808d002628dc0398083062e00243b9823b03560c5415c824d04c6078c5c882970fbe000c35984f509fa140404483bb073205dc7624083800640c4014c4ab147e30140144013811a00ac001803b00d2004c039d03b0caa4102009c3b105a606ac15c82a1228608ec18a8003004a09341278251050201cc18b80090026005c04183392065004e001891314f20e541a789890d5a1abc3018501002501ce0428072811b00ac01d89bd0ea901ce81b8fd510d63a02034c62515f500ae01d800300d204fc0154069946e408a01dc00308d601ec51b82eb00e60b440e3803b011a07e47df9165031a3ac40be817100d23ac41d88f81092621c2046c073038e0234168819d00e6071c00d8f5a8077000c51b846b013e07e401d8f74813f0b44046819d003629147a9408d9f16195c22c4073800628dc0398f63000628dc235903305a6000c51b9039011a3a0c345838314723b1c40185db207502360018a3708d6023481d809f00863f5a04fc86104a22b8c65a408d862e206429c81ab057e3f5a042c2b9057e3f548b28293001a3202039c003146e408c0018a3708d603c440c834280d3099c571406784ba10b424d84c7037205bc76b4057858e000a01dc6190a06068400a810f13421074042401f8006009425580fd003e173c0c1856b035100ae00182ed0c2a0684015811501e600141f483ed17e2042c8cf857b019a16fc246835a806b0a7461a403188b6173c64f84750ad622cc0d48511159500ae0018029147d004e0018025002500a600180250956173c52a845b073e15ac36984db1166144427e83fd085615440d48c9f01d9004e3e0851b0a22000c009812c800700ac01a8031013e03ec36a802901ce148c001861d185a14640d7893f0a8219e445980ab028e29c402b81ea806b00ac01a80e700521f4c01880030a46374c04f80fb013a224c0048267012a19e40f080ab0626327201ac031013e03ec36a802901ce148c001862500e500ae01883f5005600d401d8f08805700d479080350056000c7a18f151e0626540688f4501c206747a0402b806a00ec78480351e4200d4018811700ce00ac3128f431e063d1416982ff196a3d02033c0690166019a01ac031000600d44ce806900ce03ec23e847b016602340628fa11f963eb47a68fc50caa0da2062c031006a03ec00f806900ce02cc23e808d08c2036c001821b04a2080c15988030f1603140828e8f04a63b5a082c31b056e26548768ef6818b432c8208055877e41ca01ac0310006034401a852301ce)) (q (ReplayFast.packedGroup 6 0x187c84186030a06037c27784eb17aa03a42c9857b0bc203ba06fc5030c0604f406bc0e101dd012603b80db1282008c07c800315f6012406f4077800601dc7fa40cb804608b410480cb0fe2045c13640cb85b6046c06b814a815702ac13f80b1064a3734141876304621c9c06540ab84fe02c41928457020a1d8c118872716661ab40558b48825f42e432b90c4825b085c84c4127815e420a092c2711d3d0466011822d00c20a5410440cb804608b410480cb0a99045e011827b148d045623288788227103421d8878820f09fc01180b104960c541288106821b09fc15f80b1062a0f14125410984e60ada083c29b15fe08ea05ac27f021a237c26a80b4820b0c441838b4881fb09fc011861f0162373407e4103a0c242e46078f8281ff09fc0118c97049e0f046e6861f01fb0ca41c6838f06620db443e40fb84e60dca009c50b17a62b6400940f98482411a06bc27b01ad02d601180b70bee038c5dd8b4881570c24122815b05560be2051c477041613aa034c0e700d1024613f824b01620c94011807b070e30ac07386770b91019e073806681170e1c2d48178810b02d40b34083800603ca01ac035010a3f5a01ac03501ce3d6c7f1807700f63e64172917f0f6e200c04382f50106402c0518f12810b00d40738f5b0f6e228c7f14083806a039c7ad80871fc60bd405889ad201500d67f180091ffe00d478982f3105e020c7f583792012022c40d808f0109022e0048fff07e2400a041cfe3010630744b18085876a3f5a041c0351e2601dc7f182f3105e00247ff849f200620a41e483e10a12195c73c84f309de065480440359fc600247ff80351fd6020c7eb8337077e0de441788252016402440d871d2005020e7f5807700123ffc11883cf200500d67f188671cf20b9415190d9222600d47eb83a12016258c801840f07c22fcc10c815309360b3c16c826f1eb603041d5403590ce39e403b807b1f320f4c0588c1d1d7e0c5401a900280ef0024042404b80ee068c045808280130f6c004838700da10d4615853f0232039c7eb8feb08c2188c5a888e2801303e47f1900d0012021c07480e71f323d6c0258fd703e60bd4805404b81ce3d6c48b8fe2801300247eb8fe30096071c7ad404b80123f5c07c804b2016330c27a83370122209440d8ddd2005012e1df8fe2801303e47f1900d01563c4c07d8f9906360bcc3db882f10060adc16480091eb60d5401cc557084900267898f9905461f1c172878307b6009c00480910b563afc07e820f04220764097804b1cf21034061803881fb009c212861f0aae400c0a8840b0fde0f8a07dc3db01e502ae7f180ab008a036a07cc04d1fd502463a380f08117207c0d1808b0b76237c06c84b0809b013404840eb87ae135c4e5404d8a06185402983cb0c0a025c035804d01f2051206fc27f0852039c44b885101062d0c1198291232d024602980df01d5020e08688df09aa0cba03bc1a30302043446f84d500ee12c42b78696809303a457d808307a60122022c0e7084a15842b58091008903ae1ed86150a060f2c075809706b201ac29f80f98ad6055c2a880ec81d7185407540f381d215d46028a130972170427940eb8a0630c45a180970c0a15ac29580e18a8e03b206fc0e70c2a140c6188b43012e01ac2b5851502ad036e01180b104fe0f041258dcd133a187c194838d071e0cc41b6824504da035446f40d186be09ac2418cb309920572066c45d08be284c52984b8818b069c08984b109a20182059c02304fe04348cb81870ef502ae7ad8a010506402a052c0b104fe0c94443845681470b4c424409b865e02e2024c76304fe012440f81a3082e14a45cb4085813e03c2040c0810109024627e85a6811f187c8bc407f80fe13ca045c14309e102162ba81a302ce0732040c57501020732041c023236501a629284f280cf188c01382e30a4a1b72020c0c300820b92024c0e50286068c0b3885507a217ac3778048806b00d40ba850907b9014e23d809700a5019627d8682806f327c659848304d600da02bc47b0c22003c339809b07b1014e06f8ca0809b140c30a806b01fd011605e847f08b500ee2068721052d00d62078bfe804b1964754401f863a093a008cb030c09002e32b906a8007002c073852300060094008801f09560ce41fe835309dd007e00f80eb0015007e00f8011808a000c0058523004a039c3e9803500760042022c00b0a46000c01284ab0b9e040c19c403d8cb24242008c0110b6a13bc2628c8d07fa069c32e808b026a014c01e82e68077068c0c0855b168a04d402282e706e2105a01ac00b0a46096c14580e7000600940048775009a083405a8124803f004400580e70a46000c01285b509de0c9c64681a300c9004600f8003004a002c07387d3036611ac291856509de0564008803509ea13cc2b184fd07de0e641fe8405084e137c05d826f0772208486c8e9f02e6434c85982d120b9007e00180250016039c3e980110a4615942359011036613bc0ac803509ea13cc2b184fd07de0e641fe8405084e137426b837d003e34fc40c9030806b421480e9081208e006c7f38539011e3a4a008c0350022002c0738003004a148c27784f509e6158c0d986d509fa0fbc1cc83fd080a109c26e84df09ae02ec578826f06fa195c1388173217900d6001800b0a46039c2b28011004a13bc27a84f30ac6) (q (ReplayFast.packedGroup 6 0x214602406b80d642aa08dcc19000a15cc07e8c2b14260dba08bc5731856284c04b811682330dec87641178ae6105427581690e1a1b3c313410d83ce084c2c3410984ce041c15c81e704262394125410784ce269c1c241058cb203b2017c00307ae0f64017853309ae272c0738495169e13aa081c2d505d103be07782a281ff039c44b40fd82f205b207cc47b038103ce00a816c800b00141c340ef8f4a4492076c0032155038e37090aa8117022c75240e180963e2a06fc79b2115036e85686552149028e18e80a30495035e234834c80d3155c03440cf838e0efc7bd401f8682007a010c1a30042048a055c0ab0cae196485340af8186118c36d40aba12e195484e40a3849e097c191814a814314dc098408181ca0202005c3670015011e023800a8013002400540998396002a04bc599033502263f38c0680eb1b7c015406b8caa0222031c4610799010624f804080bb014c30a8503079618140358097116603b42a88139019d016e0018035806a3fd2025c6551f2101262858835189100ae412882f0e39002e024800b0069003e0488ef48017003c790804b0016003c02e829f22261dbc015404b8096188c65a800f001602bc00e80c50096188c120404b8092003c02d800b015e00741ed80830096187c03185ab04ee026412880831e1202847a38ead1e7e0afc0b8886108160edc16985a508c23c1427a845b01ce13bc2e0807481430c6c06b40759e8e3ab479f82bf02e2218420581d50f9e0edc16482d30fba0c542308f050f4e322c4948b8880c703141c4404b848232d4062400b801e3c841c4800b015e003c00e804d011e018c301862304ee36dc0254063801e002c65a804c80170124005800f1e56105430f873b1e7901762038f38809b0fcc79c400f80b6028c007804900160f6c05582f1011e013202dc0a300164132026c2990816419a007c0a320d6002c0518049001e0954420904d01424182007c00b014602bc02483db01e6003c078865520e5003e00e83db0ae610541c383a51856117c509861f000a126c25c85e10322016c44f824b04de003c7d280631135003e02e84148017013405180af003a01241ed82f10016003c02783a6801f0a64202800e809f2bac830400f801e013c27d82050ce6058c03a805a801703c4005906081af1dbc3e740cba0e6195483540c59e8a19547a040b5881e42c2059c40d180a073424d84610eb102be05780a31e4102be0518049015e02cc3c3882f20c2127c7478701209902ce1ed828d1d1e0f8460e9066815f0124051804d015737643c3904d0ff2419a026c049086a0132003c007070d0296224892081472054024c049000610bc82b4099849a34d41a286c48123195477c408b8caa3aa203bc0c305b101762b98c2b08be284c23080a2809716f43938011064a091c116814b16660822024c0031fe9011e14180098012017400190568013011c03b80490116012c00480e901ce0014011827f049e36dc19283c3045a37bc182805f080a316441b850b20e1022e02380490116012a03bc047009201dc025408b81d2039c03b827f049e36dc18a83c31bde0b24084407781d209fc1278dcd04960c94065404b809200d402582e50f060a8c3d88c5920e23a3c2858bd30dc6126c05990668097012407380e9008e008c13f824f04960c942e482a5009632cc07180b50bc606b2025c0470462012413f80e701d2008c12783250b92092c33b804b006a00240838657015e0aa485e404b810e001400183d9013213ec26f84408093000c02e9057006a01740048445008e01dc13f824b04a2325c6e682310046022c0258cb300921f74747886b20cd012e001800b20d61f5c14b80bb22ba1f7c41f849b0afa012a045c047148a011c1e9827f0496325c12783251b9a01ec01187d704da237c2e487bb0eca04845a1405d8012011c02e844500063fd408380ab025901de13f824f064a092c6e68c9700f6000c011822d169201dc3eb88df0b92031405d407790ce25a413f824f064a1d8c302823100f6008c052807f0b92158c38582ad16f62e1202ec10d0069012e74385e716ad011e0048047070101263ef90671dae07fc8264047821a01da004c0470156011c0049061009203a40118091008e00240454049808e0024001805d04fe06fc64b824b01fa09440258102801300242b98c2b08be12b413f824f04960c9433f8724801300240018023009203a4073805301ae09fc0df824f049627f46e6861f04a2126c1948331042607443ec914321be036c82c90690ff2413a06dd05701923dc206bc04901d20024011809184fe093c1258dcd062a09441948331042607445da87da8013000c0048ff48093267407f40478122011c02480e70006017413f824b04a2040a048c091008e012483080470092000c0118107025a01ec118827f0162092c6e68c97064a09443eb88df017617240d3849b096217c42688119024a1a3c8584091808e0124045c00300bb00d47f74049800615cc04583871856376422f8a1301ce12b415385e909fa126427589b900ba0242023c0770092011c06d894101ae250430f8003050e437c083905120c61ce433a905c81af187c00180d709ea041c82881c520b9035e30184f109de035c2ca89b081af180c06b84ee808f2edc06d804701ce2bea023c00300461bc457d804700960f7a024c0db0092) (ReplayFast.packedGroup 6 0xc43fa803901c2162c04080e7001e05f44fc804302e2109408f856b0ac20b2416882cd05962ef409b88b3017202f406c84d901760c7401f832b16322c4c51d81bb162d010e4588fc480731fd401c804510be1bf47a640398fea001402283751f21004e0148047000a405c7f180cb00ae413400c800320ae1fdc833881b008a41c40098f70805339e40238e831d1e0efc10e8ea7018e3a8a012c17105c208f43c4818700de030405b401f800a009474f40058052011c014801f0072089c02180051071010e003801e80730c6403f4029803e02640218069000f001c014803880d301a400f4099800201b2021c0430075025600180310069010e00f8005045d007e03e804300fa0c6400f807f812e0cb200fc07d044e007c04a8319024a0b5c13383a90c26096412681e70256235441e8d350e1601fa04bc3210c89025605482fb0586002a00fc07d012a0c643b1827f0162092c133801f024a37bc18085fe812b01f4021c00100ea010c741408980623f4203ec07d00b5021e7eb807d803600c203ac8192075014632b80511fc1019603284ee80a30144000806b8036016a028c6590002403402887e9089d01464de881b10e6000432c8051201901a6036803b80623f5a01cc387086a021c04b4031806200e414180988073405c0018031007201a4819806b007640b2035d04100d240cc816899d01f63e8201cc069206600c40358435205a106401c902c80d701cc1c4403b882a180c01d4039874a001400385731856045c22f84610902126c0358c951eba00e437f8421032201f473e406b8ae60fdc80f406980d240b403580750062206c81c840b14be11842328a991d8d01ae51c903a80d304a41c440318396002480b800300d2072c004903300d2072c0048389011a00c481f82bf00d626541b1406ba05a01ac03aca45204501ae15f807b01ce3e840a68e830b0607f4763406980d2072c004901680d30e240e58009202e000c0e5800900d200dc039902d074a15cc7b1845f057e126c3af882f019240fa01bccb3006e120c1af8c9f0b2a057406880d5015901a600181cb001201a4039902d082a10d4301809680d301a42b9810108bd01a60e58009000640b415f806900d640fc07d8fa115d203a42b48575180a02040c2816b09361ad47b1406b8396002415f806920860afc1b182d3008a3d92034c08307160272009c2d50f6e02240094001831a000201cc57314090006000803903de017e30b8267026209341d48cb5070e26743628397072a0a3c39780d3193a18ec121403b84c21c9c2b980ab0a02114c16e40398006000430b809b012e00ec01c806900be025406d87548077017c04d806901be116404d908e807300ec02f806900d601d404a8001133a3f1c864831b038e202c01c8f8c80eb01d404ac383139101d62378655219501ae01d805f013601a41df8001133a3edc849831b019e00e4405403b80be026c034800f1dc2000401d834908b239740ed80e7150900e6073803880d301a403a806b214e1b843aa406b80d2025402f806b09ea330c0e380e101e101d604d907b00d3025400080c700be267403a80a71f8242fc151831b038e1f1c0a780691f0d029e225846e80eb000404a809b00be029c05f840b10121c8445180e101ce01d205fc99d211a3ecc151831b038e1f1c0a780691eed029e04a809b01ae037c2374095801e0cea02fc003012a000408d805e812b080c065829680bf000430b809b012e07bc02f862722c9017e04d800100be033476b857503de0274128904d024611a4835405f813600040f78ed7014e185c0068131026a08d400c811104c6025418e814b0156093c1b680b9027602fc0c8805f095a05540eb40a7933a185c0538251012a02ac05c8461024502e622d845d0ac202f2055c6e909fa1aaa053c24b13c609e409c409b8002005407e805c8003000c0c6809b213203ac0008133013604b42ee400181d602e404d81030002119405583a9020a1d9c63080a68157026c05580f08003000477641038c2e040c133810704060ae43f3810c820728e483c40b981d6026c7679051208a02e482d81331472415205cc65908ca07d422381b4813703ac08180b90266026c10187e710060e840788c19025d026e07580b90266042404d8ef1066e209485a8899216102e608180b9021504e61ca824301a5042e4a0846e8213026c07590828207026c07581090266417c8238ed108d2040c82e807b1f7e046443c825103323a2a084c04f01e1040e76880d7208d026e30b810b0212026a05cc6170211026e08580eb027204cc76b813d1036099c0cc846515d6185c83990711d1e07d4081840d1f5a3dc441d849b05e202e4270809a827b2bac232866320cd04e6075904c82670ea413382fd02fe2e0c099410b880603ac0858ef50406200c3f38337105e185c8458e4b1c8e04e486282d122422efc62d843121a6003415d82bd05120d5c7528365076609d209cc465069a306485e410b8cae11ba075c015045e042c8518015045e0cdc41780150c2e2fc428180eb05dd007e131801e826b08dc619410b8cb6005430b816d17e2140c073853307ae135c4e58495021617a42cf852b0d561b2c3024097985615cc3028a1302d21c5404b84eb0e1a1b3c2d64131846a0034125824d0ca2190c0f6412382323eb2090c30f03cd02160418575039a)))) (q (q (ReplayFast.packedGroup 5 0x1b402e80de803f000c000800b00da038a00dc001001601b43a3400b803e006c005894100ea00a40268763004609fc05882c30442092c18a80711f7e09440124029807200a4001809300f204b400d800b00ea0c6400f8005005a0804349802f005610f430182c300e2037424980c314ee29bc536865f105500be00f894100f63efc00580750036186400a80330a1e0bd403882b9005e13d4077402b800604b40058075003e006c30282010a7e18640938255005642c201cc029000604b400f801b000a101420681270066063c02c806300e100a6001812d0036002c03a8319003e25040028213044e08ac04b874300e202d403b401f9282006c00f83190cae001401486030c3e189431182c30d2642f4096812f1dea103c01c804d04fe02c41258dcd062a0c941a0906b044a01245a482db1f1500e6002840f005a024c24f80c3015e01e406e8a7f14de084c316843d1502143c1868a1e8053250400d801f0cae00a4125824d1b660dac0958225217a016409383cf000604b2014c01b003e195c00282651dea00a4058824f07e609bc0018041025900a600d801f0cae00141608247078242f40e183f3025a20ac1f0401f801601d200dc00b008e01d2009c40d014a21e2005c9410002006c0288ffe800b007c00580050026023200fc00b008e00a4133861319de007a014c0051282002e0058029008e007416180a9007100a6002801300e600dc005401d8632099c309824b049a04ac0068699044e0b12006c61304ce34c44fb400b8026001404a802900e600e4114801d0152264c00682fb2366002c0588331065100e6002808a8053004c04a80050752099c309824b049a02141b58329051e0d140f389f7239611d43488639176d004e00080450caa025401c804b0026102483540138096011432a800321463a94002802901c200fc2c5801301bd012e04a802900b6012c00180531d3a3a643fb8ea310363a9c1df8e8e809700e4022805b0096000c1ba90568097016c0148047007200dc02b80450546444c1b9904d00270114009805b00720254151911306e6080c3ee87a505661e2c014821d0caa05042228047000a203c202809d1dae09440b8806f03a204640608213014203d40304045800a03b401c8005012a00a402d8045218e013c1bd804a809f00140e3907280970014754804b007e162c84884c10121011604a802900b60014754805721221fdc861881b00aa432a01fc00500a603fc0704039807200a4009805b008e001404181dd013900e6014801301063eb2014c005009e10bc02d4013800a004c04f8005085e013a00ccaf72139004e0018035002600a400c8005057e) (q (ReplayFast.packedGroup 4 0x23200ac047004e00540f28003000e007c2428005005a20e410f83a9113a1a9c1a5810f044a110416f8c54803f140c429801700420094046801f013d0096035803a8043140c4298046802f001c0298007002e08bc001801d0042008e00f80348043008400240178046001c00e8037000a00b400b8053000d008e003801d006e03e40018022803b001c00e80468047001401680170002008681681132045007e0d2800480370c2c090400f83e2001a005c00b001e094400f81d104061f72005c01f000a0854016800b003600ea00fc00b00b5006e0338008801f002c023800500b6003c0d29016801f002c125826f00b600140cb80308017001c005800f04ce0c7a007c00b001e001c57480a30105003e000800704ce0e6c046400b800e002c181830f001e089c1ce838d0509003e07280208017001c30982670589001e00d8047001e001c005401b801e006c0058007010d003e00d8073008e007c021800b000a00b401180df0c3200540e0821b0586118433b8251001e094c01480c480470094011402991be02c40af8c96804b007c021800b0166001200fc00b000a007c06f81130047000c071401f8282006c0058005005a01cc02386190382086c161846104a2098c33b800f04a60314058891d11bd006e002800b003615fc00f837f0002) (ReplayFast.packedGroup 3 0x9f418a812b001a0d1434c822503ce0ae446a8301067e188c1c28f6b20a20bc45e99062802b00740008fd700be001a009c0010061002e009800480130024000801700160224000800b002e023400a80070c26008a005c0470016005c0038009008e0ea400a80052106000c0a680188013000400a8017000e196400d808d007a002400f8ef9004203b200dc02500f9002e003861304ce0b5c1d4800b0632092c126827f012e0b6c00d81d8804b001c3098015002e008e161813280430454002401f8586011a004c613023a002200ac007003e1224242801501ce0fbc28a8064802b0054000c0010006008a00ac015002e))) (q (ReplayFast.packedGroup 2 0x3caa009c319012e005a007c00d000a001c01e8047075203ca006c005000204a40009023148a001a002c013002a00340008fd10002001c133808d000a003c80e4005800e099c000800500123d7c17087a305ca1e0c07b4017863209244878a0e801b001c02382670e820b5c309831900260054004824b049a) (q (ReplayFast.packedGroup 1 0x42ac0018009000240b400380470632023c309826700210026002800b001e00340028009000e011c133839b0e82004c113825900b209bc7bc8fb5125e) (ReplayFast.packedGroup 0 0x1e2002400286590006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36610 : (runProg 6 (evenMask 217) (s36610,get4 s36610 0) p36610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h10 h50 h51 h55 h57 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u122 (R u113 (R u105 Z2927 105) 113) 122)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s36610 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3559,Z7552,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z971,Z4633,Z971,Z971⟩,⟨(R Z1815 u97 97),Z5476,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6534,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z291,Z3830,Z7742,Z291⟩,⟨(R u85 Z1188 85),Z4880,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1959,Z5760,Z1959,Z1959⟩,⟨(R Z2781 u117 117),Z6813,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5097,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6038,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3121,Z7062,Z3121,Z3121⟩⟩,⟨⟨(R Z720 u74 74),Z4299,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z5257,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6300,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,Z7372,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7592,(R u65 Z125 65)⟩,⟨Z1014,Z4715,Z1014,Z1014⟩,⟨Z1847,Z5583,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3871,(R (R Z7783 u55 55) u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z4928,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1998 u55 55),Z5824,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u122 Z2988 122),Z6861,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,⟨(R u85 Z1501 85),Z5132,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u105 Z2229 105),Z6082,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3181 u58 58),(R (R (R Z7124 u55 55) u89 89) u119 119),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z749,Z4361,Z749,Z749⟩,⟨(R u96 Z1654 96),Z5284,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z6350,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R (R Z7419 u55 55) u119 119),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z174,Z3670,(R (R Z7629 u55 55) u119 119),Z174⟩,⟨Z1039,Z4763,Z1039,Z1039⟩,⟨Z1869,Z5679,Z1869,Z1869⟩,⟨Z2671,(R (R Z6658 u55 55) u119 119),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3979,(R (R Z7838 u55 55) u119 119),Z353⟩,⟨(R u10 Z1321 10),Z5002,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u48 Z2039 48),Z5870,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6960 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4181,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5164,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6134,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3258 u119 119),(R (R Z7163 u55 55) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4423,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1751,Z5342,Z1751,Z1751⟩,⟨(R u112 Z2432 112),Z6400,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3441,Z7474,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z192,Z3764,(R (R (R Z7708 u55 55) u89 89) u119 119),Z192⟩,⟨(R u85 Z1125 85),Z4828,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z2743,(R Z6737 u89 89),Z2743,Z2743⟩⟩,⟨⟨Z404,Z4023,Z404,Z404⟩,⟨Z1404,Z5061,Z1404,Z1404⟩,⟨(R u112 Z2076 112),(R Z5988 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3075 u58 58),(R (R Z6997 u55 55) u119 119),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z660,Z4227,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5198,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2326 105),(R Z6252 u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3319,Z7327,Z3319,Z3319⟩⟩,⟨⟨Z926,Z4505,Z926,Z926⟩,⟨(R (R Z1788 u3 3) u51 51),Z5380,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),Z6444,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,(R Z7517 u89 89),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3572,(R (R Z7557 u55 55) u119 119),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z983 u81 81),Z4647,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6546,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R (R Z7755 u55 55) u119 119),(R Z295 u69 69)⟩,⟨(R u32 Z1206 32),Z4904,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1967,Z5776,Z1967,Z1967⟩,⟨(R Z2785 u117 117),(R Z6830 u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4091,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5105,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z3134,(R (R Z7078 u55 55) u119 119),Z3134,Z3134⟩⟩,⟨⟨Z735,Z4317,Z735,Z735⟩,⟨(R u32 Z1642 32),Z5261,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6314,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R (R Z7384 u55 55) u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7599,(R u65 Z129 65)⟩,⟨Z1018,Z4729,Z1018,Z1018⟩,⟨Z1852,Z5621,Z1852,Z1852⟩,⟨Z2628,(R (R Z6588 u55 55) u119 119),Z2628,Z2628⟩⟩,⟨⟨Z333,Z3876,(R (R Z7792 u55 55) u119 119),Z333⟩,⟨(R u96 Z1244 96),Z4940,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,Z5834,Z2014,Z2014⟩,⟨(R u122 Z2992 122),(R (R Z6880 u55 55) u119 119),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z562,Z4141,Z562,Z562⟩,⟨(R Z1515 u89 89),Z5139,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨(R u122 Z3190 122),Z7131,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z771,Z4373,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5293,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6362,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3420,(R Z7438 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z180,Z3677,(R Z7691 u89 89),Z180⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4772,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1874,Z5692,Z1874,Z1874⟩,⟨Z2675,(R (R Z6674 u55 55) u119 119),Z2675,Z2675⟩⟩,⟨⟨Z359,Z3987,Z7848,Z359⟩,⟨Z1360,Z5015,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z5895,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,Z6969,Z3032,Z3032⟩⟩,⟨⟨Z634,Z4191,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5178,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6150,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u119 119),Z7294,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4457,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5357,Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z6408 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3447,(R (R Z7484 u55 55) u119 119),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z262,Z3771,(R Z7721 u89 89),Z262⟩,⟨(R u85 Z1130 85),Z4853,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨Z2750,Z6742,Z2750,Z2750⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4037,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1409 u89 89),Z5066,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2122 105),Z5996,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u122 Z3081 122),(R (R Z7005 u55 55) u119 119),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4237,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1599 96),Z5217,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,Z6264,Z2330,Z2330⟩,⟨Z3323,(R Z7344 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R Z932 u81 81),Z4539,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1797,Z5393,Z1797,Z1797⟩,⟨(R u112 Z2477 112),(R Z6498 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,Z7525,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3614,(R Z7580 u89 89),(R u65 Z67 65)⟩,⟨(R Z988 u81 81),Z4683,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R Z6554 u55 55) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z299,Z3859,(R (R Z7765 u55 55) u119 119),Z299⟩,⟨(R u32 Z1215 32),Z4911,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,Z5788,Z1972,Z1972⟩,⟨(R Z2887 u119 119),Z6839,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,⟨(R u96 Z1457 96),Z5117,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2217 105),(R Z6058 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3154 u121 121),Z7089,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z739,Z4331,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5265,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6328,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R (R Z7394 u55 55) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3653,Z7607,Z159⟩,⟨Z1024,Z4735,Z1024,Z1024⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨Z2648,Z6610,Z2648,Z2648⟩⟩,⟨⟨Z344,Z3880,(R (R Z7804 u55 55) u119 119),Z344⟩,⟨(R Z1275 u9 9),Z4957,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2024 u119 119),Z5852,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6924,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R u10 Z567 10),Z4151,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1522 32),Z5144,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6108,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,Z7139,Z3208,Z3208⟩⟩,⟨⟨Z775,Z4397,Z775,Z775⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u48 Z2408 48),Z6378,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7445,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z184,Z3716,(R Z7697 u89 89),Z184⟩,⟨Z1095,Z4779,Z1095,Z1095⟩,⟨(R Z1894 u5 5),Z5697,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2679,Z6684,Z2679,Z2679⟩⟩,⟨⟨Z378,Z4001,Z378,Z378⟩,⟨Z1375,Z5025,Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z5956,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3043,(R Z6984 u89 89),Z3043,Z3043⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4205,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5184,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z6164,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7307,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4479,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1759 u97 97),Z5363,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2458 48),Z6418,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,Z7493,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3799,(R (R (R Z7728 u55 55) u89 89) u119 119),(R (R Z269 u2 2) u5 5)⟩,⟨Z1154,Z4861,Z1154,Z1154⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨Z2771,(R Z6768 u89 89),Z2771,Z2771⟩⟩,⟨⟨(R u10 Z478 10),Z4051,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1414 32),Z5070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6010,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3107,(R (R Z7012 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨(R u10 Z676 10),Z4255,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1603 96),Z5237,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,(R (R Z6278 u55 55) u119 119),Z2335,Z2335⟩,⟨Z3327,(R (R (R Z7349 u55 55) u89 89) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z941,Z4583,Z941,Z941⟩,⟨Z1801,Z5407,Z1801,Z1801⟩,⟨(R u112 Z2481 112),(R Z6514 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,Z7533,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7587 u89 89),(R u65 Z115 65)⟩,⟨Z999,Z4707,Z999,Z999⟩,⟨Z1841,Z5562,Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z6568,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z3863,(R (R Z7772 u55 55) u119 119),Z310⟩,⟨(R u32 Z1221 32),Z4921,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1976,Z5811,Z1976,Z1976⟩,⟨Z2892,(R (R Z6844 u55 55) u119 119),Z2892,Z2892⟩⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,⟨Z1482,Z5126,Z1482,Z1482⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨Z3158,(R Z7119 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z743,Z4343,Z743,Z743⟩,⟨(R u96 Z1650 96),Z5271,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R (R Z6336 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R (R Z7407 u55 55) u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3661,(R (R Z7619 u55 55) u119 119),(R (R Z163 u2 2) u3 3)⟩,⟨Z1031,Z4751,Z1031,Z1031⟩,⟨Z1865,Z5668,Z1865,Z1865⟩,⟨Z2661,Z6622,Z2661,Z2661⟩⟩,⟨⟨(R Z348 u69 69),Z3886,(R (R Z7813 u55 55) u119 119),(R Z348 u69 69)⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨(R Z2028 u119 119),Z5862,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3005,Z6946,Z3005,Z3005⟩⟩,⟨⟨(R Z613 u74 74),Z4167,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),Z5152,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6118,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3233 u55 55),(R (R Z7148 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4409,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5330,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6386 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,Z7453,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z188,Z3760,(R Z7703 u89 89),Z188⟩,⟨(R Z1116 u21 21),Z4789,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5704,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2698 49),(R (R Z6700 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,⟨Z1382,Z5056,Z1382,Z1382⟩,⟨(R u112 Z2070 112),Z5970,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3047 u121 121),(R Z6990 u89 89),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z650,Z4215,Z650,Z650⟩,⟨(R u32 Z1575 32),Z5191,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2304,Z6240,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7314,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z921,Z4491,Z921,Z921⟩,⟨(R Z1763 u97 97),Z5372,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2467 48),Z6432,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3489,Z7499,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z285,Z3826,Z7736,Z285⟩,⟨(R u85 Z1177 85),Z4865,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1955,Z5747,Z1955,Z1955⟩,⟨Z2777,(R (R Z6802 u55 55) u119 119),Z2777,Z2777⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4063,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1426 32),Z5078,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6022,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨Z3114,(R (R Z7033 u55 55) u119 119),Z3114,Z3114⟩⟩,⟨⟨Z695,Z4283,Z695,Z695⟩,⟨(R u96 Z1607 96),Z5252,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z6290,Z2341,Z2341⟩,⟨Z3335,(R (R Z7358 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4613,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1811,Z5416,Z1811,Z1811⟩,⟨(R u112 Z2485 112),(R Z6526 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3536,Z7538,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R (R Z7553 u55 55) u119 119),(R u65 Z19 65)⟩,⟨Z972,Z4635,Z972,Z972⟩,⟨(R Z1817 u97 97),Z5480,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2506 113),Z6535,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3831,(R (R Z7744 u55 55) u119 119),Z292⟩,⟨Z1191,Z4882,Z1191,Z1191⟩,⟨Z1960,Z5764,Z1960,Z1960⟩,⟨(R Z2782 u117 117),(R (R Z6814 u55 55) u119 119),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,⟨(R u96 Z1444 96),Z5100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6040,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨Z3125,(R (R Z7064 u55 55) u119 119),Z3125,Z3125⟩⟩,⟨⟨Z721,Z4303,Z721,Z721⟩,⟨(R u32 Z1632 32),Z5258,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R Z6306 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R (R Z7373 u55 55) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7593 u55 55) u119 119),(R u65 Z126 65)⟩,⟨Z1015,Z4717,Z1015,Z1015⟩,⟨Z1848,Z5586,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3873,(R (R Z7787 u55 55) u119 119),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z4931,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,Z5825,Z2004,Z2004⟩,⟨(R u122 Z2989 122),(R (R Z6870 u55 55) u119 119),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z559,Z4135,Z559,Z559⟩,⟨(R u85 Z1506 85),Z5133,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u105 Z2230 105),Z6084,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3182,(R Z7126 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z761,Z4365,Z761,Z761⟩,⟨(R u96 Z1655 96),Z5288,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z6352,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,Z7421,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z177,Z3672,Z7632,Z177⟩,⟨Z1040,Z4767,Z1040,Z1040⟩,⟨Z1870,Z5681,Z1870,Z1870⟩,⟨Z2672,(R (R Z6660 u55 55) u119 119),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3981,(R (R Z7839 u55 55) u119 119),Z354⟩,⟨(R Z1329 u58 58),Z5007,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2041 48),Z5871,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6961,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4183,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5167,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6138,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3259 u119 119),(R (R Z7168 u55 55) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4431,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5343,Z1752,Z1752⟩,⟨(R u112 Z2433 112),(R Z6405 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3443,(R (R Z7475 u55 55) u119 119),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z193,Z3765,(R Z7710 u89 89),Z193⟩,⟨(R u85 Z1126 85),Z4839,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1930,Z5714,Z1930,Z1930⟩,⟨Z2744,Z6738,Z2744,Z2744⟩⟩,⟨⟨Z405,Z4025,Z405,Z405⟩,⟨Z1406,Z5062,Z1406,Z1406⟩,⟨(R u105 Z2110 105),Z5990,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3077,Z7001,Z3077,Z3077⟩⟩,⟨⟨Z663,Z4229,Z663,Z663⟩,⟨(R u32 Z1580 32),Z5202,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2327 105),Z6254,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3320,(R (R Z7328 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z928,Z4509,Z928,Z928⟩,⟨(R (R Z1789 u3 3) u51 51),Z5381,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),Z6445,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3574,(R (R Z7562 u55 55) u119 119),(R u65 Z62 65)⟩,⟨(R Z984 u81 81),Z4657,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3855,(R (R Z7759 u55 55) u119 119),(R Z296 u69 69)⟩,⟨(R u32 Z1209 32),Z4905,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1968,Z5784,Z1968,Z1968⟩,⟨(R Z2864 u55 55),(R Z6831 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4099,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5110,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,Z6048,Z2209,Z2209⟩,⟨Z3141,Z7082,Z3141,Z3141⟩⟩,⟨⟨Z736,Z4319,Z736,Z736⟩,⟨(R u96 Z1643 96),Z5262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6318,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R (R Z7388 u55 55) u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7600,(R u65 Z130 65)⟩,⟨Z1019,Z4731,Z1019,Z1019⟩,⟨Z1853,Z5624,Z1853,Z1853⟩,⟨Z2645,Z6594,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3877,(R (R Z7793 u55 55) u119 119),Z334⟩,⟨(R u96 Z1245 96),Z4942,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z5836,Z2016,Z2016⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6895,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z563,Z4143,Z563,Z563⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨Z2240,Z6098,Z2240,Z2240⟩,⟨(R u122 Z3191 122),(R (R Z7133 u55 55) u119 119),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z772,Z4375,Z772,Z772⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2405 48),Z6365,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3422,(R Z7439 u89 89),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z181,Z3680,(R Z7692 u89 89),Z181⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4773,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1879,Z5694,Z1879,Z1879⟩,⟨Z2676,(R (R Z6675 u55 55) u119 119),Z2676,Z2676⟩⟩,⟨⟨Z372,Z3993,(R (R Z7851 u55 55) u119 119),Z372⟩,⟨Z1362,Z5016,Z1362,Z1362⟩,⟨(R u48 Z2048 48),Z5934,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3033,Z6970,Z3033,Z3033⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4197,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5181,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R Z7296 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z883,Z4461,Z883,Z883⟩,⟨Z1756,Z5359,Z1756,Z1756⟩,⟨(R u112 Z2437 112),Z6410,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3449,(R (R Z7485 u55 55) u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z263,Z3773,(R (R (R Z7723 u55 55) u89 89) u119 119),Z263⟩,⟨(R u85 Z1131 85),Z4854,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1945,Z5733,Z1945,Z1945⟩,⟨Z2754,Z6743,Z2754,Z2754⟩⟩,⟨⟨(R u10 Z471 10),Z4041,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1410 u89 89),Z5067,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5998,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u122 Z3092 122),Z7007,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z669 u69 69),Z4241,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1600 96),Z5225,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2332 105),Z6270,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3324,(R Z7345 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R Z933 u81 81),Z4551,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1798,Z5394,Z1798,Z1798⟩,⟨(R u112 Z2478 112),(R Z6502 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3510,(R (R Z7527 u55 55) u119 119),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3615,(R Z7582 u89 89),(R u65 Z68 65)⟩,⟨Z989,Z4685,Z989,Z989⟩,⟨Z1834,Z5543,Z1834,Z1834⟩,⟨(R u113 Z2555 113),(R (R Z6556 u55 55) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3860,Z7768,Z300⟩,⟨(R u32 Z1216 32),Z4912,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,⟨(R Z2888 u119 119),Z6840,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z544,Z4109,Z544,Z544⟩,⟨(R u96 Z1458 96),Z5119,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2218 105),(R Z6060 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3155 u117 117),(R (R Z7091 u55 55) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z740,Z4333,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5266,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6330,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,Z7398,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z160,Z3654,(R (R Z7608 u55 55) u119 119),Z160⟩,⟨Z1025,Z4741,Z1025,Z1025⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨(R (R Z2651 u50 50) u51 51),Z6612,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z345,Z3881,Z7806,Z345⟩,⟨(R (R Z1278 u9 9) u57 57),Z4969,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2025,Z5857,Z2025,Z2025⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6930,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,⟨(R u32 Z1523 32),Z5145,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6110,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R (R Z7141 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z777,Z4399,Z777,Z777⟩,⟨Z1723,Z5306,Z1723,Z1723⟩,⟨(R u48 Z2409 48),Z6380,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3428,Z7448,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z185,Z3756,(R Z7699 u89 89),Z185⟩,⟨Z1107,Z4780,Z1107,Z1107⟩,⟨(R Z1896 u5 5),Z5700,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2680,Z6686,Z2680,Z2680⟩⟩,⟨⟨Z379,Z4007,Z379,Z379⟩,⟨Z1376,Z5028,Z1376,Z1376⟩,⟨(R u112 Z2064 112),Z5958,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3044,(R Z6986 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z645,Z4207,Z645,Z645⟩,⟨Z1572,Z5185,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6166,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7310,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4481,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1760 u97 97),Z5368,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2461 48),Z6420,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,Z7495,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3800,(R (R (R Z7729 u55 55) u89 89) u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1170 u21 21) u55 55),Z4862,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1951,Z5744,Z1951,Z1951⟩,⟨Z2774,Z6784,Z2774,Z2774⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4053,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1419 32),Z5071,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6012,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3108,Z7014,Z3108,Z3108⟩⟩,⟨⟨(R u10 Z677 10),Z4257,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1604 96),Z5242,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2338 105),(R (R Z6280 u55 55) u119 119),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3328,Z7353,Z3328,Z3328⟩⟩,⟨⟨(R Z958 u51 51),Z4587,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1808,Z5413,Z1808,Z1808⟩,⟨(R u112 Z2482 112),(R Z6516 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,Z7534,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3619,Z7588,(R u65 Z116 65)⟩,⟨Z1002,Z4709,Z1002,Z1002⟩,⟨Z1844,Z5563,Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6570,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3864,Z7774,Z320⟩,⟨(R u96 Z1229 96),Z4924,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z5813,Z1977,Z1977⟩,⟨(R u122 Z2984 122),Z6848,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z550,Z4127,Z550,Z550⟩,⟨Z1485,Z5127,Z1485,Z1485⟩,⟨(R u105 Z2226 105),Z6070,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3166,(R Z7120 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z745,Z4349,Z745,Z745⟩,⟨(R u96 Z1651 96),Z5272,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6342,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7412 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3663,(R (R Z7623 u55 55) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1036,Z4755,Z1036,Z1036⟩,⟨Z1866,Z5669,Z1866,Z1866⟩,⟨Z2663,Z6624,Z2663,Z2663⟩⟩,⟨⟨(R Z349 u69 69),Z3973,(R (R Z7814 u55 55) u119 119),(R Z349 u69 69)⟩,⟨(R u10 Z1310 10),Z4996,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R Z2029 u119 119),Z5865,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3006,Z6950,Z3006,Z3006⟩⟩,⟨⟨(R Z614 u74 74),Z4169,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z5156,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z6126 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,Z7150,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4413,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5332,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z6388 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7456,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z189,Z3761,(R Z7704 u89 89),Z189⟩,⟨(R Z1119 u21 21),Z4790,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5706,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2734,Z6721,Z2734,Z2734⟩⟩,⟨⟨Z392,Z4017,Z392,Z392⟩,⟨Z1394,Z5057,Z1394,Z1394⟩,⟨(R u112 Z2071 112),Z5974,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3048 u121 121),(R Z6991 u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z651,Z4219,Z651,Z651⟩,⟨(R u32 Z1576 32),Z5192,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2305,Z6242,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7316 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z922,Z4497,Z922,Z922⟩,⟨Z1765,Z5374,Z1765,Z1765⟩,⟨(R u48 Z2468 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3493,(R Z7512 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z287,Z3827,(R (R Z7737 u55 55) u119 119),Z287⟩,⟨Z1180,Z4866,Z1180,Z1180⟩,⟨Z1956,Z5749,Z1956,Z1956⟩,⟨Z2778,(R Z6807 u89 89),Z2778,Z2778⟩⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,⟨(R u32 Z1430 32),Z5083,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2164 105),Z6024,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3115,(R Z7057 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z706,Z4287,Z706,Z706⟩,⟨(R u96 Z1608 96),Z5253,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,Z6294,Z2345,Z2345⟩,⟨Z3337,Z7360,Z3337,Z3337⟩⟩,⟨⟨Z967,Z4617,Z967,Z967⟩,⟨(R Z1812 u97 97),Z5417,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6528 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3553,Z7540,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7555,(R u65 Z21 65)⟩,⟨Z980,Z4641,Z980,Z980⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z6536,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨Z293,Z3832,Z7746,Z293⟩,⟨(R Z1199 u119 119),Z4900,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1962,Z5765,Z1962,Z1962⟩,⟨(R Z2783 u117 117),Z6816,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4081,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5101,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2176 122),Z6042,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3130 u57 57),Z7067,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4307,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1633 32),Z5259,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6310,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,Z7375,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7595,(R u65 Z127 65)⟩,⟨Z1016,Z4719,Z1016,Z1016⟩,⟨Z1850,Z5597,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3874,Z7789,Z331⟩,⟨(R u96 Z1241 96),Z4932,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z5827,Z2007,Z2007⟩,⟨(R u122 Z2990 122),(R (R Z6874 u55 55) u119 119),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,⟨(R u85 Z1507 85),Z5137,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 Z2231 105),(R (R Z6086 u55 55) u119 119),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R Z3184 u58 58),Z7128,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z767,Z4367,Z767,Z767⟩,⟨(R u96 Z1656 96),Z5289,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6358 u89 89),Z2401,Z2401⟩,⟨Z3417,(R Z7434 u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z178,Z3674,(R Z7688 u89 89),Z178⟩,⟨Z1041,Z4768,Z1041,Z1041⟩,⟨Z1871,Z5684,Z1871,Z1871⟩,⟨Z2673,Z6672,Z2673,Z2673⟩⟩,⟨⟨Z356,Z3983,(R (R Z7844 u55 55) u119 119),Z356⟩,⟨(R u122 Z1348 122),Z5012,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2044 48),Z5872,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3030,Z6963,Z3030,Z3030⟩⟩,⟨⟨Z622,Z4187,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5171,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6146,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R (R Z7169 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4443,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z5353,Z1753,Z1753⟩,⟨(R u112 Z2434 112),(R Z6406 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3445,(R (R Z7479 u55 55) u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z247,Z3767,(R Z7718 u89 89),Z247⟩,⟨(R u85 Z1127 85),Z4843,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1931,Z5720,Z1931,Z1931⟩,⟨Z2748,Z6739,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z443 65),Z4033,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1407 u89 89),Z5063,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2113 105),Z5992,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R Z3078 u58 58),Z7003,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z665 u69 69),Z4231,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1581 32),Z5203,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2328 105),Z6258,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3321,Z7331,Z3321,Z3321⟩⟩,⟨⟨(R Z930 u81 81),Z4511,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5389,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),Z6446,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3503,Z7522,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3589,(R (R Z7563 u55 55) u119 119),(R u65 Z64 65)⟩,⟨(R Z985 u81 81),Z4671,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1822,Z5524,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3857,Z7762,(R Z297 u69 69)⟩,⟨(R u32 Z1210 32),Z4909,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1969,Z5785,Z1969,Z1969⟩,⟨(R Z2865 u55 55),(R Z6834 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z539,Z4103,Z539,Z539⟩,⟨(R u96 Z1452 96),Z5115,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2210 u41 41),Z6050,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7085,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z737,Z4321,Z737,Z737⟩,⟨(R u96 Z1644 96),Z5263,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6320,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,Z7390,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R (R Z7601 u55 55) u119 119),Z141⟩,⟨Z1021,Z4733,Z1021,Z1021⟩,⟨Z1854,Z5649,Z1854,Z1854⟩,⟨Z2646,Z6598,Z2646,Z2646⟩⟩,⟨⟨Z336,Z3878,Z7796,Z336⟩,⟨(R u96 Z1247 96),Z4943,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z5837,Z2018,Z2018⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6900,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z564,Z4147,Z564,Z564⟩,⟨(R u32 Z1520 32),Z5142,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨(R u122 Z3201 122),Z7135,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z773,Z4389,Z773,Z773⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2406 48),Z6366,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z182,Z3708,(R (R (R Z7693 u55 55) u89 89) u119 119),Z182⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4774,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1885,Z5695,Z1885,Z1885⟩,⟨Z2677,(R (R Z6676 u55 55) u119 119),Z2677,Z2677⟩⟩,⟨⟨Z374,Z3995,Z374,Z374⟩,⟨Z1371,Z5021,Z1371,Z1371⟩,⟨(R u48 Z2050 48),Z5951,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R Z6982 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4199,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5182,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7303 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z894,Z4471,Z894,Z894⟩,⟨Z1757,Z5360,Z1757,Z1757⟩,⟨(R u48 Z2456 48),Z6412,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,Z7491,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z267,Z3774,(R Z7725 u89 89),Z267⟩,⟨Z1147,Z4859,Z1147,Z1147⟩,⟨Z1946,Z5738,Z1946,Z1946⟩,⟨(R Z2757 u50 50),(R (R Z6744 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u10 Z472 10),Z4047,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1411,Z5068,Z1411,Z1411⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6006,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3103,Z7008,Z3103,Z3103⟩⟩,⟨⟨(R Z670 u69 69),Z4245,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1601 96),Z5230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2333 105),Z6272,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3325,(R Z7347 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z934 u81 81),Z4575,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1799,Z5404,Z1799,Z1799⟩,⟨(R u112 Z2479 112),(R Z6510 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3512,Z7529,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3616,(R Z7583 u89 89),(R u65 Z71 65)⟩,⟨Z992,Z4691,Z992,Z992⟩,⟨Z1839,Z5547,Z1839,Z1839⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6562,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z308,Z3861,Z7770,Z308⟩,⟨(R u32 Z1218 32),Z4916,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R Z2890 u119 119),Z6842,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z545,Z4119,Z545,Z545⟩,⟨Z1466,Z5122,Z1466,Z1466⟩,⟨(R u105 Z2219 105),Z6062,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7103 u55 55) u119 119),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z741,Z4337,Z741,Z741⟩,⟨(R u96 Z1648 96),Z5267,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6332,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,Z7401,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,Z3656,Z7610,Z161⟩,⟨Z1027,Z4742,Z1027,Z1027⟩,⟨Z1859,Z5662,Z1859,Z1859⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6614 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3882,(R (R Z7808 u55 55) u119 119),Z346⟩,⟨(R (R Z1279 u9 9) u57 57),Z4970,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2026 u119 119),Z5859,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u122 Z2998 122),Z6937,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,⟨(R u32 Z1530 32),Z5146,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6112,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3223,Z7143,Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4405,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1733 u50 50),Z5309,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2410 48),Z6382,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3430,(R (R Z7449 u55 55) u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z186,Z3758,(R Z7700 u89 89),Z186⟩,⟨Z1111,Z4786,Z1111,Z1111⟩,⟨(R Z1897 u5 5),Z5701,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u49 Z2686 49),(R (R Z6696 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z380,Z4009,Z380,Z380⟩,⟨Z1380,Z5030,Z1380,Z1380⟩,⟨(R u112 Z2065 112),Z5960,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3045,(R Z6987 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z647,Z4211,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5186,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6234,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7311,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4483,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1761 u97 97),Z5369,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2462 48),Z6426,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,Z7496,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3810,Z7733,(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4863,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1953,Z5745,Z1953,Z1953⟩,⟨Z2775,(R (R Z6789 u55 55) u119 119),Z2775,Z2775⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4055,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1420 32),Z5072,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,(R (R Z6014 u55 55) u119 119),Z2136,Z2136⟩,⟨Z3109,(R (R Z7027 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u10 Z678 10),Z4267,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1605 96),Z5247,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2339 105),Z6286,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3331,Z7354,Z3331,Z3331⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4589,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1809,Z5414,Z1809,Z1809⟩,⟨(R u112 Z2483 112),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,(R (R Z7535 u55 55) u119 119),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3620,Z7589,(R u65 Z117 65)⟩,⟨Z1005,Z4711,Z1005,Z1005⟩,⟨Z1845,Z5565,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6572,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3866,Z7775,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1978,Z5815,Z1978,Z1978⟩,⟨(R u122 Z2985 122),(R (R Z6852 u55 55) u119 119),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,⟨(R Z1491 u21 21),Z5128,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u105 Z2227 105),Z6078,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3179 u58 58),(R Z7122 u89 89),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z746,Z4353,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5274,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z6346,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7414,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3665,Z7625,(R (R Z165 u2 2) u3 3)⟩,⟨Z1037,Z4757,Z1037,Z1037⟩,⟨Z1867,Z5671,Z1867,Z1867⟩,⟨Z2664,Z6654,Z2664,Z2664⟩⟩,⟨⟨(R Z350 u69 69),Z3975,(R (R Z7833 u55 55) u119 119),(R Z350 u69 69)⟩,⟨(R u10 Z1313 10),Z4997,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨Z3009,Z6953,Z3009,Z3009⟩⟩,⟨⟨Z616,Z4171,Z616,Z616⟩,⟨(R u32 Z1535 32),Z5159,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6130,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3235 u55 55),(R (R Z7159 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4417,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5336,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z6396,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,(R (R Z7457 u55 55) u119 119),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z190,Z3762,(R Z7706 u89 89),Z190⟩,⟨Z1121,Z4812,Z1121,Z1121⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5707,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2736,Z6729,Z2736,Z2736⟩⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,⟨Z1395,Z5058,Z1395,Z1395⟩,⟨(R u112 Z2073 112),Z5978,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3049 u121 121),Z6992,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z654,Z4221,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5196,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,Z6244,Z2310,Z2310⟩,⟨Z3317,Z7322,Z3317,Z3317⟩⟩,⟨⟨Z923,Z4501,Z923,Z923⟩,⟨(R Z1786 u51 51),Z5376,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R Z7513 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z289,Z3828,Z7739,Z289⟩,⟨(R u85 Z1185 85),Z4875,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1957,Z5751,Z1957,Z1957⟩,⟨Z2779,Z6808,Z2779,Z2779⟩⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5087,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6026,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3119,Z7058,Z3119,Z3119⟩⟩,⟨⟨(R Z718 u74 74),Z4291,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1627 32),Z5254,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6296,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z7362,Z3339,Z3339⟩⟩,⟨⟨Z968,Z4619,Z968,Z968⟩,⟨(R Z1813 u97 97),Z5453,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2500 49),(R Z6530 u89 89),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3555,Z7541,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7556,(R u65 Z25 65)⟩,⟨Z981,Z4643,Z981,Z981⟩,⟨Z1819,Z5505,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3852,Z7754,(R Z294 u69 69)⟩,⟨(R u32 Z1203 32),Z4903,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z5775,Z1963,Z1963⟩,⟨(R Z2784 u117 117),(R Z6829 u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4083,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5104,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2179 122),Z6044,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3131 u57 57),(R Z7071 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z724,Z4311,Z724,Z724⟩,⟨(R u32 Z1636 32),Z5260,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6312,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7597,(R u65 Z128 65)⟩,⟨Z1017,Z4727,Z1017,Z1017⟩,⟨Z1851,Z5603,Z1851,Z1851⟩,⟨(R Z2626 u119 119),(R (R Z6586 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z332,Z3875,Z7790,Z332⟩,⟨(R u96 Z1242 96),Z4939,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,Z5832,Z2010,Z2010⟩,⟨(R u122 Z2991 122),(R (R Z6879 u55 55) u119 119),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z561,Z4139,Z561,Z561⟩,⟨(R u85 Z1512 85),Z5138,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2232,(R (R Z6088 u55 55) u119 119),Z2232,Z2232⟩,⟨(R u122 Z3189 122),Z7129,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z768,Z4369,Z768,Z768⟩,⟨(R u96 Z1657 96),Z5291,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6360 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,(R Z7435 u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z179,Z3675,(R Z7689 u89 89),Z179⟩,⟨(R u85 Z1070 85),Z4771,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1873,Z5686,Z1873,Z1873⟩,⟨Z2674,(R (R Z6673 u55 55) u119 119),Z2674,Z2674⟩⟩,⟨⟨Z357,Z3985,(R (R Z7845 u55 55) u119 119),Z357⟩,⟨(R (R Z1354 u74 74) u89 89),Z5014,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),Z5879,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R (R Z6967 u55 55) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z628,Z4189,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z6148,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u119 119),Z7172,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4453,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5355,Z1754,Z1754⟩,⟨(R u112 Z2435 112),(R Z6407 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,Z7481,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z261,Z3769,(R (R (R Z7719 u55 55) u89 89) u119 119),Z261⟩,⟨(R u85 Z1128 85),Z4848,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1934,Z5724,Z1934,Z1934⟩,⟨Z2749,Z6740,Z2749,Z2749⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4035,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1408 u89 89),Z5064,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2116 105),Z5994,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u122 Z3080 122),Z7004,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R Z666 u69 69),Z4235,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1582 32),Z5211,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,Z6262,Z2329,Z2329⟩,⟨Z3322,(R Z7343 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z931 u81 81),Z4519,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1796,Z5391,Z1796,Z1796⟩,⟨(R u112 Z2476 112),(R Z6494 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,Z7523,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7578 u89 89),(R u65 Z65 65)⟩,⟨(R Z986 u81 81),Z4677,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6552,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨(R Z298 u69 69),Z3858,(R (R Z7764 u55 55) u119 119),(R Z298 u69 69)⟩,⟨(R u32 Z1212 32),Z4910,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1971,Z5787,Z1971,Z1971⟩,⟨Z2866,(R (R (R Z6835 u55 55) u89 89) u119 119),Z2866,Z2866⟩⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,⟨(R u96 Z1456 96),Z5116,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2212 u41 41),Z6052,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7086,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z738,Z4327,Z738,Z738⟩,⟨(R u96 Z1645 96),Z5264,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6326,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,(R (R Z7393 u55 55) u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z7606,Z158⟩,⟨Z1023,Z4734,Z1023,Z1023⟩,⟨Z1856,Z5652,Z1856,Z1856⟩,⟨Z2647,Z6606,Z2647,Z2647⟩⟩,⟨⟨Z343,Z3879,Z7803,Z343⟩,⟨Z1255,Z4946,Z1255,Z1255⟩,⟨Z2021,Z5849,Z2021,Z2021⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6921 u89 89),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5143,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6106,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z3202 122),Z7137,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z774,Z4391,Z774,Z774⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5304,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2407 48),Z6370,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,Z7444,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z183,Z3710,(R Z7695 u89 89),Z183⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4778,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1893 u5 5),Z5696,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2678,Z6682,Z2678,Z2678⟩⟩,⟨⟨Z377,Z3999,Z377,Z377⟩,⟨Z1374,Z5023,Z1374,Z1374⟩,⟨(R u112 Z2058 112),Z5954,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3042,(R Z6983 u89 89),Z3042,Z3042⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4203,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5183,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7305,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z904 u2 2),Z4475,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1758,Z5362,Z1758,Z1758⟩,⟨(R u48 Z2457 48),Z6414,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,Z7492,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3793,(R Z7726 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨Z1148,Z4860,Z1148,Z1148⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R Z2759 u50 50),Z6746,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u10 Z475 10),Z4049,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1412 u89 89),Z5069,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6008,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3105,Z7011,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4251,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5236,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2334 105),Z6276,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3326,(R Z7348 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z936,Z4579,Z936,Z936⟩,⟨Z1800,Z5405,Z1800,Z1800⟩,⟨(R u112 Z2480 112),(R Z6512 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3527,Z7531,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3617,(R (R (R Z7584 u55 55) u89 89) u119 119),(R Z87 u74 74)⟩,⟨Z993,Z4695,Z993,Z993⟩,⟨Z1840,Z5548,Z1840,Z1840⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6566,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z309,Z3862,Z7771,Z309⟩,⟨(R u32 Z1219 32),Z4920,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1975,Z5810,Z1975,Z1975⟩,⟨(R Z2891 u119 119),Z6843,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,⟨Z1472,Z5123,Z1472,Z1472⟩,⟨Z2223,Z6064,Z2223,Z2223⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7118 u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z742,Z4339,Z742,Z742⟩,⟨(R u96 Z1649 96),Z5269,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R (R Z6334 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,Z7402,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3658,Z7618,(R (R Z162 u2 2) u3 3)⟩,⟨Z1029,Z4745,Z1029,Z1029⟩,⟨Z1860,Z5666,Z1860,Z1860⟩,⟨Z2659,(R (R Z6616 u55 55) u119 119),Z2659,Z2659⟩⟩,⟨⟨(R Z347 u69 69),Z3885,Z7810,(R Z347 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4981,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2027 u119 119),Z5861,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2999,(R (R Z6942 u55 55) u119 119),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4163,Z600,Z600⟩,⟨(R u32 Z1531 32),Z5147,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6114,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3224,Z7146,Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4407,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5312,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),Z6384,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3432,Z7451,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3759,(R (R (R Z7701 u55 55) u89 89) u119 119),Z187⟩,⟨Z1114,Z4787,Z1114,Z1114⟩,⟨Z1899,Z5702,Z1899,Z1899⟩,⟨(R u49 Z2687 49),(R (R Z6698 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z385,Z4011,Z385,Z385⟩,⟨Z1381,Z5053,Z1381,Z1381⟩,⟨(R u112 Z2067 112),Z5966,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3046 u121 121),(R (R (R Z6988 u55 55) u89 89) u119 119),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z648,Z4213,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5189,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7312,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z4487,Z920,Z920⟩,⟨(R Z1762 u97 97),Z5370,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2466 48),Z6430,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,(R (R Z7497 u55 55) u119 119),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z284,Z3823,Z7735,Z284⟩,⟨(R u85 Z1175 85),Z4864,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1954,Z5746,Z1954,Z1954⟩,⟨Z2776,Z6796,Z2776,Z2776⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4059,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1425 32),Z5077,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2154 10),(R (R Z6016 u55 55) u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3113,(R (R Z7032 u55 55) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R u10 Z689 10),Z4275,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u96 Z1606 96),Z5248,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 Z2340 105),Z6288,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3333,Z7357,Z3333,Z3333⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4605,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1810,Z5415,Z1810,Z1810⟩,⟨(R u112 Z2484 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3534,Z7537,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3632,Z7591,(R u65 Z118 65)⟩,⟨Z1010,Z4713,Z1010,Z1010⟩,⟨Z1846,Z5581,Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6578,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3868,Z7782,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z4927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,Z5816,Z1990,Z1990⟩,⟨(R u122 Z2986 122),(R (R Z6859 u55 55) u119 119),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z556,Z4131,Z556,Z556⟩,⟨(R u85 Z1500 85),Z5129,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u105 Z2228 105),Z6080,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3180 u58 58),(R Z7123 u89 89),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z748,Z4355,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5280,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z6348,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7415,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z173,Z3668,(R (R Z7628 u55 55) u119 119),Z173⟩,⟨Z1038,Z4758,Z1038,Z1038⟩,⟨Z1868,Z5674,Z1868,Z1868⟩,⟨Z2670,Z6656,Z2670,Z2670⟩⟩,⟨⟨(R Z352 u69 69),Z3977,Z7836,(R Z352 u69 69)⟩,⟨(R u10 Z1315 10),Z5001,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u48 Z2038 48),Z5869,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R (R Z6955 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z617 u74 74),Z4173,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z5160,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6132,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u55 55),Z7162,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4419,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5337,Z1750,Z1750⟩,⟨(R u112 Z2431 112),Z6398,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R (R Z7464 u55 55) u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z191,Z3763,(R Z7707 u89 89),Z191⟩,⟨(R u85 Z1122 85),Z4816,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5712,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2737,Z6732,Z2737,Z2737⟩⟩,⟨⟨Z403,Z4021,Z403,Z403⟩,⟨Z1403,Z5060,Z1403,Z1403⟩,⟨(R u112 Z2074 112),(R Z5986 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,Z6995,Z3052,Z3052⟩⟩,⟨⟨Z656,Z4223,Z656,Z656⟩,⟨(R u32 Z1578 32),Z5197,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2315,(R Z6250 u89 89),Z2315,Z2315⟩,⟨Z3318,Z7324,Z3318,Z3318⟩⟩,⟨⟨Z925,Z4503,Z925,Z925⟩,⟨(R Z1787 u3 3),Z5377,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2472 112),Z6442,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,(R Z7514 u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z290,Z3829,Z7740,Z290⟩,⟨(R u85 Z1186 85),Z4879,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1958,Z5752,Z1958,Z1958⟩,⟨Z2780,Z6810,Z2780,Z2780⟩⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,⟨(R u32 Z1432 32),Z5091,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2167 105),Z6030,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3120,Z7060,Z3120,Z3120⟩⟩,⟨⟨(R Z719 u74 74),Z4297,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1628 32),Z5256,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R (R Z7366 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z969,Z4627,Z969,Z969⟩,⟨(R Z1814 u97 97),Z5459,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2501 49),Z6533,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3557,(R (R Z7542 u55 55) u119 119),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36610 ok36610)
