import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16306 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 127554489745446) (lf 548869) (lf 548869)) (lf 828762948696850582) (lf 17114587355) (lf 3457393)) (node (node (lf 1252047979033067543) (lf 134149948997646) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1564861) (lf 16175194319) (lf 7600878297068635340824)) (node (node (lf 12081004709) (lf 8707809043382299934746) (lf 12081004709) (lf 12081004709)) (lf 100949364644900102929465358) (lf 14020088513050675216444) (lf 9298122870339612098590)) (node (node (lf 1071961176664227982) (lf 130855977467986) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1777753) (lf 3326251) (lf 9372081014206750490710))) (node (node (node (lf 109962438246537) (lf 137452107808836) (lf 109962438246537) (lf 109962438246537)) (lf 3959840795) (lf 1777873) (lf 3441021)) (node (node (lf 972878684850667656) (lf 90170020102166) (lf 972878684850667656) (lf 972878684850667656)) (lf 14228717765) (lf 1085498367919587504) (lf 6715371533333206204444)) (node (node (lf 57727112224777) (lf 7748434242956652068902) (lf 57727112224777) (lf 57727112224777)) (lf 5436416017) (lf 140204578824383) (lf 9298086847040151207976)) (node (lf 16174686353) (lf 1794139) (lf 3227973) (lf 8560090965708674318344))) (node (node (node (lf 783713206245908618) (lf 137453047332946) (lf 783713206245908618) (lf 783713206245908618)) (lf 4094124085) (lf 16712081641) (lf 8855139796094808195088)) (node (node (lf 8043618171440365453450) (lf 127553416003606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1044953874766045320) (lf 8523817015) (lf 8855337961075482624028)) (node (node (lf 8560118009301034107016) (lf 8560172053591711318066) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1522266157846519874) (lf 3514795) (lf 8855337970971087274030)) (node (lf 101716973740197) (lf 138003407855771) (lf 3277139) (lf 115458251046926))) (node (node (node (lf 14161436819) (lf 7231871352502177021966) (lf 14161436819) (lf 14161436819)) (lf 4228309039) (lf 139104396091597) (lf 8855337954478412857360)) (node (node (lf 855771350710796430) (lf 8560036932408750424090) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912724082885) (lf 1121530463204868280) (lf 7895963155152276619294)) (node (node (lf 1433647) (lf 9224317890641246437426) (lf 1433647) (lf 1433647)) (lf 134704738771141) (lf 3490077) (lf 9298086864632337252424)) (node (lf 3825655847) (lf 14832804045) (lf 3195235) (lf 130852219371546)))) (node (node (node (node (lf 2483101701) (lf 1458226) (lf 2483101701) (lf 2483101701)) (lf 3825655833) (lf 14967038111) (lf 3178869)) (node (node (lf 819742003801809042) (lf 8707809036785230168078) (lf 819742003801809042) (lf 819742003801809042)) (lf 1548465) (lf 17114718383) (lf 7896107267041817853976)) (node (node (lf 161631296618535) (lf 7453286336677250744356) (lf 161631296618535) (lf 161631296618535)) (lf 131405532717199) (lf 139105067245757) (lf 9297942731852075089960)) (node (node (lf 3288670225) (lf 137454792163436) (lf 3288670225) (lf 3288670225)) (lf 8120901705) (lf 3309875) (lf 1114120))) (node (node (node (lf 13624270987) (lf 1933420) (lf 13624270987) (lf 13624270987)) (lf 94905178124558541550665754) (lf 1908903) (lf 3359103)) (node (node (lf 1270064576834273307) (lf 91269531746326) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 57729259970569) (lf 68727329169461) (lf 7895963154052764991516)) (node (node (lf 101716168335525) (lf 8560172046994641551398) (lf 101716168335525) (lf 101716168335525)) (lf 16174948559) (lf 140203706269886) (lf 9298113868637915480104)) (node (lf 168229171789875) (lf 50033349713947) (lf 3457353) (lf 111059801817096))) (node (node (node (lf 10035389090457605750792) (lf 137454792163436) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8389107741) (lf 132506789159081) (lf 7600815242275805528080)) (node (node (lf 12684861595) (lf 137449020801046) (lf 12684861595) (lf 12684861595)) (lf 1486237360156401730) (lf 205617131094070) (lf 7896161312436369653788)) (node (node (lf 19998916652) (lf 129754318340146) (lf 19998916652) (lf 19998916652)) (lf 119860996235410) (lf 3293455) (lf 9298086850338686091310)) (node (lf 12685058227) (lf 9224371956933029675162) (lf 3424597) (lf 134149948997646))) (node (node (node (lf 14295474329) (lf 7453286324582622838798) (lf 14295474329) (lf 14295474329)) (lf 8523341855) (lf 131957301805228) (lf 9298113855443775946768)) (node (node (lf 1351717) (lf 8560090975604278968346) (lf 1351717) (lf 1351717)) (lf 130306960629963) (lf 1702429936633724986) (lf 7379481342685233922078)) (node (node (lf 3154436111) (lf 111063828348996) (lf 3154436111) (lf 3154436111)) (lf 14832804037) (lf 3326245) (lf 8855401035659521736776)) (node (lf 3691405335) (lf 14832738461) (lf 3342691) (lf 1343524)))) (node (node (node (node (lf 1122313) (lf 129754318340146) (lf 1122313) (lf 1122313)) (lf 16711622839) (lf 778333) (lf 3277175)) (node (node (lf 963870386419851410) (lf 9224434964440348983310) (lf 963870386419851410) (lf 963870386419851410)) (lf 614467) (lf 13577312605488510795824) (lf 8855364980474223640600)) (node (node (lf 12282355879) (lf 115459727441956) (lf 12282355879) (lf 12282355879)) (lf 1071978771065200782) (lf 1139548161054572732) (lf 9297978760649094119464)) (node (node (lf 11879702697) (lf 8707809069770579001418) (lf 11879702697) (lf 11879702697)) (lf 16711885015) (lf 3359035) (lf 6125012661583527231496))) (node (node (node (lf 25840603766799) (lf 127556905664586) (lf 25840603766799) (lf 25840603766799)) (lf 105015911276699) (lf 66528037642313) (lf 5756068777307456864272)) (node (node (lf 102814874558611) (lf 7453286328980669349910) (lf 102814874558611) (lf 102814874558611)) (lf 128107132035269) (lf 1675407238955171892) (lf 7822203199355556839452)) (node (node (lf 101716168335497) (lf 130853024677926) (lf 101716168335497) (lf 101716168335497)) (lf 14027432081) (lf 3252619) (lf 9371909852132142661672)) (node (lf 837769598330101906) (lf 121510733439131) (lf 3195211) (lf 82472901722126))) (node (node (node (lf 1269907) (lf 7453160223793056235534) (lf 1269907) (lf 1269907)) (lf 16980091067) (lf 68727060930637) (lf 7600833256674315042832)) (node (node (lf 10551960982613777367054) (lf 9224317875248083648534) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 119860593524939) (lf 8121131113) (lf 9298122869240100470812)) (node (node (lf 7315234853) (lf 7748542335944778924082) (lf 7315234853) (lf 7315234853)) (lf 12544308438262711230546) (lf 3522833) (lf 9298122879135705120814)) (node (lf 16443154611) (lf 8389369941) (lf 3318163) (lf 91269800181786))) (node (node (node (lf 116558702772370) (lf 9224173755661961019406) (lf 116558702772370) (lf 116558702772370)) (lf 17114325179) (lf 69826572574767) (lf 7822122132363240767512)) (node (node (lf 1315079681447624741) (lf 8781532969282489057306) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1062963875027697860) (lf 139654890217690) (lf 9297978755151535980574)) (node (node (lf 61026049777679) (lf 8560235113882099269700) (lf 61026049777679) (lf 61026049777679)) (lf 6376054867) (lf 3260711) (lf 8855392031758801862734)) (node (lf 101717107957927) (lf 6376054863) (lf 3244397) (lf 130852890460196)))) (node (node (node (node (lf 40134926082057) (lf 1605700) (lf 40134926082057) (lf 40134926082057)) (lf 12416524441) (lf 1827033) (lf 3244411)) (node (node (lf 10268893321) (lf 7748326147769501958166) (lf 10268893321) (lf 10268893321)) (lf 11953832472922519257092) (lf 132507192107185) (lf 9298239960631389061144)) (node (node (lf 57727112241189) (lf 137449960325156) (lf 57727112241189) (lf 57727112241189)) (lf 5436465225) (lf 8523833455) (lf 9298059825442386935848)) (node (node (lf 11879686289) (lf 8781695129655400267858) (lf 11879686289) (lf 11879686289)) (lf 16711885001) (lf 3408193) (lf 6567788562548890320904))) (node (node (node (lf 1216014783430770703) (lf 127557442535506) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 855787295844221082) (lf 1621361844068098120) (lf 7895891089861657165840)) (node (node (lf 120409073868947) (lf 107762206408726) (lf 120409073868947) (lf 120409073868947)) (lf 128106595131529) (lf 136355885252788) (lf 9297978754052024352796)) (node (node (lf 128104447385737) (lf 8781596026274342125606) (lf 128104447385737) (lf 128104447385737)) (lf 1728595) (lf 3326211) (lf 8043564137036567134252)) (node (lf 102266796662930) (lf 138003676356811) (lf 3359055) (lf 97866064740366))) (node (node (node (lf 12013723795) (lf 9224065669270903930894) (lf 12013723795) (lf 12013723795)) (lf 12684992669) (lf 1639378441600868428) (lf 9297978747454954586128)) (node (node (lf 122608365592731) (lf 6567788572444494970906) (lf 122608365592731) (lf 122608365592731)) (lf 1679437) (lf 136905574121688) (lf 6420223629252828135454)) (node (node (lf 103365905588388) (lf 9224281861844227407922) (lf 103365905588388) (lf 103365905588388)) (lf 14832804051) (lf 3424537) (lf 9298113876334496874550)) (node (lf 134702859460773) (lf 14832853205) (lf 3473761) (lf 111061009776666))) (node (node (node (lf 1237015) (lf 115458251046926) (lf 1237015) (lf 1237015)) (lf 17114325151) (lf 1648386740367253550) (lf 9297870665461944008728)) (node (node (lf 99517413531813) (lf 130852219371546) (lf 99517413531813) (lf 99517413531813)) (lf 1695823) (lf 139654822838458) (lf 8855337962174994251806)) (node (node (lf 131404458745999) (lf 129755928952906) (lf 131404458745999) (lf 131404458745999)) (lf 122060287959250) (lf 3195179) (lf 9298122900026426048596)) (node (lf 105015642841239) (lf 6375989279) (lf 3285391) (lf 107763280150566))))) (node (node (node (node (node (lf 17314627588) (lf 130853024677926) (lf 17314627588) (lf 17314627588)) (lf 855785096552431766) (lf 14967070879) (lf 3482023)) (node (node (lf 1252047979033116695) (lf 137448483930126) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1564857) (lf 16175194287) (lf 9297978751853001097240)) (node (node (lf 1368103) (lf 9224434971037418749978) (lf 1368103) (lf 1368103)) (lf 12322920488879407095822) (lf 14020088513050138345532) (lf 9298239963929923944478)) (node (node (lf 1450033) (lf 137453047332946) (lf 1450033) (lf 1450033)) (lf 5973401685) (lf 3195187) (lf 9372081028500401651824))) (node (node (node (lf 109962438312073) (lf 1654858) (lf 109962438312073) (lf 109962438312073)) (lf 8254873651) (lf 122060556402896) (lf 3473789)) (node (node (lf 1269787) (lf 7748371183765775745046) (lf 1269787) (lf 1269787)) (lf 14228750533) (lf 1085498367650955440) (lf 7379454319987958022172)) (node (node (lf 57728185999369) (lf 9002812839971183280166) (lf 57728185999369) (lf 57728185999369)) (lf 7583965201) (lf 140204578693311) (lf 9371873823335123632168)) (node (lf 1466419) (lf 51133398278219) (lf 3293509) (lf 8707664918298619166728))) (node (node (node (lf 927837190414786698) (lf 129757942218856) (lf 927837190414786698) (lf 927837190414786698)) (lf 8389107771) (lf 16175145161) (lf 9297861653864642740240)) (node (node (lf 8043618172539877081226) (lf 129752439291926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1663051) (lf 8120885303) (lf 9298059818845317169180)) (node (node (lf 3959808045) (lf 8781532982476628590642) (lf 3959808045) (lf 3959808045)) (lf 120410953375891) (lf 3547567) (lf 9298059828740921819182)) (node (lf 12416622771) (lf 138003407790235) (lf 3293523) (lf 127552879132686))) (node (node (node (lf 12147990675) (lf 91268994875406) (lf 12147990675) (lf 12147990675)) (lf 4228309023) (lf 139104127393965) (lf 9298059812248247402512)) (node (node (lf 999903581552459926) (lf 9002758790178584969242) (lf 999903581552459926) (lf 999903581552459926)) (lf 130306155323595) (lf 2056315) (lf 8855193846986918133790)) (node (node (lf 3288719399) (lf 8707908135768241799218) (lf 3288719399) (lf 3288719399)) (lf 14564368581) (lf 3359007) (lf 9371873840927309676616)) (node (lf 4228309043) (lf 16980353237) (lf 3228003) (lf 134150754304026)))) (node (node (node (node (lf 4630585349) (lf 111062620389426) (lf 4630585349) (lf 4630585349)) (lf 3825541145) (lf 17114587343) (lf 3309941)) (node (node (lf 963857191877664914) (lf 9002956941965119864846) (lf 963857191877664914) (lf 963857191877664914)) (lf 1515697) (lf 1144046262788145326) (lf 8855337958876459368472)) (node (node (lf 161631833489447) (lf 8707664933691781955620) (lf 161631833489447) (lf 161631833489447)) (lf 1071978771065200842) (lf 139105067180253) (lf 7379517376979811090472)) (node (node (lf 7583703081) (lf 134156391448686) (lf 7583703081) (lf 7583703081)) (lf 5973286937) (lf 3326259) (lf 129751499767816))) (node (node (node (lf 13624369291) (lf 1949806) (lf 13624369291) (lf 13624369291)) (lf 103916399648923) (lf 1958055) (lf 3383707)) (node (node (lf 1270064576834289691) (lf 7748380190965030502422) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 57730333745161) (lf 1675407239156768852) (lf 9297915703657241051164)) (node (node (lf 92919941079177) (lf 115459861659686) (lf 92919941079177) (lf 92919941079177)) (lf 14027448465) (lf 3162371) (lf 9371900844932887904296)) (node (lf 168229171806259) (lf 67626072694811) (lf 3490121) (lf 129751499767816))) (node (node (node (lf 114361021636750) (lf 134156391448686) (lf 114361021636750) (lf 114361021636750)) (lf 12685107381) (lf 136904835670185) (lf 7895963147455695224848)) (node (node (lf 120958896808090) (lf 9002920917566147346454) (lf 120958896808090) (lf 120958896808090)) (lf 1486237360290619458) (lf 205616728162358) (lf 8855392004271011168284)) (node (node (lf 19998916654) (lf 130853829984306) (lf 19998916654) (lf 19998916654)) (lf 119861130453138) (lf 3440913) (lf 7896161322331974303790)) (node (lf 134702859460787) (lf 6241869909) (lf 3473749) (lf 137448483930126))) (node (node (node (lf 14295670937) (lf 7748434229762512535566) (lf 14295670937) (lf 14295670937)) (lf 12819325111) (lf 138554371571884) (lf 9298239956233342550032)) (node (node (lf 24741763391493) (lf 8707664928194223816730) (lf 24741763391493) (lf 24741763391493)) (lf 130306155323589) (lf 140204713140443) (lf 9371729702649489375262)) (node (node (lf 7449468967) (lf 127556503011396) (lf 7449468967) (lf 7449468967)) (lf 16443416773) (lf 3162407) (lf 9298239987019668127816)) (node (lf 4228309031) (lf 16980353181) (lf 3211625) (lf 111061680865316)))) (node (node (node (node (lf 22541666230281) (lf 130853829984306) (lf 22541666230281) (lf 22541666230281)) (lf 12416622761) (lf 778329) (lf 3449251)) (node (node (lf 1261056277933662230) (lf 6567734527049943171094) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 680003) (lf 13577312605488242360368) (lf 7896161310237346398232)) (node (node (lf 100067236446375) (lf 127554355527716) (lf 100067236446375) (lf 100067236446375)) (lf 1071978770998050958) (lf 1139548160517701820) (lf 7600959370658021179432)) (node (node (lf 11879702673) (lf 8781596046065551425610) (lf 11879702673) (lf 11879702673)) (lf 14564368585) (lf 3522875) (lf 84671522357256))) (node (node (node (lf 43432789811215) (lf 129755928952906) (lf 43432789811215) (lf 43432789811215)) (lf 138001528610995) (lf 66528037642281) (lf 7379382255796850196496)) (node (node (lf 102814874558603) (lf 7748434234160559046678) (lf 102814874558603) (lf 102814874558603)) (lf 114912455598217) (lf 139104664330421) (lf 9297942725255005323292)) (node (node (lf 97318121808009) (lf 134151559610406) (lf 97318121808009) (lf 97318121808009)) (lf 16174948553) (lf 3285391) (lf 9298239969427482083368)) (node (lf 102266796671155) (lf 138003542139083) (lf 3244363) (lf 84671925010446))) (node (node (node (lf 1466515) (lf 7748308128972945932302) (lf 1466515) (lf 1466515)) (lf 12685058221) (lf 68727060930605) (lf 8043555114444149587984)) (node (node (lf 87421577519247) (lf 9224434968838395494422) (lf 87421577519247) (lf 87421577519247)) (lf 113263389532298) (lf 8121032793) (lf 9298239962830412316700)) (node (node (lf 7315365933) (lf 8560199075189475590194) (lf 7315365933) (lf 7315365933)) (lf 12544308438262711230532) (lf 3211543) (lf 9298239972726016966702)) (node (lf 12416622757) (lf 6241820701) (lf 3375457) (lf 97866870046746))) (node (node (node (lf 116560313385106) (lf 107761669537806) (lf 116560313385106) (lf 116560313385106)) (lf 12819292319) (lf 62129856700463) (lf 8855139800492854706200)) (node (node (lf 1315075283132653572) (lf 111061009776666) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 1062970472298815690) (lf 139654890217658) (lf 9371783745845017919518)) (node (node (lf 97318524477583) (lf 9003083072441500418116) (lf 97318524477583) (lf 97318524477583)) (lf 5839151127) (lf 3309863) (lf 9150548944137946316878)) (node (lf 101717107957911) (lf 8523604055) (lf 3211631) (lf 134151425392676)))) (node (node (node (node (lf 110512261243017) (lf 127556503011396) (lf 110512261243017) (lf 110512261243017)) (lf 16711622825) (lf 1827025) (lf 3375485)) (node (node (lf 12416393367) (lf 8559982887014198624278) (lf 12416393367) (lf 12416393367)) (lf 11953868501719538221060) (lf 132507057856721) (lf 6715326497336932417564)) (node (node (lf 26940786663433) (lf 8707809048879858073636) (lf 26940786663433) (lf 26940786663433)) (lf 7583965263) (lf 8523735103) (lf 7822347321140702724136)) (node (node (lf 16174686381) (lf 9224435001823744327762) (lf 16174686381) (lf 16174686381)) (lf 14564270233) (lf 3522881) (lf 7748380183268449107976))) (node (node (node (lf 87420906365067) (lf 129756465823826) (lf 87420906365067) (lf 87420906365067)) (lf 1126004373065261210) (lf 1621361844068098088) (lf 9297843639466133225488)) (node (node (lf 6862900449933387776138) (lf 7748515298953851863062) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1044953874766045380) (lf 138554908508340) (lf 7600959364060951412764)) (node (node (lf 6789194545579406164104) (lf 9002956955159259398182) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 50033618231379) (lf 3350935) (lf 7896161321232462676012)) (node (lf 1482805) (lf 138003676356763) (lf 3457359) (lf 107761669537806))) (node (node (node (lf 14161207443) (lf 90169483231246) (lf 14161207443) (lf 14161207443)) (lf 16980091053) (lf 1639378441600868396) (lf 7600959357463881646096)) (node (node (lf 122606218043535) (lf 7231871359099246788634) (lf 122606218043535) (lf 122606218043535)) (lf 59928820162635) (lf 136905574121656) (lf 7379454321087469649950)) (node (node (lf 129754184655012) (lf 8560235103986494619698) (lf 129754184655012) (lf 129754184655012)) (lf 134704470319301) (lf 3490073) (lf 9298239977124063477814)) (node (lf 16443220149) (lf 14832853197) (lf 3514795) (lf 115459056353306))) (node (node (node (lf 47830836387863) (lf 127552879132686) (lf 47830836387863) (lf 47830836387863)) (lf 9371806279240076607646) (lf 1648379043718479918) (lf 8855193843688383250456)) (node (node (lf 98967590600869) (lf 134150754304026) (lf 98967590600869) (lf 98967590600869)) (lf 61028331806795) (lf 2072701) (lf 7896161313535881281566)) (node (node (lf 855780697969049742) (lf 130855440597066) (lf 855780697969049742) (lf 855780697969049742)) (lf 118761685926038) (lf 3244331) (lf 9371909876321398472788)) (node (lf 100617327796375) (lf 8523603999) (lf 3309935) (lf 1359910))))) (node (node (node (node (node (lf 1204363) (lf 134151559610406) (lf 1204363) (lf 1204363)) (lf 855784546461073558) (lf 14967038159) (lf 3506545)) (node (node (lf 118208171548823) (lf 7748542316153569624078) (lf 118208171548823) (lf 118208171548823)) (lf 1564849) (lf 132507191861423) (lf 7600959361861928157208)) (node (node (lf 30239724216359) (lf 91270471270436) (lf 30239724216359) (lf 30239724216359)) (lf 131405666967755) (lf 14020088509751603462204) (lf 7379481348182792060968)) (node (node (lf 3288719401) (lf 130857722298476) (lf 3288719401) (lf 3288719401)) (lf 5973385289) (lf 3227955) (lf 78074452492296))) (node (node (node (lf 900812294652559497) (lf 1720402) (lf 900812294652559497) (lf 900812294652559497)) (lf 67623924949019) (lf 2900034) (lf 3506557)) (node (node (lf 50029859676187) (lf 8707601875600417259542) (lf 50029859676187) (lf 50029859676187)) (lf 1646665) (lf 1085497268139327664) (lf 7600815248872875294748)) (node (node (lf 89464347826477860678582280) (lf 107763280150566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027448525) (lf 140204511707358) (lf 7896161319033439420456)) (node (lf 32439284441139) (lf 52232909905995) (lf 3342661) (lf 107761266884616))) (node (node (node (lf 927837191354318991) (lf 130857453863016) (lf 927837191354318991) (lf 927837191354318991)) (lf 8389107765) (lf 16712016073) (lf 7379409277394614468624)) (node (node (lf 1286173) (lf 130851950936086) (lf 1286173) (lf 1286173)) (lf 50033081294923) (lf 8523538487) (lf 7822347314543632957468)) (node (node (lf 163831125229612) (lf 111062620389426) (lf 163831125229612) (lf 163831125229612)) (lf 119861130461395) (lf 3211535) (lf 9371846805035894243374)) (node (lf 134702591025331) (lf 9224371956933029675210) (lf 3375445) (lf 129751902421006))) (node (node (node (lf 14295670931) (lf 8781397854696597929998) (lf 14295670931) (lf 14295670931)) (lf 8523341879) (lf 138554573168844) (lf 9298086833846011674640)) (node (node (lf 999903581552459918) (lf 97866870046746) (lf 999903581552459918) (lf 999903581552459918)) (lf 121509793849541) (lf 68727731871803) (lf 9297915704756752678942)) (node (node (lf 7449485359) (lf 9224434984231558283314) (lf 7449485359) (lf 7449485359)) (lf 16443449557) (lf 3178789) (lf 7896161336625625464904)) (node (lf 30239992635415) (lf 14832803997) (lf 3260771) (lf 137449289236506)))) (node (node (node (node (lf 4630814725) (lf 115460666966066) (lf 4630814725) (lf 4630814725)) (lf 12416639157) (lf 14966972575) (lf 3211639)) (node (node (lf 963870386017198226) (lf 9224317870850037137422) (lf 963870386017198226) (lf 963870386017198226)) (lf 104466222612656) (lf 1974385) (lf 9298059816646293913624)) (node (node (lf 161631833538599) (lf 107763145932836) (lf 161631833538599) (lf 161631833538599)) (lf 999913480378728590) (lf 139105067180221) (lf 7822239234749645635624)) (node (node (lf 7583703057) (lf 137454926381166) (lf 7583703057) (lf 7583703057)) (lf 14564384981) (lf 3375413) (lf 137448081276936))) (node (node (node (lf 111061010333835) (lf 1998964) (lf 111061010333835) (lf 111061010333835)) (lf 138001394393267) (lf 15973810342) (lf 3408255)) (node (node (lf 87421711769739) (lf 7231925400095752077334) (lf 87421711769739) (lf 87421711769739)) (lf 12101460473106039078920) (lf 1675407239156768820) (lf 9371702679952213475356)) (node (node (lf 128104447402149) (lf 127554489745446) (lf 128104447402149) (lf 128104447402149)) (lf 14027432137) (lf 3219847) (lf 8855401018067335692328)) (node (lf 102816619602099) (lf 67626072629275) (lf 3539273) (lf 130851011411976))) (node (node (node (lf 114361021636744) (lf 6567716508253387145230) (lf 114361021636744) (lf 114361021636744)) (lf 12685107373) (lf 1117024664621220008) (lf 8855193839290336739344)) (node (node (lf 1302559) (lf 9224281846451064619030) (lf 1302559) (lf 1302559)) (lf 120410416455883) (lf 205617130815542) (lf 9371900838335818137628)) (node (node (lf 1417261) (lf 134152364916786) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3457297) (lf 8855392014166615818286)) (node (lf 12148170917) (lf 8389369947) (lf 3490133) (lf 90170020102166))) (node (node (node (lf 14295670941) (lf 8560090969007209201678) (lf 14295670941) (lf 14295670941)) (lf 12819325103) (lf 1957999) (lf 5829873772398985314328)) (node (node (lf 29139809902597) (lf 9224173762259030786074) (lf 29139809902597) (lf 29139809902597)) (lf 130306960629957) (lf 139105067032763) (lf 7379517371482252951582)) (node (node (lf 7449600047) (lf 130855037943876) (lf 7449600047) (lf 7449600047)) (lf 1761367) (lf 3211559) (lf 9372026963314640552008)) (node (lf 3691307031) (lf 1826911) (lf 3309929) (lf 115459727441956)))) (node (node (node (node (lf 40133852274697) (lf 134152364916786) (lf 40133852274697) (lf 40133852274697)) (lf 12416622745) (lf 1585318752055656528) (lf 3187075)) (node (node (lf 10330573028832560988168) (lf 84672461881366) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1613893) (lf 13577312604388730732592) (lf 9298113859841822457880)) (node (node (lf 1384489) (lf 130852890460196) (lf 1384489) (lf 1384489)) (lf 1712209) (lf 1139544861982818492) (lf 7896107275837910876200)) (node (node (lf 16174686383) (lf 9224434997425697816650) (lf 16174686383) (lf 16174686383)) (lf 16711885013) (lf 3350935) (lf 8559982879317617229832))) (node (node (node (lf 43433863553039) (lf 134153975529546) (lf 43433863553039) (lf 43433863553039)) (lf 138001528610971) (lf 62129453998121) (lf 7600743184681767469072)) (node (node (lf 120409073885339) (lf 8560090973405255712790) (lf 120409073885339) (lf 120409073885339)) (lf 128107668906181) (lf 138555110105300) (lf 7822239228152575868956)) (node (node (lf 101716168319113) (lf 137450094542886) (lf 101716168319113) (lf 101716168319113)) (lf 14027399313) (lf 3293443) (lf 9372026945722454507560)) (node (lf 100067639189650) (lf 138003676356819) (lf 3293515) (lf 90169483231246))) (node (node (node (lf 1728659) (lf 9224047654872394416142) (lf 1728659) (lf 1728659)) (lf 12685058205) (lf 62129722466349) (lf 7379481334988652527632)) (node (node (lf 105014032031895) (lf 90170288537626) (lf 105014032031895) (lf 105014032031895)) (lf 119860459298954) (lf 8121032761) (lf 9372026939125384740892)) (node (node (lf 130304007577765) (lf 8707773027779420438578) (lf 130304007577765) (lf 130304007577765)) (lf 14564368595) (lf 3277079) (lf 9298086854736732602422)) (node (lf 134702591025317) (lf 8389369933) (lf 3408225) (lf 107762474844186))) (node (node (node (lf 116560313417874) (lf 8560172033800502018062) (lf 116560313417874) (lf 116560313417874)) (lf 17114325175) (lf 69826438094895) (lf 7379409281792660979736)) (node (node (lf 1315079681179164676) (lf 115459056353306) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1062970472097464516) (lf 1144052860663316666) (lf 7600959365160463040542)) (node (node (lf 131403519221903) (lf 115462277578826) (lf 131403519221903) (lf 131403519221903)) (lf 119311441748119) (lf 3326247) (lf 9298239990318203011150)) (node (lf 101717107859607) (lf 6376054815) (lf 3244399) (lf 137449960325156)))) (node (node (node (node (lf 92369178460297) (lf 130855037943876) (lf 92369178460297) (lf 92369178460297)) (lf 16711622809) (lf 1810649) (lf 3391869)) (node (node (lf 14563877015) (lf 8781343815899115896854) (lf 14563877015) (lf 14563877015)) (lf 11953868503918561476612) (lf 132507057856689) (lf 7822131141761518780444)) (node (node (lf 31338833174537) (lf 7231925408891845099558) (lf 31338833174537) (lf 31338833174537)) (lf 5436465169) (lf 14093884496544365527102) (lf 7896134297435675148328)) (node (lf 11879653521) (lf 16711884953) (lf 3547567) (lf 97865662087176))) (node (node (node (lf 96217938927759) (lf 130855977467986) (lf 96217938927759) (lf 96217938927759)) (lf 1126003273486450842) (lf 1621357445551554600) (lf 7379400270195359711248)) (node (node (lf 8043618172539944263826) (lf 111060741341206) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1044949476249731208) (lf 1135043461982617780) (lf 7822320292945868685340)) (node (node (lf 8560118009301034123428) (lf 107764085456946) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1522263958689046594) (lf 3375365) (lf 7600959373956556062766)) (node (lf 64324987412517) (lf 138003407855819) (lf 3195219) (lf 1163278))) (node (node (node (lf 12013756563) (lf 8707601871202370748430) (lf 12013756563) (lf 12013756563)) (lf 1564735) (lf 1639371844329504812) (lf 7822320286348798918672)) (node (node (lf 122608365592727) (lf 91269800181786) (lf 122608365592727) (lf 122608365592727)) (lf 59928551710789) (lf 136905573990584) (lf 7600815249972386922526)) (node (node (lf 129754989985965) (lf 8707809056576439468082) (lf 129754989985965) (lf 129754989985965)) (lf 14295916741) (lf 3522841) (lf 7822347338732888768584)) (node (lf 16443154597) (lf 16980353243) (lf 3539297) (lf 127553684439066))) (node (node (node (lf 47832447000599) (lf 129751902421006) (lf 47832447000599) (lf 47832447000599)) (lf 466993) (lf 1648386740299874350) (lf 9297915701458217795608)) (node (node (lf 11544101029) (lf 137449289236506) (lf 11544101029) (lf 11544101029)) (lf 61029271330891) (lf 68727732084845) (lf 8855392005370522796062)) (node (node (lf 1071953480082833550) (lf 134153975529546) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 122060287959190) (lf 3260715) (lf 9298239993616737894484)) (node (lf 105015642742935) (lf 14967070935) (lf 3375473) (lf 111061815083046))))) (node (node (node (node (node (lf 1196170) (lf 107764085456946) (lf 1196170) (lf 1196170)) (lf 3825655849) (lf 17114587351) (lf 3539313)) (node (node (lf 118209782210711) (lf 8707773007988211138574) (lf 118209782210711) (lf 118209782210711)) (lf 1548473) (lf 17114718415) (lf 7822320290746845429784)) (node (node (lf 1324087980348211239) (lf 97867541135396) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 131406606491851) (lf 139105067245805) (lf 7822203205952626606120)) (node (node (lf 7583703087) (lf 134156257230956) (lf 7583703087) (lf 7583703087)) (lf 5973385241) (lf 3277107) (lf 107761266884616))) (node (node (node (lf 10403045515) (lf 1900648) (lf 10403045515) (lf 10403045515)) (lf 8254873627) (lf 1958121) (lf 3539325)) (node (node (lf 50031738740763) (lf 7231871356900223533078) (lf 50031738740763) (lf 50031738740763)) (lf 57730333745221) (lf 2007157) (lf 7822176177757792567324)) (node (node (lf 97318121824421) (lf 7748515307749944885286) (lf 97318121824421) (lf 97318121824421)) (lf 14027448521) (lf 140204511576254) (lf 8855392010868080934952)) (node (lf 168228903354419) (lf 67626072694859) (lf 3375433) (lf 8560172030501967134728))) (node (node (node (lf 927837191354310794) (lf 134156257230956) (lf 927837191354310794) (lf 927837191354310794)) (lf 8389107757) (lf 16712016041) (lf 7379454313390888255504)) (node (node (lf 1279072875734867994) (lf 134150485868566) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 1486230763086635074) (lf 205617131094102) (lf 8855364982673246896156)) (node (node (lf 19998818348) (lf 115460666966066) (lf 19998818348) (lf 19998818348)) (lf 117661972979858) (lf 3244303) (lf 9150512897748741242926)) (node (lf 103915996995749) (lf 8191345281055680184474) (lf 3391829) (lf 130851414065166))) (node (node (node (lf 12147990681) (lf 97866064740366) (lf 12147990681) (lf 12147990681)) (lf 4228243487) (lf 138554573168812) (lf 8855391997673941401616)) (node (node (lf 999903581552427150) (lf 7748434236359582302234) (lf 999903581552427150) (lf 999903581552427150)) (lf 130305886871749) (lf 1702428837122097210) (lf 6420241643651337650206)) (node (node (lf 4228243495) (lf 9003083062545895768114) (lf 4228243495) (lf 4228243495)) (lf 134705007206597) (lf 3309861) (lf 9298113886230101524552)) (node (lf 3691405351) (lf 16980353229) (lf 3309923) (lf 91270471270436)))) (node (node (node (node (lf 1170973288927657989) (lf 127555295051826) (lf 1170973288927657989) (lf 1170973288927657989)) (lf 12416639145) (lf 17114587295) (lf 3252619)) (node (node (lf 963870386419859607) (lf 9224416950041839468558) (lf 963870386419859607) (lf 963870386419859607)) (lf 565315) (lf 62129856946281) (lf 7822347312344609701912)) (node (node (lf 12282306727) (lf 111061680865316) (lf 12282306727) (lf 12282306727)) (lf 1071971074416656526) (lf 1139548161054703804) (lf 8855256902879259574312)) (node (node (lf 11879702701) (lf 8560235117180634153034) (lf 11879702701) (lf 11879702701)) (lf 14564384969) (lf 3359031) (lf 82472499068936))) (node (node (node (lf 1171471) (lf 2048122) (lf 1171471) (lf 1171471)) (lf 138001394393243) (lf 1908841) (lf 3539327)) (node (node (lf 102815008792731) (lf 97866601611286) (lf 102815008792731) (lf 102815008792731)) (lf 12101532535098593320968) (lf 1675405039931916340) (lf 6420241642551826022428)) (node (node (lf 97318121824393) (lf 129753513033766) (lf 97318121824393) (lf 97318121824393)) (lf 16174948557) (lf 3227907) (lf 9298122875837170237480)) (node (lf 102816485367955) (lf 138003542139091) (lf 3162443) (lf 137448081276936))) (node (node (node (lf 1237139) (lf 7231799294908138962958) (lf 1237139) (lf 1237139)) (lf 12685107357) (lf 1941613) (lf 9297915697060171284496)) (node (node (lf 17044242358287) (lf 8560235088593331830806) (lf 17044242358287) (lf 17044242358287)) (lf 113813212455051) (lf 2039929) (lf 8855401011470265925660)) (node (node (lf 7315267629) (lf 137450899849266) (lf 7315267629) (lf 7315267629)) (lf 64327135158341) (lf 3490065) (lf 9298113871936450363438)) (node (lf 134702322573477) (lf 6241820749) (lf 3539285) (lf 1228822))) (node (node (node (lf 98966516727954) (lf 8707664921597154050062) (lf 98966516727954) (lf 98966516727954)) (lf 12819325087) (lf 69826572574799) (lf 6715317487938654404632)) (node (node (lf 29140078338053) (lf 107762474844186) (lf 29140078338053) (lf 29140078338053)) (lf 990906280989769924) (lf 140204578660539) (lf 7600878300367170224158)) (node (node (lf 7449468943) (lf 137452107808836) (lf 7449468943) (lf 7449468943)) (lf 5973401683) (lf 3227943) (lf 8855365009061525962828)) (node (lf 93694038668630720082395158) (lf 6376087631) (lf 3178861) (lf 127554355527716)))) (node (node (node (node (lf 40134926016521) (lf 137450899849266) (lf 40134926016521) (lf 40134926016521)) (lf 16711622837) (lf 1827037) (lf 3219847)) (node (node (lf 1261056277933662216) (lf 7453178242589612261398) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 11953868503918762827842) (lf 132507192107241) (lf 8855401009271242670104)) (node (node (lf 22542605918217) (lf 134151425392676) (lf 22542605918217) (lf 22542605918217)) (lf 5436465229) (lf 2089087) (lf 8855337967672552390696)) (node (node (lf 11879686313) (lf 9003083075740035301450) (lf 11879686313) (lf 11879686313)) (lf 14564368537) (lf 3375425) (lf 90169080578056))) (node (node (node (lf 43433863667727) (lf 137452510462026) (lf 43433863667727) (lf 43433863667727)) (lf 138001260109979) (lf 66527500509225) (lf 7822104113566684741648)) (node (node (lf 120409073901723) (lf 8707664925995200561174) (lf 120409073901723) (lf 120409073901723)) (lf 119310502109321) (lf 138555110105268) (lf 8855256896282189807644)) (node (node (lf 128105521160357) (lf 8560235097389424853030) (lf 128105521160357) (lf 128105521160357)) (lf 16174948497) (lf 3318163) (lf 9372080988917983051816)) (node (lf 102266662445202) (lf 122610245066907) (lf 3342667) (lf 91268994875406))) (node (node (node (lf 10403111059) (lf 7748326143371455447054) (lf 10403111059) (lf 10403111059)) (lf 16980091061) (lf 68726792233005) (lf 9297942718657935556624)) (node (node (lf 122606218076303) (lf 8707601877799440515098) (lf 122606218076303) (lf 122606218076303)) (lf 119860593516682) (lf 136905641238745) (lf 9372080982320913285148)) (node (node (lf 130304812884133) (lf 9002920932959310135346) (lf 130304812884133) (lf 130304812884133)) (lf 121510330785989) (lf 3293463) (lf 8855392018564662329398)) (node (lf 12685058213) (lf 8389369885) (lf 3440993) (lf 1261594))) (node (node (node (lf 116560313417880) (lf 111060204470286) (lf 116560313417880) (lf 116560313417880)) (lf 17114325167) (lf 1648386740367253582) (lf 7600770210677578252312)) (node (node (lf 1315079681447600132) (lf 127553684439066) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1062970472298815684) (lf 138555311210682) (lf 7822320294045380313118)) (node (node (lf 105015105872015) (lf 127556905664586) (lf 105015105872015) (lf 105015105872015)) (lf 122609976631447) (lf 3522857) (lf 8855401042256591503444)) (node (lf 105015642841255) (lf 8523604047) (lf 3260783) (lf 97867675353126)))) (node (node (node (node (lf 109961364504713) (lf 134153572876356) (lf 109961364504713) (lf 109961364504713)) (lf 1531963) (lf 1810641) (lf 3416479)) (node (node (lf 14563877001) (lf 9224065673668950442006) (lf 14563877001) (lf 14563877001)) (lf 13691846853) (lf 1085498367919587536) (lf 8855148809891132719132)) (node (node (lf 57727112241161) (lf 97867675353126) (lf 57727112241161) (lf 57727112241161)) (lf 7583965257) (lf 140204578824415) (lf 8855364989270316662824)) (node (lf 16174686377) (lf 9150562459341049888920) (lf 3178821) (lf 7453286321284087955464))) (node (node (node (lf 96217938911371) (lf 134154512400466) (lf 96217938911371) (lf 96217938911371)) (lf 1126004372998078618) (lf 1621361843598065704) (lf 7822122127965194256400)) (node (node (lf 8043618172539944263818) (lf 115458787917846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1044953874296242312) (lf 8523817047) (lf 7896107269240841109532)) (node (node (lf 8560118009301034123400) (lf 7453367409167124955186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1522266157712302146) (lf 3482023) (lf 7822320302841473335342)) (node (lf 11363716799950966136882) (lf 120410684874907) (lf 3227987) (lf 111060204470286))) (node (node (node (lf 14161240211) (lf 8781388847497343172622) (lf 14161240211) (lf 14161240211)) (lf 4228341807) (lf 1639378441399271468) (lf 7896107262643771342864)) (node (node (lf 122608365592719) (lf 7748380193164053757978) (lf 122608365592719) (lf 122608365592719)) (lf 59929625469003) (lf 136904768684216) (lf 7822176178857304195102)) (node (node (lf 129754989961380) (lf 9002956961756329164850) (lf 129754989961380) (lf 129754989961380)) (lf 16443416787) (lf 3293467) (lf 8855365006862502707272)) (node (lf 1499191) (lf 14832853149) (lf 3162467) (lf 129752707727386))) (node (node (node (lf 47832447049751) (lf 130851414065166) (lf 47832447049751) (lf 47832447049751)) (lf 1441185969646010416) (lf 17114734831) (lf 7379517368183718068248)) (node (node (lf 12080971941) (lf 8560235090792355086362) (lf 12080971941) (lf 12080971941)) (lf 61028197556239) (lf 14020088513050675347548) (lf 9150548917749667250206)) (node (node (lf 1071961176731410574) (lf 137452510462026) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 122060220809366) (lf 3309867) (lf 9298239994716249522262)) (node (lf 855785096552530086) (lf 14967070927) (lf 3408241) (lf 115459861659686))))))
set_option maxRecDepth 524288 in
private def p16306 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2241b680d306820ea447541bf901a06fc14884250bce178c2e8860f0b6a170c2bd81470296053c0a9824103d6078413f85970b3618ac2ce85910bba08a41d48341067e0b241b8836f079e0b6c20a4241852226ea0dfc29102ce05a44838151084a17842f385e30bbe185c2e8860f0c2a15b42f5860d0b6a170c2bd8565029222940f0810501e603c40068009101e090414884c306820e941d482290b2616442ce862b0c5e16340df84d10a3a131a261c29106e20dbc261843f08760c7c15685a70c5616e42c8830304520ea416548a593c6203a2f2c59704fd003e00785e50522079c076485d83ce04642f445e583ce0a4448d85e51375161e0d5814b0afb15f42c345e582d221740b081e7052210944f085e10bce087c11086170ba2235c30685b50b8617941d08317114a0dcc2fcc4cd0a2e13e22f2c29106820b2c1b982f90bea2292007c1e70bca17e43f68291084a178430b856d03ce2784007843382860432007c29113c2087c0f385e5052210942f1860f0af6051c2f885e10c2e18342b6800f074213e428b84c9021610cc22d89a989f613da29ec8a111aa0c5e02b80d31469003e0b48291084a179c2e885c30b6a14d42f086170ada0d0416482cb06e20c5c16e83030b7218ac29e810b0006047c00745f983ce1fbc2f2c29101db10942f085e70bca185c2e885f90ada14d42c3810b034e03b400145f5804e2a02189c425135217d2187c92d091e24ba0c0c31308360c3a0bec17d050a0602274c51909d115262e88548951b134426546118bf218424dac4fd084a139c50485e28c33183c2fa44e989d226d430c4537884a000c29b85e6941713a450583409517015c06980909513015c0034a8780a606e2299c53306812a160f289ca9507146423e4a8181a6011a2f9c6170be526f616c82c88ec704ac07e473d852226f2298c1610a6111c639e876308e21d7a53fc20b012d29f60c58435092917ee0cc804a858f11ec16389c30bf529ee200852894f3101c1bc4a779346051215fc1f9037209bc04442bd857a108415f432d865a0f6c2114a75896629ce1f1851094e306640ae4a6f851a07040ac4a6d80c20d2a281c2490a0529ae2078a6984f214a2179c41708360bca2e9c4150ba60342533c4630545153602a835f0691024e20a854d012517a64f7810a8b5b17a421245518aa216742d64a658c0a153e2ed854e8ac30dac15040c787ae092428280c70c4a176c2b04a63844e0522530c1dd02b1173603080068ab3184c2ac45418a8217322c7c62b0b1d156e2ed855a94bf061c24a4a5d8052001a520ca4101fd296e02a83468ba7158c2e9454d8ab2184c2eb453f8a7e153252cc5fd0ac718ac2b14a578c2e183252ac2251395294e09580fe94a30264027808c949f0dac1514a4d85720a7a525c29d1493159c07a45438a861542523c1dd020129162ef8424939f10944e782c69487009c51446018a7e18022d4c6030b5115de2a18576948301940034a3f8056001a30fc18d0646125230ec61f0c3916962d2856901ed15ae2b5810a8acf159c2d1c5d10b4528f61b6834a8abb150c2ae4a3b8532167e212859f0c2a177a51cc23700ba06e251bc291058d28d601380c2937727bc0864531828e15ec29885e3137528ce02f8a31804e001a4d5c14d0de902ce2058422816302cc0588006817f095406540bd817e001405e430d864e0ffc4d5830d08460b34517c393054528b60f489ca94570ccc2524a2980a2001a4d5c3d907b60a8a2ccc59904fd1bd621289ab028d0c36193830c8dd31bd401a80330dd11bd637a80310e792886510827e944f150c2ee45c78c3e171a512c3e50195288e1f480ca9443165c314c62b0c51287e16683c68aa7185c2a94a1d8732137a270c23303ee06e20a0c44b09c103e60cb825301f2056209dc141085204ea50dc253032e0a3250cc1d3142f04a407f457d8bf215f250ac1cd036d0e5e1cb80a087370e6c0504a1384da08ea508c26f01c115162a286170b6127e64fc856c8adf16cc2df4547807215bc3078546941f18ac2c84a0d86ba0d22505c5bf1413183c30c47f3839a07443f94a078bfa281631585b88bdf18542f74a0393de0422500c5e1084915562b885f90aa9271e4e382ca93ff27fc0a5452f8a5e000a2c0c169029515ae4ec856a8a7714ec2c049ff8afe27f600185378a6e14d22bac53b0ae927ee0f389df93be27724fcc6170b7916ce30785b293ef0a4c1a789e88ad314ec2b449f585260cfa4f9c5d10b8517062fc85c093e308844e549ef884a15b430b85e093db013c00349eb85ce11924f4c33f0a67170429989da93cf0a4c1a081ab13cb170c2e8858893c7046408549e183ce272e21289cb0355277e08689a10b0514b60d385830a5a15b408549dd83ce06aa4edc5e50849274e02a89d293b318542b249d793aa272c21249d5837a06a24e9c35d00e9274614889be939f26a42d949cd884a06a44e5c5e5139317e42c349c7800616cc307852e935b26b40a449c586ba0a8a164c2910591270e2e885b493830a4416e82c8937f0b244dec9b50b6526ee14884248a5703d400185650c2a14aa4dcc4251356052a4dbc60f0af526d629889b38bc610924d8c5310af6267a4d7c99f135b10944d5c57b1353183c2f149a782d626964cf810d134715e44d0c6170ad9267e0b5814a933b0c7c0c584350925) (q (ReplayFast.packedGroup 6 0x14e44ec8a010aca15b42d989370f2e2a3c16c829f05460a9415982b7069a114449d83670846147c27c84f307fe286e27d848b091a116a4ccc35b0975263e02a8348927313dc28a885b850214a23d1c1ed13c518ae14889b3140229144db89a113b218aa3cdc5ef14891e5e49b87a30f351cf61ad82a28c57046c22782c309c624e455889988c2f20140b487c88bcb0a4429b45e18376069a297c00b0a5d16a639e8a368237046c3f4456f8ade27d227ac1150879046e08d84f502a20a4421289c3136615b44db8147155e0b7440c842902a20a4421289c313e626cc2b689b7028e2abc16c8a1b02a20a4421289c313e626cc2b689b7028e052410f8295155e0b640b783a506de0dcc151834d13ea0e841d484f70b5213ec553845b091e23022d4cab711ed10f6247843c8a930ea430b453d8a9215fa27ac8a50235058e0f48a9a8237046c3fd8163152a14f43f8411b8236058c16e890c83c307b404141638ff60a442718151140210944d98a57138626dc2b681470292059c0b1821f0b520b2422f83a1075213ec12184f50a2e178426681e703c208a450785e48bc31fec1488425138626cc0a889b7028e05ac2d1811b152a18ac4b645a982a21fec14889b3136e051c0b5811b152a289a08dca950ff616a44c7811b154214f60b5829114022684555853c823705ac1b9811b0a7b0a4421289b3138626dc51b82c902960bfc1d083a9043e14f442d411d8522123c5008425136617cc4e189b70ada11e4164814b08b2145c1d0821f0bc1046e1b8836f02d60a5416c8ab7122629343cb8291140226cc50189a1136e046c0a3815302392ade1488a01136615942f989b70ada0f52550c16b052226cc4db8147084a27cc50085f308aa2a8423d4ab5898a11e2559c0270bea0c5c06983bb00820cac185498f8fe216a619c829102a210944d98a4513e626dc4ec814702d618bc55985a90f5a0ae44c74ab382a20a4452289d90c5e26cc4db814702d605a40b0842513860ce41b9887f118a16a43d68a4d05b228dc16482f9075217d447c462f822e18ba558ca93001d16a60a88291136626dc0a3816b148a276450089a1089e0b0c271800f1526211228dc16f028d0e961d282fd05950f56247825f055a053c0a9812385be048a156c16d0a3611e212fc48f0292051c22d845d04be05941ea824302470b6c076841509aa16a421c843b02460ab2557ca3708e61172556c00913f92a3e0a88a8e955707b40864aa983ce10ca439c2f9019a011a19fc291140210944d98a5713e626dc46b833e886728044e589a1086507ae0b4810c823b0b7c16d81eb021a042c0b3811d01d907ae0f581e101d916e6477887311720c5c2dc85f48b1b0c0c2c68414954f0c5c3de4aa585922a8e10f81be95430b141a049cf85220b744e7499d933a140430e85fe952b109c54a4a9f874226a254ec3a911b52a6e0de81a6952b2a543fd4a99854a0d341504a97822e280a54ac46d089e0b0c19c84e3001e2a544134437886e042a54ac291140226844d989b7148a27643f48a93823205444f180f10292077c548c1bb043e06ca547c9a907420b22544c169028d2a0604c80229353052422f821f1351263e4c782a094ff27cc4e183a9059227d453ec2d9069a0a8a537c1dd14a5289e16e881c9437263c1514a0b829a282c50bc11501f9282e16c8455053e0a9421e49bf85b20a8c14f834d054a1142257c4d1095d175e2eb84249377002c4fe498f869a0cf24b1c22d036d2426149896b11ee0b741d489be845f08bc484491b89f213dc29085090519242e0ea8a16921308d414641d783ae040246bc21f029122de16e800b05312296215882a8f4705443d1486f869a06ec25c485d83a217623d1c1210c5f0024079462b85ba003414e833b0591185e165856f0b5516d60a480f7043e16d230ac05903f606e2309c2210c1f06a40a4860d837618260a681008c07280452b84ca8be309340ae45eb813201c2120c1e90356087c12045e789f6123422c45e3839e17622f0c4fb09e9177e26980ec8bbb247c0e685d88bb72014228c4d10956114421c45d9846e01740db45d793e60cf22eac0271511174615282d9053d17261d48221059606ac2c585b68b8708dc51c81df048116ee02c81b88b730e8417c82ca8b6b06ec0db45ab87520d022d3c4910b3b180420a4241899a09041a0459b8526282a2cbc25314dd0b1e14882c68b2b0e1c53f42bf80b20afa2c9c21314350a5e1478296853b0a3c14e429b851e0a6a14cc28f05310b2e14882ca8b23176c2d540038b2a000a2c5c5950b15157e2e8855e8aaf17442ab458d8c0616ea2bdc6130b9115b630785f08acb185c2f545398c2a1822212c5e7084910562ec84148a6b175c20a44c38baa1052001c53900050cf6149833c86830a4c1a0431f863e29f21e7c259144509fe0d5857d029103b613f8415144e166a007c00f01da25444a9890912aa0a4c08c8151084a17842f385df0c2e174430a856d0b8615944f180f301e2077c0f68009037622c43cf804f01320234039836d069a0cf2076c1e7121e03b44c8898f02a2046442e80010ad603ca076c1e7052603b219fc4cd0682090628b81bf874213e2007c291001e06fc4b1890b12ba04645018291084a179c2e885c30a6a178430b856d02d221bc08581df03da22dc148800300121e8c027809914a2) (ReplayFast.packedGroup 6 0x8e42598349068a001402d836d13ba18ac26681ed109910de14889b30b6626dc5008a570aca0754007844f086e01840e38509103e134440080610a2e132426381df06da161c277834a900317d41d083af0596145417c84f30916087c246814908761e5e0a68a168beb13c43cb8348886f075414885f513b6272440384370fa918ae28f8521090e18aa3f9c60902910d6602f8a3306b2079c3dc45f594661eea284c0610be9114e0b08299094a05a414889b3136e16cc2b68a0114ae0754007844f1036114c16e89cf05920be41d089a9029a04042dd85210a12073439ec5e709ee185e12582388bcf06fc427450983b2073c28445bb8916179c27845098a2e148411c84b306920d1402d836d15261332229ca330f85075622981d51355114e0ea800f052212944d98a0108a626dc2d985650912051c0a58a0b15491296215892c83ab0584007844f052226cc50089b70b66159451581d5029a03f4252848b104e282c16483a10e7907560b08453089e003c14889b30b6626dc515856d140226842158149043e16ec30b81150fe6287408581df03ce14240ea8587102914263d18101032e057440a850913311fce08581df0b0e079c4074617801e0a444ed89c902c203a422780fd01fe094c0ea8827143a185c5388043004e1f8c21b87f3102918ae071804688a7113c0078291136616cc4db8a2b148a14e45008565085618ac0a680fd0202045425281bb09160754400880509a212b4229843a8c57113c0078291136616cc4db8a2b0ada10ac0a4821f0b76200450e880506b6075425d84eb0c5528761488a450a7228042b289b30ada26dc4df8a9f13a107561ad81d5054218ac50e84eb0969063e129818f05192a3e27c84f307ba213a14cc299105512ce25984f68533229c14c89aa9383079c08344b1869e12c24b8c1e7034d12b626884ac91ff270447f44a592e2067c14f832f094926ae4d589c1822a0a4450149ab801e23fe14889ab01f9071e0e38962914f10ac3fd487f837603fa2f0c1e7021604542f044cb81fe12e408a84cf0216132c3f0c6110ae117862f080fe8beb073c4f845c3923a07a4453458d939e0b2c1d488ee85330a644124371879a03b219fc8ff0c26256a16dc14d01f90a66148829905b626cc19f85b311f227044b6433f85b60a640b088a50ff605a414884250aae25b443f89cf004e0be42fa8047118a03340f042db853222943fd81690fc2290c43f4299951e10ac3fd816902c20a4421289f315360a6416d85ab0fad0b6e14889b30b660dbc1b887d707520b2416582df05b6163214cc2910532280452b842513e6170c0138aa9139e0be402385f5019a0a442128557067e07844574aa9867e24f214cc0a3052226cc2d98373154e16e411b8298954f273c17c85f50f9d0a661b982910b720a6449e49c18752270254dc42b152a1fea19fc29103ce2aa419f4a9582d21ef2547c42b151e1fea549c1ed03ce22d2547c1690522109453f87bd14861f5a0f0c37303c128ae17c8487146e0b2c16c83a1054613e4278821f04a20f8c0a48515029a12cc0804a219442147245bc2a9116d286e2d982c893e304040db814d11ad1f86148842514fe1f824cec1cf036925c6515819f033603f242dc2d905460dac51480270f9226fc3e147f194fe15fc2c486128f3328dc22a847a801f003c3f4458780c206e2079c2210b0d003e00780f3052226cc2d981510ada26dc0a38aaf09eb0b7440c40f381e6003c02a8291136616cc0a8856d136e051c55782d902c2052410f8a010aca11b4227879108521e641d082cb08e6209c22d84fb053e249c15284f502251e661a4834b09ee13e41ab835b0a2a101c42d479182d61fea08dc79104421e62079c11b1049003e079800f0fe124ee15c82a08f2f0f8c28a445185ba0a72079c00f02a21e5c27180f3103a0a444d989b70ada16cc22848f1844223c249bc4070a51249e27b84f304ea29ea007c42b001d21d627c84f104a21452427c2570a2920f610884dc8f4701840db4797801e046c215883c89530524102c57d035108061028283040110de11089dc86b30d2c1a4836d069a132c21b8296801f003c3f44299843e2782122c1e913e106fe02a83590691003e2718151001e03ce00682dd052226cc2128a450b6615b42d189d90592117c22e8299053a03dc07983cb048a12a44ce400f8236003c0df8291136626dc2d9856d08a2109c40e4451938a0b6454741bf884e20f2007c00f08a206fc216473d86ba18ae1a4834500b6101c150838f06f906fe0a88291136626dc0a48a4513b228044d0856d0b662a3c16c89c5037e0f043158a93103518ae3ea8221100d16ee50d84f2837f0a444d985b3136e05440a3816902c2052410f8a0114ae268427c85170a3e148431581bf0b760d2c002805f00b6038c023884f0f4621d22ddc36d071a13341be81df03ce16ec403462b86920d1402d806106da13340f681e71159176e1d783b50845114600787f9052226cc2b689b70b662a3c16c829f054a0a444d9856d136e16cc54782d9148a14e450085650e7a0a8c1a685db100106fe17c8487037e0b2a007c11b089e0a4416184e31366280452289b71342276400789711562249a007c291023626cc4db8a4513b228044d0862b089e0b0c2718451001e2a4c41c445182a20a444d989b7028e05840a4821f148a))) (q (q (ReplayFast.packedGroup 6 0xb2c1d084f90a2e11dc247896a81f7046c032800f01f60a641538291136626dc0b5814b043e051c0a68a01134216cc00780fd022a041c0ef82fd059204741d488e904be06e217ec291136626dc0b581470c32115455a8aa0854f0a6414889b30ada0bf447088db054e123c16e860908b90bf614889b30b660e945008565084a27cc30c856d136e0ea42d582c906de0b741ea8928854f073446c4299852226cc4db829902d6079c219814685330a444ed89c9140215944d986190b6626dc14c82a705f90ab61d482c8854f053407e81010c2604540dd88e1034e06a4247843b0286130423c4299939e2a7416540fb81f60a6408d816b13550a662ee800e81f7046c14889db139228044d089b3136e0194007829902d625c40a389c10376053408a80fa8533046c14889b30b660e9450085650c3215b42278359022a0a6417d892d124a0c3c17e843d08760b7422c82ad029e054c15384d506e20b2214cc291136616cc1d2829886b3068c14889db139226cc0e3856d0b6626dc236800f058603f407f814d0376051c0a481a702c22abc10f82dd10c22acc2e142fd852226cc2d983a51402159421289f30c3215b44db8147155e0b74162892905bf0d041b783d485330a445008565136618642b685b3136e273c51b8929091e10f421d838907a9076643385e3110105b607e80ff029a06ec25440ed844227ea032c00f02360a444d98a0113b626dc4d089c900ca03b416f814d01fa0454096816d03b20a6419f805312410b7e14889b3136e051c0b5816588521fea076c06502360a44007800701da05940a680fd022a04b40ec833f0ffd0a6630988df02d627020ecc291084a29fc19f87d082cb001c0768291136610944db814702d610a43ff8a7f11b903b614889b3038e26dc01380ed029a03f408a812d067e1eda076c14702d610a43db406582360a444d98a010aca18642b685b3001e01940ec8165029a053c0a980fd022a05b414c82df091e282c21d82ad08b228dc16484d509a60f3417e82fb01d90cfe0b58a0285330a445008565084a26cc30c85b314fe0e9414c8a3705920bec1d1825f091e10ec15684d50bbd097e02988e882db0014514416583b20014032811b0522291429c8a010aca10944f989b30c3215b42d989b7001e138c0a4814702da059455782d905460a7c152825f05320b7c21e811514810b7e029895a85330b6414f82a505460d341488a010aca10944f989b30c3229fc19e89f506e60b1421888e900b2226a12fc2d9053e0a94151834d05be017402b825f12b6123c4df843908b61354121833e84bf0cf44fa8373058a10c445a41d980ca046c14889b3038e28042b28425001e001c0ec814d020203f408a825f053229fc41c880d091e10ec0e784d1107d0a663e98359039e123c21d84d10fc5097e051802706b21ee4247843b0bc613443e441d9801e001c032811b052226cc0e38a450a7228042b2856d0b6626dc2128147155e0a640ec8a7f107220344df89f1039e20fa0ecc7d306b227c44df81cf0fc5019608d82911366276c4e489b7001e184c12f806503b228a447b4065801e097c003811b052226cc0e38a450a7228042b2856d0b6626dc0a38aaf10b60a444d9856d0b6626dc0a38aaf05b2276c4e48613034628042b2842513e6019219fc5010c3a1662032c29f054a0a8c1a6804f00ca03fc08a843d067e226c21bc373067910c62478439097e11da12fc11b04be003c14889b3136e276c4e48613038e07641acc7c3004e1f7212fc11b001e0a444d989b713b627243098a010aca10944f9856d0b660a540a38aaf05b20a8c1a682990fb61f741d2833d06de097a14cc11b052226cc0e380270f79076614889db139228042b2814d1416040408e81bb028606a20e3c6190b6626dc17f816f02671e640a3411b826610a4007811b0532113c14889b31402276c4db85b31342295c4e488030bc2076451381c683b30a6414889b30b6607621a2c035009107664e282d903b104ce148800f0532046c42289b3136e16cc5008a57089e04cc0a4814d020206ec2188345038f0b241d0881300c2071c2848359069617d41198936868b0a445228539140215944d989b705ba0d1450584570a1212b44b94431801e0a444d989b7026605240a6810103762732099c291001e0a6408d89b3136e280452b844f043e04cc1ac8812868b0b741a2435980c214243d181b9151e077c493851709d628f4266434585b2250c4df82a306b6259a099c21f0522003c14c811b108a26cc4db85b30ada276c4e48a450a7228042b2844f044204cc16483a109ee26a40a681010376179c259834900be016c0d381e9113904ce16e81331039076616483a100aa28320eac1ed021504ce16c89bf05460d6c425411b884e076414c800f05220d644d989b7028e052c47f821f029a0a444d985b30ada291429c8a0114ae10942d181d5001e10ac07e81010ff2084c16e88b705920e8427c84f7068a145c27d84590862017c030811b086e04cc48d443791c60884491434589a20d12218c34b06920db41a684c708620a5a1a2c4f909ee145c27d84c709560db41a6834486b307644d584a483b30a6422988a702d20a444d985b3136e15b44ed89c91402295c4d084250b460584007844f086e0b744e782c905f20e842dd89a9029a050c08081cd0a42145c1ac873d03b2) (ReplayFast.packedGroup 6 0x13c4494c2710a51248e0f281a70556042a490c21708a9246e4d985ad136e162c309452f936e14ba484c22103ca269a449c053112522d614788b48877002c154843a91ff05440a3489d913a06aa2cfc59f053923de1e182d491d30ce400742c785fe0b1a471c053120d2386028805311c9237e029894c91bb014446a48d989a20dcc18b48cb86e6175a45ac221150922b60b589de8aef014c2bb44a180a622b224fc4a1093e06840cf80209127014402788929163013c45848ad80aa2542453c053127d21ce0b088728afb0544110884b0afa275244dc2230295225e02788ca8f9b013c028889a8c0f01443034627809e1f32303c04f112d15de02788ac844b0eac11289b48abb15743134125824a15dc303489d8156157c2c4487f8b1206a2430c3c305ad216e11389ac909f054411089ac908b0464422484d8aaa0782425c221029121160f2810a907f105c20f830a8bf70eac2b645df884a15b42d185de8b3f286c2d0456f875215bc1644431851e10c2090c2a9024110c62cf85fa8243048421840c5818a02a2273c4fd09cd207e11384e68b4b169416f481388420df2407c26b051913b627682510a21116e16b85b908b5200e110814a900308844eb47f383f617da2efc5df05391f8e0b58aaa8fbb01840da47a5844e267a1f0c3d907c20b523ccc1190f311e6e1d482ca8f3307b408587e115191e4602d837506aa0d1a39ec05509811bd61de845908ef11dc16b469b93f20cf2337c3a114d918ae1d489d08c230034305c28f0a6d18261d3856c872f01bc1cb80748bbf0e842ef40fb82d603ea21fc00b087d175e14985d688770a3c51d4195832a10ea127c00d049d14be147852e8bcf0a3c5254187830e179a2c6c2e70b19124619184908a070f5c281414187320502301c061068d135613884d4887b0f9c21e41b3839e06cc10f87f28bf7002c154829a8bef01640da45f5850a05622f6c3dd0a21124e0c384928bcf11cc24942d385c20a7c19382d2812f025c024450587ae14122cec3230b3a187a2f1c30905ad12460c684908b4f063419185a68bc3146426645df85b20b5223cc5f308f109a61fd826881db05ac07645dd841a080a2e1c05d045606da1efc3df01950d9e0cc804c86c30d841b384228b770b9c16a436f86de052a2dcc2d5064a0b5a2cdc50709ed1206240832909451216234848508d516662c285bf035227d40dd834d00e9039e135810101ce03fa23bc325047e0d2c23b83488b1b114c1ff82d48adb0a4c4f4438986e60e222b2c1cf01fd14ce1b989e6887f0aa4268829b0a6610fa2a5c1cd01fd057e00e8023066a17ea0adc15b0512057a1bfc18d0646124a1bdc37f08320dea2a2c38f06f100c6018826701a109ce0308273037214fe508826f01ca0ddc29f427380c209cc04380e50a7f100c1a5453d875627d20abc15702aa0a3229ac25714e914ce2d185ec8a4f299c25e450986120b4a280c279081e0392275c41705ed135620084ef0a4d0cb61fe832c826b074c09a80fe89a70e341be44c98666128a263c12b05eb03f412980fe85e30bd420f82f089830ef41a5432d871e0cb225fc2ff059512ce30885f6895b0f6c17740e7841e12b2043c273010e1024073403985fe0b2c2a28038895b065c126828c825b04b407e448584ae118453a82a2881b121419484a3061606040d0840d008112161948485032a128a255c46b08ce0cbc25144a580aa0d7415182a1068e0d2415b83fd0659127e199849e88ef0e3422dc405084511661de82d488af09bc20180b701c506ce0e781b288ab0e4426f414184360502229c2e705a510f612d84630a2510ee2218483094510e604f82b7003d08fe1ed83e1069108f611e8281047d05163cb814488670a742d1860a88630034524829a84d309a428e44159402159421e43e58d3601ec33743d58a7605221e6c3ad13a10e960fd808886270c4c54141a793b627240d340cd819a058402343a38052011a1c4c5190b350dc61b9853286df14f401c435980d6022a18bc1e90c050c3e3cd845e85fb14e452242df801a0a72108c21103510b160ef81bb03690aae08a887e854f00ac514429982d6042213ec61d0985097e1a7824f853a168c1478424842327944fa41e389a228042b2843e83b305ac37a40978a96156404b41c78422137a0a9c4150a6a14fc2ac804904fa025a0a7c0cb04aa01ca0a1c3e5049e032a099c0531429048e12c815c823b123c3cd845c820f0bfc0b781068237016c1a340658782017c1a4400f80ca10a40074107852226cc4db85b30c3204ca07dc1b7036a087c0ef89a4801f03ec00788ff0ff503ee3c8811a80cb209403280fb02360a444d985b3020e0b241d487d6820f0a444d985b30b1a0b7414889b30b660e945008565084a27cc30c856d136e0b1416f890881f7019407d811b020e13d408e8826820f046c14889b30b66058427a8a3708ea206408381df14722022083c11b0522280452b89b3038e003c26684c906e6209c2688aa703b103ee07d811b052226cc2d983a513b627245008565038e01940078107029a053c0a980fd0202045409581bb034e06a40f481e3043e050c09182c9023a0e8443d83171181048e16e845512d61e9421e82ab0245041e051811b052210944f989b3038e18642b685b3136e051c0a48161155e087c16e8107058a16e41b98340820f)) (q (ReplayFast.packedGroup 6 0x1b3621388b483c3141c14f858303c2119200fc099003d1b260028a1c88730adc21c809f009604bc01146b58d6a1b2426286cc94eb147c26f828b0945285e0cf813c868b0614009834487e70fc41f98722843b0e7410e84de91e72a2c50b88f28c6f29d431b865c94eb005c00986868fd720cc0a887ea86b70b84211434986b60d22539c1c912c512be01486f485fb0bf42574a6f91ea13c2533c099011129960278a5101320a6c2a282a094b307440da4a4b80161e22524c1cd036e039c0da4895839a1fca0e7c053039d000611080008953088c254400180022252520c33108d1203e125880e947b0ffc1928422947705cc0894a2785020a240bd4a0780560efc23b40b18976014c0db80b100e927c60d68926933b03fc011806b054104fe10c813e87d30a7c150832513c902fe1e783e9017e0402026c041009a011a19ac099003b008c00e8335057515ae08c81e70ad627c2207c35d00c9053e0a7807087d70ef41a443e194da0f8422d425184f2103a058c25107d602c4065438b80ae28fa049c3d30125049618f8017086a04920c3c187006e099c5134303863611cc0c38a07060508ce11984f904ea06e2068c26307f2034200ac01504120e2c04a45b185020a240bf41938326012a282c35705450dfe1bf8a650b61073e0e7899c84930924282427d87ae09f42814449833e112426442b5856a0a8218ec31d006628de1fc85d2881f103c0714a2d873a087426e45b1864616c24e8c7e90b770544414414189760502195c3a713a10c3622985bb061a27ba026c32b009928ae1938422944f29640684567855224f214dc40901120dea07bc00d01ee159c14d4817944e205c11087e4944f089c11187d28b630634024432d80aa0d741964555878228e404385d884b3001404c806f04b227722a3caab019e151a086c403081229b2041c10d0aaa020a165c2ff0b620b2a23cc48f08f22802471c04f11c504c6097813105192896158829e943b0d6c1964a1b850e084c4ee4347871a0de2196c32d068d285e0028042942b092c146459f869e167a0f0c19b099103360f080cd155517e651c823703be17e22f1c0290bc5269e24689a6942313041de800505ad283614985368a1300a42844a0b82de27fa4fdc11901e127e63848721006e1b922c0c1df043e161a0f5c1eb0b0127c600680f493df0b9c14f49e982d2280a4f3c2ff02de2a0a4d1ca8903d7268c0f5474789a21d1a31bc0190c6d27961b183690845277e0cb813e838304a40e080fe857f043c0da413b80a606e4142826d057e23a404c813a93771004536451594da116c1c6840506f9143e2878515075e0f8c22d445589be11541ca834691fb0f8c27848f58a5229ec2038a6c809b067402648f3811a038a072c0e511e626ec4ba40e581ca260c1d688f481cb0ea41d388fc815b02b407248df86620bba0e7c1cf11bd048e0cb8122810f06b40308a6d08b601b405e80c1004e021a407c20d101d0816110820510950f66283859b09e610041ec83c693bb01bc5128072910b215c44283ad111927560fb81fb01c5116e030834887c30f8422d496b83e201644b585f6939f10a425541b180b206c22eec5870bba1e8a2d8c5b1138317cc541496b83e6254e10a8088836307cc0e181b0926f0cdc25148f780a606c2474c1fb0225238e04c808a91bf039c0db48b5897612d41cc88af842e137a24bc49704b711a4232825b14e511de23b82d488b70e3422d432d85420a8c196834890c3077407f4225852608920cac3330329179e00685e6830f0c6c0c34801805623da2efc02b10c114b6080852d01f9093612682388483141c27840a18142107406541b38366216c0d982410acb014c02788ae848b0a1411c42418366090449b8626848306cc122828f0bbe182c1d488e9048216b440089d10a76159416c89731095177e0d98221001a091414785ad109e177c4eb858b04820d342b281a903762692305c04f1179159602788c68483013c46141b383662384122828f0b5a1094500858b13e6295c1b982408997014c4a941b3851e266430884cb11960d3c47188df0b5a109429d896b0c16159408781b28c1729bc3ce44cb9332132c029891e8997182c00688b511c607b41b988cb069a0d3c26588de92e705342c1c50708d509162c18245129b014447e4583848a160c47048959366276c4db89c90c1d160e1228223112905160b58109929a06ec0d485830b0a26844db81450211253607f8101022a053453b8108912b216c4b988e090b7014402788948a5f014447d42458a5e216c297828f00a609144a7485b809e2322297c52f00a60a3c4e7894d0c22241c523814d10b514be297842b044e013c14789af13c222a24d7c3ab0a6514be0298227075627044a589af123e184448389f7129a291c0ee814d14a6298c297879c935f0a3c4d749c1809e089c1d5828f1381273e1d589f6938313a4462853383d214ca4dfc3ab075225fa4ddc3ab12fd26b620385249357141c2cd84f3095626a61428a7a8a5b06ec08a852c934f0534234492d8a0e24b42cd49a58a0e12ea4ccc22112e70a3c5164971851e002c29b496b851e26ea4b3c16f029522b60f2822311591a6e55583730d351f8e50089a10fc5177e002828f0bbd132e0ee84ca92b726dc0a6884a9163014c458493f875a0b22491c9ef124524de147891a925b) (ReplayFast.packedGroup 6 0x82439083f70125025e12e82490d4d005631086230ab2180424a87170cf6193400a870e812b10bc22784e314d604942038a7908460df40328315066201e41e7807d80fa104404a85ff0c3a13fc39083f90dc9025604a83f90c92187c38f40958dc6297c36c407d80fa1a9438986490e3e1c6c39083d7070a167203ec09500fa1ccc38481870dc9025636f8707030e1c9a03ec25d03b6186c1c285630db61c14018864680e3004c28384b5088a141c25a801309ae119403189a5042e109c0e5807d05c6177c21183b900e2091c2cd407d8a0e269425a8217002610a42138037085e018c22784a709c601ec04b831500fa049404a871d0dc21c54392872f07f202da04ac09507e20fd436e4095812a09dc39087330e1227e418140958e1a1b7c383871b035e1c9a03ec097062a01f400984270a0e269425a8217085200dc2328063089e129c27184f3016a03e41f9809502361314350870b04c21c3208dc3df0e5503e638e87310e2a1c9439783f7016f0e140ed40978026109c2b0850708ca072c17740958e6e1314388407d8026109c2838465039624b420d83c680f7141c2328a6b09e6090405b811b08ad00de4f8892704d607fa00cc26d031d004e2838465134a018c12984b5042e113c25384e309be087449088b5084210641c081ef024a0b3403e8561048a177c1e78037002603e41f2846d0a520a145304013879e0454012801300f6006404a809704a2082c1f8831903b609f4335420b8d8e082c3ba427d87e2076c369875307a600d40a942518d9e1dfc105c5950aba140a04bc6670d961df43bb87710642025a04ac019041610d418f87950f421e9c30289990ab6025203dc39d064201ec33886950d261a3c04bc3f104f901ee190807b0d321a5c1fd869080f7005c1908435063e18142c882ae80270f3c009839d0d0e1a34344868b08821a1201bc19900960a340148279008d004e1e7803708fe004c2158a68806f0f3c23f801304f2094428081ff11e5004e009865d0eca1d743b3873f0dee0f5c01b401387a6004c33087690ebe1d0437c803784ce01ec18e40138026195432d86450636099c01b865f07e201ec2e940138316082c00986e90646025a23fc63d0d821aec35f86c30d7a110619183fb87e209da1f2c44107f6191c38c87150e2e1c4c1eb83e487f711fc1fd8321049209f4311860109221cb41f8871e88ff192c32484d50c9d110635286a30d4e1aa435583f10632076a1fdc7290e5e1c8439983d307cb0fc42d3439d8c7218c431a863309aa18ea166c507116a269425a821709be11941ce84f7059a09162b08244873b07bc28384b5134a085c26f841904e2121c29440b5816a0f3a0f7c50709e6090425a89a5042e137c210841d116a1194031839d050a07bc1e183c78ac20bba0c6ca5b078d02e60c680b887bf1cc439b87230e6a1ab41c1831b04f90e764d2839980c60dc61298a6084ef0e0c0ed4261870a09f212ec3d109fd076e1e881da848f0a140f74245883a108417742078336128a0f7c1d10499076e261861d09fd072e20b83db125906be03f8186830b081c082826103dd049613b818e8173081c0828124816f141c279824107b6100c05b83c6811f0f6c1fe842280fb07444d240718482166c2918a1480c7141c23384b50882018c28384b5115e2692031c58303b609044d2850709e6092c0e5833908ce0cbc25a8217089e129c2718381073a0e641c88071035e02e40d98063048a0a84123846d093210ac241880f051a0974137808f03ba04f445c807d030a0fec2da835284570a4c1b840718a0e12d42c181db048213cc233832f073a0f6c038814e83b7160c2838467065e12d44d2821704560f6c0ed422b8b06141c233832f042e166c1258271051a127424c892d083229d2038c3bb016a108c1ce807083b7100421184d70456148424c81db051908ae4d484a28397141c23384b50882072c27b847f09e5072e28384b508ce110410e81cb06da296c4d281dd03a2092c28384b508ce11042c1832f042e06ec22784e304560a14138823504de128c24082410d9a10ac26f856107be09ac1b6808f07ca22cc45188cf115615ac45d422b934a07441258507096a119c2208217051a12641158239017202d403843e587020e6403e424787b60ffc50f407d848e01fc03e86770cea19b426a8678848f0f942d783f500f619fc34082470d0516be37786ed0de213561f88247863209f2115c4df083224b20e5c22b0702072a115c22b134a07740e881db0b06141c233832f096a085c22784a709c616bc1ed842309ae0e741cc83910ac211fc27984d5048a11b4215849909060f7c50b828d04ba09bc0c2824707f70f4c1e886d0848f16d41a841858e961de437d877b0e4a1a4c39d8185048e0fec1058a208b6b17142a086290c4a13fc38082690f01091612284a289ab0f6c1e182ee88ff141c23384d508fe26aa2d7c9a503b6141c23384b5042e09042cd8271051a1264294422b8832072e2838467096a269410b844109bd034e03085b70a7616bc4ec81510b6903260fd802701a625ac0648a8704620a3451d8173033a0102064c0c9045602ea0e2c1c503960a322a3c1710a8d27061de82d08afb1f5c4168809105215f43f4458d85ce28bc4f7445385ce114c2c68a1c8af3259c0b789c10af1226e0b7889a943b0a8c14f832713c9)))) (q (q (q (ReplayFast.packedGroup 6 0xb461b5801280ef01dc08042cd83ba291c2b0839b00ed09560ee8a4706d6149a00dc1dd148e158400d807680e70264027836b054617ac039825514450ade15c8560841f07fc2d6413d83da0aca03bc36b00ee0a8a00fc01f15020674107813c856707fc2f442af8d9217320d3c1ff034d039e0e687dd01ce1e8a154c1ff0a550a860ff853683b307fc0ec429d83fe276a11cc3b907660a8415b8238853305bc149c1ff13710a461548818851f07fc501427d880a204a13bc151102109be1d383ad11cd09b60ff8a0a84d709ac1118221120509ae4b2822711d5099e120840b125904760ff811d0ba2105208dc2d1060a046a132c33313dd09860148452806b00a40b7803484bb0e4c1c7860284a310f428982570201093644684fd111507fe0ff8293065a2092125c48f104d00c6018883a8493017451f4247832e17c200bc875002e24e2122c40710e90316062807484730acc211421384260d5c4e08a2b053d087618889c0810707b4041421385ca0d6a0dfc3af037d082e1fe840505a10826196896883ff0a3c40c41ef8752076e3158a7d0ad9072e4fa83a7069a07264de82a2838f108c2ed8377069506e60dc824b036906f617482e3084506be0f681d50fc213320c7c0090f0d04a60938129051901f614e807d0b4206ec4db88d70f45063626e8a2d07220232077c0ef1399020e06781690105062e03084ae81e3054407841898a3211e2056c32505dd00ee08c89e88047026400f8023033a00ec09e8283042602b4037418780c2143c12b8962811f0744047412f825e28ea0c2c1c90b85021e2c380870f45060e015805f0de9054e3c8833481f306f407c40c380560f0c0614047804e011a09dc963036a07c414641258b720b541748422823f047c14c411b860e108a082c10512c20eb44a8410587520eac4ac40f982a212a206fc2d90add01de039807700a20f3a068c06b03a60e6c15040c9896e12ec1ca81c6818f014c52440b987b2004a05bc1f9027502d614988d88167108421c40b18ace1e7204bc4850201016602c80c88127017c503408f86d602c2045c05314e502161ee84ec80fb00342d2407b80ae022a038c291138d018e2d6853b0a35012e2fb806b0111012619b8a40806b05ac4314033834224da018c1510fd900664548373125500561368a270471004e0318013134a066c1b840138a0e26940098427002a13dc2798a7b050a0e6200bc40712510056009842700f6005412084071259005603d8507096a269410b806304a6119400984d700fa01c400c804b0852109c01b8445088e0054217844f094e138c04783fd09de02d418a837906fa0ce4032834300f2005c01880f9006a0f4c019808500920d442e785cb0a86180405b866b0ea60d1434c4049870e0e143464033808a00ca01ac7670efa1d6433480b90e9d00ce25383d30066062c04986050a820d441c28743006a198a019c7030ed619ac3a9826700660e1451b403180f2113c1eb85030c36188431185630b1e15ec3008049016e025c1a88413070a19843a080310df1025e3b886fd0eae025c333404980f2113c042826f051a060c24a824d034601243a681850ead01261a88387070a1a2a00bc079094e02cc042826f0a7e0a34017818300921b1c36986d50d821904365867307ee0e1400b83d102a5012624a85fd0c0a17fc314854f0c3a012412e80c701f1012631f86370091031e36b86b904ca0fdc237851c8167129c02280b3018e03e432186d3006a1aca063c4ff04ba104436586c50d62061c34e40b38c36188c2b18601016602de0c5849481671b1c35b869f0c82025e01980d080f7141c25a89a5042e018c12984650026135c03e80710032012c2148427006e10bc22784a709c601ec04b831508360b8c49684ef016a02cc35a825d0c4618040c6822f0306125436a86b7098a1b3a059c50708ca12d400984d700fa01c44d2821700c6094c00c804b084e025c171841b125a01ec22784a7018e028c0c640978a0e119404b801300fa12d426b8423077211141e340978a0e119425a801309ae01f421184450482148c1e3850708ca12d400984d700fa01c44d2806304a6177c0e8823880970cc40cc83670096108c146893b05de037c1d1407b934a141c25a821700c600640098429084e00dc222846509ae01f40388447002a113c07c807b08460fb404b407b889e141c23284b50026135c03e8071134a018c2238015088a085c2148427006e006407c842f062a106c171892d00f613bc02280b30efe1d6c26287828167062c05b84950c0a1644059803588e600d41bf886503ba045c42f40f98ec21d543a4866501721dd204bc0130a0e12d4222846509ae01f40388447002a10bc04b876b0cd61df43a983850632005c0c48035055e154402440978a0e269425a8217002610a42138037088a119426b807d00e2111c00a842f089e02dc2b08096816f196432b810508e624c204bc18b012618142c885fd140a0c6c04b80b38e9e1d443a18383002e0aba04bc31b08e600d418082c305dd025627b840109e5024e18d849480fb109c0e54071864a28f40598240802b141c25a801309ae10bc23289a500c6094c10b844f094e138c03884270852111401b81cb012a13cc1208019016a023c1fe831506620df403c807d010a09bc1468183002a025c39487370e321c44355867d070a) (ReplayFast.packedGroup 6 0x292c150421d8a6a11920e9c1d3054108664d689bb0a49084e1df802b07c1079e0b781e683df083c29d8a6283db083c29d889a80d301941e0822f00d202f20f5c27f029a14b20f3c227052507560f382b30556069a0e9c7b5001a1eea005c78d00162082053c1e9014d071e1118302835f03fc4ef810080eb01d4091c0ff024604020d5c1d301fd05c617f8171062506460f881f702760a3412b89f0807305bc01c418b8b1215fc111860e803f007c0b7836d0cde0b2a0bdc219143502de44a80b682970f9c128413b89c204ea00dc01b10c1050e173846a81f70b9428240f380a6296200ac0e9002900de106803681db07ec532401f85fe007c2c0857881030eb4039c2270665007e2f084b313cd00560a182e300e6007c00a81c680e7014c00fc8090286007c07d800d065a206200fc0151049005e1d4822101e61724439889c802b005c00a801f02f605aa00bc01705c601ca00bc073003e005c05287cc80e7007c00a80ed03de224a00ac081003e0054039860b03ca21142b889c9035608840b540818316007c0d9801509c622c408c81ed06e607540d7814b068a1e642b982690aae27cc3168081067a0d042e3838707960d4a0c5c01f002e0054265413d948602943eb401f803e050c08c813c8287005c4134073802e0054418401f83222834004801703161f3c2ea878900e6040c4f688270f1220b400f8119028506460c68a0c819b02940b54017832205ac0528017032203340e3c055101906f623d82d9134d04861388616819b014c0c84017802e06440c5812111c200141b985ab0a9216f417c855313420332090c565032103b60d98576802f005c0c8801501da109c0b5822102422424174889681db064400a88b1084e0d144bd4017838e005c0c88427000a00540768a290fad03b602a80ed132505ae02887d6802f00540c881c7084e005c21381bd127625ec1a6816b01da1a6c30341c78322005425080150322071c150800900a61e7a0e3c2b7032206cc00a88a6837b06cc4b440178f52005c4bd4191832228c40c54191832220941968193831a0a820c8ca0d002a1f5c4118009031a037c3c4418d801a20620c5c7bd030f0a8402dc16900b505f629c832082f70ea4115414b909a07520a1c2a503c5029e110830480e30d5c053807080b7016c147412185d2265a06fca4d01be24ea085c96d149a1eb207dc3190ae6046407d40df869a037a07dc10b058a0aa2077ca1113820dd41bb81bc81d70a9c3eb4015854e1f5c00a87e881970d3c0ff40c5869a0cec06240a5844203ba041c3bd00c20ebc1a48187046629ba02dc0eb0739008e0a8839c802b005402d800d001220643c48083104e008c41580a500761ef2052c0290bc60b4c1dc89e50471008e0118826811705ac14740838672109c52682b912760b9c17082e50ac20d344f28363077221d44658a6b14f2238c3e740258a8a009202dca0d002900d60ef81b4802b0054412401782d60d9a00ac035077a153402a8017077a13041f5838d1056016c11f801505ce020c109405b877a270408d848711f900562578017105613041f5838d0146040c1de8015037a15f200ac4170836082c183851f05ee13e42788461002a122a00bc399084e20ac1968017009701542574017877a1ef400b800500b60b5c17c85470f9d005e26083eb071a0d3421383bd00960ddc00b841f047e087200bc4c106ee0fac1c68427077a071c00b849b037a119423489c10a1a05340ac8197064e268c145844d03be0632025c37d0416101c16c84f9043e267c0f5857f0b460b7c49e81e9117100d61de845b06be00d40c5882b0116012c3de408b81f60ef4536845b071a084c1d780838a3e21d2025c169077a062c01a804b14da116c1c680a304e6040c216808306ee03ec08d81bd011621d40658489014903ee1de845b00c208fc1f189c1090e13c2041c103085a0ef4536845b071a0d341b680610466062c051837d0a2a177420b841b0416147c0a18875057613c4230848b02f6064c145819100420e5c0dd8083118222e4090878e8097109c4154035877a29b422d83e100c208cc0c580a304e6040c236817d006a23d427c8143014a0ebc10f80a304e601840a5857f0b4603ec0d6804a875f0ef4536845b071a0b9c105821280970e341a6804b06fa082c16c82df103102960ad89d10d5e1ce405286e6873b0bf4544439b843e0a4a1ccc10308da10b20e3c05b038d0e4e1af801287230c642bf421789ba20f410b81b4871f07a40d34385844603ba127c1e9060902e605c821f049d03be10782a10a7603bc0a441c98ada0d3418e89c303910e0600482a086f305441ea820e86e30c6443f42fd8a76083a127c013069a0c7c12789b705b225cc0a441ff83fe0bf201dc1ff007506260ff818881df07fc077436783fe2a5a031c1ff00c50d6e0ff89b483c707fc0f1435783fe27fa1a8c1ff12350d160ff87e2868707fc491433f83fe213a19bc1ff14a90c3e0ff830e862f07fc18b431383fe0c4a199c1ff09d10c8e0ff8aac864307fc522431f83fe26ca18ec1ff08490c6e0ff8a00863307fc4fe400383fe000a182c1ff13950c0e0ff89e0804707fc08c833e803f007c01142ef865629f4304402394ce2944204802285d307fc4eb40d387de0c0a03ec15105ba0034069807d05920d341d0845a85c7079c16ac1190565)) (q (ReplayFast.packedGroup 6 0x2cc01489ed0242033c40483430f9d033e02981cd01e900d601a87cb0f72109c3e38223028901de00d80cf00ed048e0bd81ae824304e415c899c8223088c0f5410591920d0c4a740f582460e5a079c44f022203d40798105024209c4521835106862262090c86b14860c7c504813c820b25841a188d081eb044422780f3024203d45218143063e282417789570fb213f4082881e81eb03d4177834310a1048622780f3026e290c18e81210686227c53f88cc826f21c41a188548223113c02780f3022204dc2ea8841063e282409e814b86a21f6a09ec95f12a2239c113826f09cd04de435888d1116088c1ad82a91109044622780f30222175409b813d02870bbc09fc3510fb104f6177880a826f175418f829d063a26dc4e481210c261f92090c95914fe23b2088c7cb05de1efa07ac2ef10d103ce02981cd020203fc12381b680ef291c4308077032e04fa076c1cd020203fc0d78197050e057201ac053039a152c08a80350565038606687e8819f0dac2b08861149e0774225814b097903360b4839d0f2e0a3a05bc2690ff101de0ee8076807b00f400440b3826e06aa002c0e90009005e00b800881330f6c1e48051147e0f12041c3fd11c502061768369054501c64e881d880c30b84172803993ca0ad4211402585ce125c151401f86aa053a004c7e9000b00140e9832d0049001621586110012020c01280051056007c4174009804a0024196896c80130014012855504e6020c16181810012018417f816f007201c404088b901320e92038c071053500e60418025000a155403084e111ea00e43eb407180c207c40fd8429055e230422a88c702221d1a01cc16f05fe01c401c40098aaa1f5c067806109c223d401c896d0542002425287ac80730bfc0b7803915460dba041c6110106009410480250f9e001403080b68107001401280831046084c10c82730fae033c4178227105605bc28c86eb0de616c45094083810625a418e8323094a1ea2041c08310310096150818d085220942158024814703940e44025800a033401281810f7a20ac0518823011e02cc02980ed105a0bfc26c837b0f9e13441b98772819b10ac06687bd049220ac41781e70fad033601282490f7a028c3eb808f0166014c076882d09b213841bd80cd0f9d00be4f58265005d033607084d1019e0dcc37f40b980560c32002c8090f7a0014417808d83da2292002c809000a1ef2031c063085625ea002c0050856208c046882a814710a4413408d82de018c0de89d0800b1ef43f480b9011a10ac00280cd014620941de845905ae16e4133823a819b10ac002830d019902e604680b901b70944064c055104902e60468005061a16ec05c40a38852028c06680130a0e03240dd80db043e26ac2cd84f304a617d453d40db80260d340d482110b0a0e844db826712ce177c47c40cd8b76083c29d851b1055028e0518221019a004c283834d019206ec10883a1048204842cd40c9896e03241ca84df0436044c141828b02fd0336110833f05322612046c42b011902961738800811b001c015882b02de0a4c11087d6810300340c7403d9012005c51987d7014a1fa2012c0090f11005e412803d01021fa400b8a5d004a1f3c1b9831d063627cc52b8341074217e43eb83a91045009627086150fe603341168009004a1e2201ec053010100960fd812f02620a34089821512d6023406d803d0049033610785690c2a1fcc10f81bb05260aac07a40c582a2117a040c081101102560098507012a0d82040c081019a1fa205cc0b9063e083c4db858b1096058c29740b993a20c7c4db884b10b502a60a8830e810302044068081027a2442040c809002e28c43eb80a9010202941d480ab122e27dc0e4890c81570ea4009834d0ade27d416c85bf12b6160a054c01714ba28c43eb8081121e0884174897d002602e41b589688103297452187d7010227441d48221063a08142af89f3037616ac06289f48103243c19f897880ff0ba441a402f8286081c4f54017904a0204029801701e602040d9802f014a201a00bc42b002e07bc040802f137e01fc0e4894480ff089c2fd831d069a270c15182d9127e14cc305402f82d6020200bc1ef01020014017898d129e25fc0b589bf04420c7400b855f138627cc05580a90f360d044fa83f504c60f4c17d807f0706174a0f7c08100a602040f78251836620620f7c82f04a203cc130827f04ee07bc3e9427f905e09442158223105609fc3eb425180a20202079c08100a2241c48c862711ba205c4d74081904a10ac0408a4304a218440794251885602043088a4304a103ce46a891512320eac16588a113ee07ec079891684a3241c46a891512320eac1284081948629743eb842b05c625bc4b4808112d90b8e17b83ab044e0b8c17cc08110550bde4bf89bf03910b8e199897a85bf275402242d385a61d043a2846f08e10b4e0b0847108ea11cc3b642cb844e0e2211dc4eb0621071622d84d314d902de0fd87f3012609cc044806b07d607ec3f985870372070c05b823a836b07140da429b8736161a076c1fb013203b4528829b068d0b161c88148856f001422942ab82c2045447442a994621f0203ac1dd00e904260b48108837b0bfc18f80630b5218640de427f87560cca0f5c1e503d509c61a1885284d300343f3425780aa2972128c223066508e629d87a48457) (ReplayFast.packedGroup 6 0x286017890d002a25ba006c00d0fd1027e05b82a0813710ac04cc0310ff5025e0ff8a9903c5022e1de834b07d60e341be8417048900c604586110061023e0e1828c8117000c40c4083822a0472040ca71004101fe1b8860d058901de27c8a6b0179007e04f8055083a007a01dc03b13b90186111805b853a083c4e4853b0c1d00ee05083968073055c07e4003800600d600a80318fd200be0ea8025818e2022011c9c502020f3c4e94003865a000a008c0990071000e08180110102000c05f80610106008c01282e70b1a098405c89ef0546025c12d823d04ca00bc1608423023604d4200840302ae08040ca827a804b004404d80028047031c001c7e90022020400182e713de0a8c527825b0076000c00882e7149e0092001c0230fd2000c42083851019000e01180030062202c0e3883680630bbc0e483a914861f92001c7e9006a293c16c820f000600c201ac0230fd200d441b880b044601fa01ac2ef030e1f2a011c0230022023c3f48081006a0b9c4f782a304b600ee01d802f805e132414485108077163417382a30102046c1d0834d04c215b401d4035806a209201dc7c1007620e201ac0230fd2023c4138119104620bc416832b0ba2078a018c7bf06561f2a001c05b0005008e008802305ce023c012c02504c202e43f48a4d052a00c410787af021608e43c94023904a00d4213893b069a014c03b8a31004501de41788230f7a05c441540358fd2109c3c48117011620aa018c117152a0a3a011c0e50ad9004600880e9006a01da008c8290fd2004401880a300462974028881706f1008e1078569004605443e182d513f60de40d287b8814700c400887e900a6028c52e80b28147014c52e80230146046443d4031815e0ae42b08011015200c43f480dd14ba0144135881105d2211a057c0a90fd20c844ec80ec815300c400887e90046031415c8561019e2974028857c806300443f480530062297406e4031811e00c415c8a4d12760b641b1815100a60c842f7845d0146123408a8217089900c60298a5d015d00463f48011006202a44248385102102a60a88321041e008c4ec85750152278c4fd8379034a034c3dc40a980460de405480d39486205a054c88f044621b2018c0110fd202a441d87e9002202a441987e9002202a40298843007621f4518884900621f7a054c0a30232209a051c321056627641bc81df152203c2008c0111076038418e89c3053a1704008893b069a293416c80a914861f5c051853d132902a600880e1149a0b6405440118fd2004407082b90ac210bc52682d90046054419085ef08ba0c744e1820f0a76037c2d488ff01a60b2206fc94512fe03e44be40cf9102219c07c8882818b0c844ec81510c5e1e740e387ae8023023c00840318756076a008c0e1149a24ec1b482f300720cc418a83c505720fa416c815b00a6068c3f4803114621f5c00880c513220f344cd40c586f2089c42040118022037c4bc403181c2293449d836905e600e41988315078a0ae41f482d903461fa4067803106420e742f780c51111033e52682d902b60044054c20f019e14ec44387eb1511004652682d9002210bc0a88023041e0de4054832103b214ec12185ef028e11740b3849306fe17f43288653140a283c1f784e50602037c11440e18fd203841c0878a81db274431787aa81c3054410785690c5e1e2206ec9d1073a21f2062c023049a0312067c31d138603b44c440b38f8a00ec42140af864227640a880230c5e1e12051c32b055a240a04dc0c700c2026c4c18947022222fa04dc0c70136290c05180ae810702fc04182e713de0a8c221825a8107018406384270166020c4c18947117e22b44c040b3917a25144bf88ad12f5020e404806f819a20ba030c06100de02fc04082e70b1a27bc151809704b60554264826502360b042118403010501be03780b2819b0e9c0c589c313e6072a059c09b0baa039405781c90296251a057c13f1289026e057809b019a21da057c0cd10f1026e06682ef110501be03081cd020201bc0e6813513da09640ab81f9046223da037c1cd0206013c07a81af03e6026c0d8806f015e022204cc2eb1449018604c80b3009e02fc17389ef004a0184151809704b6082c0ab844901ba0d6407f40bf86d6291c2b08861149e077412a843d028102660638825084e013c4178809044602642ea80e50316270c4f989f5069a0a8c16c80bf01da16644d8897a8133088c08487bc80ef01dc06388c30686252203bc077009e2974066887c80c3018414f82a30562279203bc0c700ee026403b88c30222252204cc0990baa033c070407780ee234c1a1896481db0e9c16440e192ba0d4448040cf85de04fc4aa409981320334444409985de03344434077933626544b287f1019a240c2ea8890806b040c22780e10fd201dc0798035019e04140e3810501da031c52e8051026a0264107853b12961e9447240998bc61424184809908060e8c0b0817902ea0a3417a8115051d04160638a5d00a200a44f6894f06860d4444f40ed8206113c03b80ed005227b4082880902420c6c1a189a111821e3c08f88c48243178c1d0822306b620b207ac12301fd033e227810300ee03cc06380cf01ea048413883510716215a090c7c9044a0d0c3d8838b0f6503d606387b8819f04dc438838b06a2216201ac103089e01dc0798035089e))) (q (q (ReplayFast.packedGroup 6 0x115c0e2400780160034004801d0852016401381ad010e017c1d8842b000e010c0cc81a108d20cb446f40078016000c206830b000e0c9410e8602803b01640138587025e28ec0ce804d0086115c28a401b846201d2002c823000a02ec005400584ae0012006c0e70017000c00580bf001a00bc0308934801b002c196807b001a0a8200ac0151209002e01e88090006002c40b805a8017000c005812b003605b2005c0010baa1ef400e8003065a01fc046800a803b000c00dc223105d0066095816c802b071c3fa4003865a000a003c41b1025000e00a80c7002a00440018007003204ac5298089003e00740358022803300540088019005e013a00cc015005e1fda003c01508520172001c22b0726000c000893d018e0052001c02100660054214801b00220064003802d0006045401a8815128202c40f1403586a21f52016c7bd0042001c00a801b00320044016873d01de0ddc1678311065211a40a682fd0a36052447889428067008400a80110256294c3b18007006601540164033802a006c0108019000e04ac00180011279006600c8038804301a400a401b802a00bc215801111b6039c04140158fd2005404f803d0032006c21588f4803700f400c8009009610a4215803f051205cc00d8021022a00d408785930262067c0dd81d10b0e11a423382bd037e0b64056808508b60d34029878905a620742f38917087e244a00dc04b00660664234801b11bd0086008803d0032002401f817311d201e4089828b051210ac025842900ae00840228515107e0ffc1858329015a09f42348a5b029a0d3401d81bb0f12022c40d87ef00a203da045c291103203dc3f4405784ba0aec20d832705bd014e3c480518522209a01fc42b007a0064028805700a6023a001c0fd05ea03fc0548113012200fc0014069805e1fe2011c98f14b60ed41be400180d200ac034808b01321ef4011812b054e1f5c110800105b60b12011c069012601a4045809b1496008c40c409b8fae088404c826d114901a6045806910320d443eb840f012b01844174069813608ac4158823052a02643e78429014e1f5c52181810f7a0bfc0f6882f002201b424f80688117022c3f4409182e605dc146408b8132068c074803c809f0d443e8402381f60d7401180d1009d0226214812b065a054a041c351123901ee018892480f304340714077817a219a03ac1f7150d01b6414824b105501a6178876f09ea20a2001c0030171019e001807480cb000c045403b800600ea031c0030369015e001819080a7000c0dc4051800604ea027c003029d00de0018476806b000c15f402b8006297200dc003047d006600184e0800f001c001c037104e000c0648035067200ac03c801b002e006200dc04f006a032401580b501b6014400d8987056e00444be87f111f5006e028804f0056036c001807905a2006c4974051806a032401580b503d20dcc06d809b062e175c0d384cf069a06ec02884b91315006e485801a809f013c0648339000624d400b803506a22532027c0350446013a028c10101fe0534041404f806a093c015403782ca000e02880350056079400180c90366028419b88ee806b014c404401b80360b32015c04f0f9d004e29a85ed08b5004600880350ff50046081801110121fec008803d00d200dc05182350026018c080807b00560194215806d00ed00ae0518235002604b450c82850502136c08081bb006e1d8c15e8051011200ac0618057018203641bd806700da0e7c092408992d225f44bb80cb12e9018e051801300a201a401b806300f70f0403d4063846a13dc27c806304f228d43de407b87420f0c4b4897d13ee25d2031c14d08c6200403140138026141c2148a1903ba0d9426f84b680d301ec008803d02aa053402880a3143208d404a80a901aa0224048809d00d229e4298827a812b1794008803d006e025452981bb071e1f3a04aca4b103101ee01b8819012a0b6403d8017104a02940968826814b0ce400b8763012f10ec3c440958b0620b403d8017104a1d8c1a78789025a10c4413407b80220194214803d069a209c3b184310f1100de0088037007a000c3fd4037806e017601787fa806f10ac051823500a228c43de803706360c7c2f985b310560bfc25f83a109f2145c0b7847c806f01445188429014608d404a80a50f7a25ec107853b0a36053408080fd037604544be809712ed004602e8037002210ac27085550072005a01bc0310aaa08dc09980170ff2155411b8133002e2174402824900f6176451c81bb0ffe00dc27d817d096100de27b84f3006e119413a819b0b2d01ee2aa82370266005c42e82d9006220143fc8017016e09243fe85d9037608dc03d83a109ee13ec3ff834f086612c203dc017016e1ffc2cf87f8806f11ac233832f095900462ec8a39041a08dc02e809b006e142c2168011077613e4119807714d6101c101806700f502fe018891e80bf017c1db80d71469028e50c8157014502f601887b7018e002205dc0e70fd101560af806b00aa0faa059c0150fd100e60e08429016600e2051c0a301f902a60fa80a880af015c117828d03fa035404480bb00ce040204ac1e105d6025205cc20d12a502ce09381570252143425540af8256152a054c1fd02ad028e094815703ad010e013804280330c744f988a9003207a418b80b5086e069c267886f1265) (ReplayFast.packedGroup 4 0x20940028823015600443eb40039052000c00088248007001c001802f0ff6206416e831d0b460024416806710c20d340958a4b08a100261a7825f052e292c152812b098e02043b14007800a208a001c0051046000c000800e800700044048003000b03ac1a880248007208c0378824800300c43fd842b000210a400687fb005e000c0384001865a206404c800b0002001403b80090006209c415806d105205bc0c4882f000e0064411400b80022022002c001101220ac40c80050132000c4138829105e012c411807d05ba1fa40578096800b00ac52180050fae0eb4411400580e61f5a000c0031052004c005882710560c742d181a3000200f440c8005104622dc3c48a43003e04ac19a4005809600a4002882e80271fec01780b3005e064c00a400b8016004c415401985ba0b1a009c31f136e1ef40b788030f7a000c41481071046060c3eb400b801625b44c68223001a00244b880190f5900360188930801720bc0f687bc800b088c0028332800f2254001804b00ca073c0044005874200da001c0310ff6001400387d70856000c17c882e800f002c001801b001a001c145828703e2018c0ac842b0fba004c4e74007801600141618185001600340048059004e006c1468091000e1e8c00e8047008214540cc83b708560124185401d821a)) (q (ReplayFast.packedGroup 1 0x2024003882d001620bc00887d707521fc4004400b8002001c4168825018e20240028823019a0e9c004c9f71031001e0638809012a000406388090006) (ReplayFast.packedGroup 0 0x8003002e0262001c001000a208c41280c70006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16306 : (runProg 6 (evenMask 217) (s16306,get4 s16306 0) p16306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h35 h50 h51 h53 h57 h59 h66 h67 h70 h74 h85 h99 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u123 := (R u59 Z2999 59)
  have u16 := (R (R (R (R Z6065 u6 6) u35 35) u70 70) u99 99)
  have u80 := (R (R (R (R Z6066 u6 6) u35 35) u70 70) u99 99)
  have u64 := (R (R (R (R Z6067 u6 6) u35 35) u70 70) u99 99)
  have u128 := (R (R (R (R Z6068 u6 6) u35 35) u70 70) u99 99)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s16306 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6965 u6 6) u70 70),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1410 u123 123),(R u112 Z2430 112),Z3829⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7142 u35 35) u99 99),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1643 96),(R u115 Z2819 115),Z4994⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z7469,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2001,(R Z3181 u64 64),Z5301⟩,⟨⟨(R Z1200 u85 85),(R (R Z7778 u35 35) u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2242,Z3525,Z5862⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7000 u6 6) u70 70),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u21 Z1483 21),(R u112 Z2481 112),Z3876⟩,⟨⟨(R Z616 u80 80),(R (R Z7311 u35 35) u99 99),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z2888 u128 128),Z5076⟩,⟨⟨Z1005,Z7581,Z1005,Z1005⟩,(R u48 Z2048 48),Z3252,Z5395⟩,⟨(R u96 Z1247 96),Z2295,Z3635,Z6833⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7021 u6 6) u70 70),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1520 32),(R u115 Z2659 115),Z4764⟩,⟨⟨Z669,(R (R Z7364 u35 35) u99 99),Z669,Z669⟩,(R Z1869 u99 99),(R u59 Z3006 59),Z5153⟩,⟨⟨Z1041,Z7691,Z1041,Z1041⟩,(R (R Z2109 u9 9) u57 57),Z3337,Z5547⟩,⟨Z1335,Z2340,Z3703,(R (R Z6894 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z7097,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1577 32),Z2774,Z4864⟩,⟨⟨(R Z771 u80 80),Z7417,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1951,(R Z3104 u128 128),Z5202⟩,⟨⟨Z1148,Z7717,Z1148,Z1148⟩,Z2176,Z3456,Z5766⟩,⟨(R u59 Z1369 59),(R u112 Z2385 112),Z3767,(R (R Z6942 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z6983 u6 6) u35 35) u70 70) u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1419 32),(R u112 Z2434 112),Z3842⟩,⟨⟨(R Z559 u67 67),Z7153,(R Z559 u67 67),(R Z559 u67 67)⟩,(R u96 Z1649 96),(R u115 Z2831 115),Z5015⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7514,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2019,Z3191,Z5338⟩,⟨⟨(R u32 Z1218 32),(R (R Z7790 u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2259 48),Z3560,(R (R (R (R Z6722 u6 6) u35 35) u70 70) u99 99)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7004 u6 6) u35 35) u70 70) u99 99),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1489,(R u115 (R u113 Z2605 113) 115),Z3880⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7323 u35 35) u99 99),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1834,Z2965,Z5082⟩,⟨⟨Z1017,Z7591,Z1017,Z1017⟩,(R u112 Z2064 112),(R (R Z3262 u123 123) u128 128),Z5401⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2313,Z3656,(R (R Z6848 u35 35) u99 99)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R (R Z7030 u6 6) u70 70),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1535 32),Z2673,Z4791⟩,⟨⟨(R u74 Z703 74),(R (R Z7369 u35 35) u99 99),(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R Z1896 u5 5) u53 53),(R u59 (R (R Z3021 u51 51) u57 57) 59),Z5172⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z7700 u35 35) u99 99),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R (R Z2134 u97 97) u121 121),Z3388,Z5564⟩,⟨(R u74 Z1339 74),Z2344,Z3710,(R (R Z6898 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z498 74),Z7120,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u32 Z1582 32),(R (R Z2783 u114 114) u117 117),Z4887⟩,⟨⟨Z883,Z7438,Z883,Z883⟩,Z1958,(R (R Z3131 u53 53) u57 57),Z5225⟩,⟨⟨(R u21 Z1160 21),(R (R Z7733 u35 35) u99 99),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u74 Z2180 74),Z3496,Z5775⟩,⟨(R u59 Z1376 59),(R u112 Z2389 112),Z3774,(R (R (R (R Z6950 u6 6) u35 35) u70 70) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6987 u6 6) u70 70),Z141,Z141⟩,(R u96 Z1446 96),(R u48 Z2456 48),Z3855⟩,⟨⟨(R Z564 u67 67),Z7166,(R Z564 u67 67),(R Z564 u67 67)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2864 u64 64),Z5032⟩,⟨⟨(R u115 Z980 115),(R (R Z7532 u35 35) u99 99),(R u115 Z980 115),(R u115 Z980 115)⟩,(R Z2028 u99 99),(R Z3207 u128 128),Z5361⟩,⟨⟨(R u96 Z1232 96),Z7798,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2274 112),Z3589,Z6780⟩⟩,⟨⟨⟨Z308,(R (R Z7010 u6 6) u70 70),Z308,Z308⟩,Z1504,Z2645,Z4733⟩,⟨⟨Z650,Z7345,Z650,Z650⟩,Z1856,(R (R Z2971 u50 50) u57 57),Z5108⟩,⟨⟨Z1023,(R (R Z7601 u35 35) u99 99),Z1023,Z1023⟩,(R u112 Z2071 112),Z3322,Z5407⟩,⟨(R Z1301 u81 81),Z2328,Z3663,(R (R Z6885 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z7060,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u96 Z1549 96),Z2748,Z4805⟩,⟨⟨(R Z749 u16 16),Z7382,(R Z749 u16 16),(R Z749 u16 16)⟩,(R (R Z1918 u97 97) u117 117),(R u59 Z3054 59),Z5181⟩,⟨⟨(R u21 Z1102 21),Z7705,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2159 u10 10),Z3399,Z5575⟩,⟨(R u74 Z1343 74),(R u48 Z2360 48),Z3756,(R (R Z6933 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),Z7127,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,(R u96 Z1602 96),Z2796,Z4914⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7449,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R Z1973 u70 70),(R (R Z3152 u117 117) u121 121),Z5256⟩,⟨⟨Z1167,Z7748,Z1167,Z1167⟩,(R u59 Z2201 59),Z3503,Z5819⟩,⟨Z1388,(R u48 Z2406 48),Z3813,(R (R Z6955 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R Z6992 u6 6) u35 35) u70 70) u99 99),Z161,Z161⟩,(R u96 Z1456 96),(R u112 Z2473 112),Z3869⟩,⟨⟨(R u74 Z593 74),Z7300,(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z1735 u50 50),Z2870,Z5052⟩,⟨⟨Z993,(R (R Z7538 u35 35) u99 99),Z993,Z993⟩,(R u48 Z2035 48),(R u59 Z3222 59),Z5380⟩,⟨⟨(R u96 Z1241 96),Z7819,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2285 112),Z3615,Z6807⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7016 u6 6) u70 70),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R Z1513 u85 85),(R (R Z2649 u50 50) u51 51),Z4745⟩,⟨⟨Z663,(R (R Z7353 u35 35) u99 99),Z663,Z663⟩,Z1860,(R (R Z2996 u114 114) u121 121),Z5136⟩,⟨⟨Z1031,Z7614,Z1031,Z1031⟩,Z2083,Z3327,Z5426⟩,⟨(R (R Z1306 u81 81) u121 121),Z2335,Z3680,(R (R Z6890 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z7081,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1559 96),(R (R Z2755 u50 50) u53 53),Z4847⟩,⟨⟨Z766,Z7412,Z766,Z766⟩,Z1924,(R (R Z3099 u123 123) u128 128),Z5194⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7711,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u74 Z2169 74),Z3434,Z5691⟩,⟨Z1351,(R u112 Z2375 112),Z3761,(R (R Z6938 u6 6) u70 70)⟩⟩,⟨⟨⟨Z512,(R (R Z7138 u35 35) u99 99),Z512,Z512⟩,(R u96 Z1608 96),(R (R Z2809 u51 51) u53 53),Z4935⟩,⟨⟨Z920,(R (R Z7457 u35 35) u99 99),Z920,Z920⟩,Z1977,(R (R Z3157 u117 117) u121 121),Z5273⟩,⟨⟨Z1194,(R (R Z7771 u35 35) u99 99),Z1194,Z1194⟩,(R (R Z2236 u99 99) u123 123),Z3519,Z5841⟩,⟨Z1398,(R u48 Z2410 48),Z3823,(R (R Z6961 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R Z6967 u6 6) u70 70),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,(R Z1411 u123 123),(R u112 Z2431 112),Z3830⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7144 u35 35) u99 99),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1644 96),(R u115 Z2820 115),Z5000⟩,⟨⟨Z936,Z7482,Z936,Z936⟩,(R Z2002 u35 35),(R Z3182 u64 64),Z5308⟩,⟨⟨Z1201,(R (R Z7781 u35 35) u99 99),Z1201,Z1201⟩,(R u48 Z2243 48),Z3555,Z5871⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R (R Z7001 u6 6) u35 35) u70 70) u99 99),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u21 Z1484 21),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3877⟩,⟨⟨Z618,Z7313,Z618,Z618⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2891 u128 128),Z5078⟩,⟨⟨Z1009,Z7585,Z1009,Z1009⟩,(R u48 Z2050 48),Z3253,Z5396⟩,⟨Z1254,Z2300,Z3639,Z6834⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7022 u6 6) u70 70),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1523 32),(R u115 Z2660 115),Z4766⟩,⟨⟨Z670,(R (R Z7365 u35 35) u99 99),Z670,Z670⟩,Z1871,(R u59 Z3009 59),Z5155⟩,⟨⟨(R u21 Z1044 21),Z7693,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2122,Z3339,Z5549⟩,⟨(R u74 Z1336 74),Z2341,Z3704,(R (R Z6895 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z491 74),(R (R Z7098 u35 35) u99 99),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u32 Z1578 32),Z2780,Z4866⟩,⟨⟨(R Z773 u80 80),Z7420,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1953,Z3105,Z5204⟩,⟨⟨(R u21 Z1149 21),Z7718,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u74 Z2177 74),Z3460,Z5767⟩,⟨(R u59 Z1373 59),(R u112 Z2386 112),Z3769,(R (R Z6943 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6984 u6 6) u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1430 32),(R u112 Z2435 112),Z3848⟩,⟨⟨(R Z560 u67 67),Z7155,(R Z560 u67 67),(R Z560 u67 67)⟩,(R u96 Z1652 96),(R Z2837 u117 117),Z5017⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7517,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z2024 u99 99),Z3192,Z5353⟩,⟨⟨(R u32 Z1219 32),(R (R Z7791 u35 35) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2260 48),Z3561,(R (R Z6726 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z7005 u6 6) u35 35) u70 70) u99 99),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1498,(R u115 (R u113 Z2614 113) 115),Z3881⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7325,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1838,(R (R Z2967 u50 50) u57 57),Z5086⟩,⟨⟨Z1018,(R (R Z7598 u35 35) u99 99),Z1018,Z1018⟩,(R u112 Z2065 112),Z3317,Z5402⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2314,Z3658,(R (R Z6851 u35 35) u99 99)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z7031 u6 6) u70 70),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,(R u96 Z1546 96),Z2674,Z4793⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z7374,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,(R (R Z1897 u5 5) u53 53),(R u59 (R (R Z3023 u51 51) u57 57) 59),Z5174⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z7701 u35 35) u99 99),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R (R Z2135 u97 97) u121 121),Z3394,Z5566⟩,⟨Z1340,(R u48 Z2349 48),Z3712,(R (R Z6900 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z501 74),Z7121,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1599 96),(R (R Z2785 u114 114) u117 117),Z4899⟩,⟨⟨Z895,Z7439,Z895,Z895⟩,Z1962,Z3134,Z5234⟩,⟨⟨(R u21 Z1161 21),(R (R Z7735 u35 35) u99 99),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u74 Z2182 74),Z3498,Z5784⟩,⟨(R u59 Z1378 59),(R u112 Z2390 112),Z3794,(R (R Z6951 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6988 u6 6) u70 70),Z158,Z158⟩,(R u96 Z1450 96),(R u48 Z2457 48),Z3861⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z7296,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R u49 (R u1 Z1679 1) 49),(R Z2865 u64 64),Z5036⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7533 u35 35) u99 99),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R Z2029 u99 99),(R Z3208 u128 128),Z5374⟩,⟨⟨(R u96 Z1235 96),Z7799,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2279 112),Z3596,(R (R Z6784 u35 35) u99 99)⟩⟩,⟨⟨⟨Z309,(R (R Z7011 u6 6) u70 70),Z309,Z309⟩,Z1505,Z2646,Z4741⟩,⟨⟨Z652,Z7346,Z652,Z652⟩,Z1857,Z2991,Z5113⟩,⟨⟨Z1027,(R (R Z7602 u35 35) u99 99),Z1027,Z1027⟩,(R u112 Z2073 112),Z3324,Z5413⟩,⟨(R (R Z1302 u81 81) u121 121),Z2329,Z3665,(R (R Z6886 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z7061,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u96 Z1556 96),Z2749,Z4808⟩,⟨⟨Z761,Z7391,Z761,Z761⟩,(R (R Z1920 u97 97) u117 117),(R u59 Z3060 59),Z5188⟩,⟨⟨(R u21 Z1104 21),Z7706,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2162 u10 10),Z3424,Z5582⟩,⟨(R u74 Z1347 74),(R u48 Z2361 48),Z3758,(R (R Z6935 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z7128 u35 35) u99 99),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,(R u96 Z1604 96),Z2797,Z4917⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7453 u35 35) u99 99),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R Z1974 u70 70),(R (R Z3153 u117 117) u121 121),Z5267⟩,⟨⟨Z1180,Z7763,Z1180,Z1180⟩,(R u59 Z2205 59),Z3505,Z5825⟩,⟨Z1389,(R u48 Z2407 48),Z3820,(R (R Z6956 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6995 u6 6) u70 70),Z187,Z187⟩,(R u96 Z1457 96),(R u112 Z2474 112),Z3873⟩,⟨⟨(R u74 Z594 74),Z7301,(R u74 Z594 74),(R u74 Z594 74)⟩,(R Z1736 u50 50),Z2878,Z5061⟩,⟨⟨Z995,Z7547,Z995,Z995⟩,(R u48 Z2038 48),(R u59 Z3229 59),Z5390⟩,⟨⟨(R u96 Z1242 96),Z7826,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2286 112),Z3619,Z6811⟩⟩,⟨⟨⟨Z328,(R (R Z7017 u6 6) u70 70),Z328,Z328⟩,(R Z1516 u85 85),(R (R Z2650 u50 50) u51 51),Z4749⟩,⟨⟨Z665,Z7355,Z665,Z665⟩,(R Z1865 u99 99),(R (R Z2997 u114 114) u121 121),Z5149⟩,⟨⟨Z1036,Z7615,Z1036,Z1036⟩,Z2084,Z3328,Z5488⟩,⟨Z1307,Z2337,Z3684,(R (R Z6891 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7086 u35 35) u99 99),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1560 96),(R (R Z2756 u50 50) u53 53),Z4860⟩,⟨⟨Z768,Z7413,Z768,Z768⟩,Z1927,(R (R Z3100 u123 123) u128 128),Z5198⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z7712,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,Z2170,Z3437,Z5703⟩,⟨(R u74 Z1352 74),(R u112 Z2376 112),Z3763,(R (R Z6939 u6 6) u70 70)⟩⟩,⟨⟨⟨Z519,(R (R Z7139 u35 35) u99 99),Z519,Z519⟩,Z1624,(R (R Z2810 u51 51) u53 53),Z4948⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7458 u35 35) u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1980,Z3158,Z5292⟩,⟨⟨(R Z1195 u85 85),(R (R Z7772 u35 35) u99 99),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R Z2239 u99 99) u123 123),Z3521,Z5842⟩,⟨Z1400,(R u48 Z2411 48),Z3824,(R (R (R (R Z6962 u6 6) u35 35) u70 70) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6968 u6 6) u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1412 u123 123),(R u112 Z2432 112),Z3831⟩,⟨⟨Z545,Z7145,Z545,Z545⟩,(R u96 Z1645 96),Z2823,Z5013⟩,⟨⟨Z941,(R (R Z7492 u35 35) u99 99),Z941,Z941⟩,Z2006,(R Z3184 u64 64),Z5330⟩,⟨⟨(R u32 Z1206 32),(R (R Z7787 u35 35) u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2253 48),Z3557,(R (R Z6713 u6 6) u70 70)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R Z7002 u6 6) u35 35) u70 70) u99 99),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1485,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3878⟩,⟨⟨Z622,Z7315,Z622,Z622⟩,Z1818,(R Z2892 u128 128),Z5080⟩,⟨⟨Z1014,(R (R Z7588 u35 35) u99 99),Z1014,Z1014⟩,(R u112 Z2058 112),(R (R Z3258 u123 123) u128 128),Z5397⟩,⟨Z1255,Z2306,Z3641,(R (R Z6839 u35 35) u99 99)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7023 u6 6) u70 70),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u32 Z1532 32),(R u115 Z2662 115),Z4774⟩,⟨⟨Z671,(R (R Z7366 u35 35) u99 99),Z671,Z671⟩,Z1873,(R u59 Z3018 59),Z5165⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R Z7697 u35 35) u99 99),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R (R Z2130 u97 97) u121 121),Z3384,Z5550⟩,⟨Z1337,Z2342,Z3707,(R (R Z6896 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z495 74),Z7103,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u32 Z1579 32),(R (R Z2781 u114 114) u117 117),Z4881⟩,⟨⟨(R Z774 u80 80),(R (R Z7435 u35 35) u99 99),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1955,Z3115,Z5206⟩,⟨⟨(R u21 Z1152 21),Z7726,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u74 Z2178 74),Z3488,Z5768⟩,⟨Z1374,(R u112 Z2387 112),Z3771,(R (R Z6945 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6985 u6 6) u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1440 96),(R u112 Z2436 112),Z3852⟩,⟨⟨(R Z562 u67 67),Z7157,(R Z562 u67 67),(R Z562 u67 67)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2840,Z5019⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7522 u35 35) u99 99),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z2025 u99 99),Z3193,Z5356⟩,⟨⟨(R u32 Z1221 32),(R (R Z7793 u35 35) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2269 112),Z3563,(R (R Z6730 u6 6) u70 70)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R (R Z7006 u6 6) u35 35) u70 70) u99 99),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,Z1499,(R (R u115 (R Z2626 u99 99) 115) u123 123),Z3882⟩,⟨⟨Z646,Z7343,Z646,Z646⟩,(R Z1840 u35 35),(R (R Z2968 u50 50) u57 57),Z5087⟩,⟨⟨Z1019,(R (R Z7599 u35 35) u99 99),Z1019,Z1019⟩,(R u112 Z2067 112),Z3320,Z5404⟩,⟨Z1281,Z2315,Z3660,(R (R Z6852 u35 35) u99 99)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u80 80),Z7057,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,(R u96 Z1547 96),(R Z2680 u114 114),Z4795⟩,⟨⟨Z724,Z7376,Z724,Z724⟩,Z1899,(R u59 (R (R Z3025 u51 51) u57 57) 59),Z5177⟩,⟨⟨Z1095,(R (R Z7702 u35 35) u99 99),Z1095,Z1095⟩,Z2136,Z3395,Z5568⟩,⟨(R u74 Z1341 74),(R u48 Z2351 48),Z3713,(R (R Z6918 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z504 74),Z7122,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1600 96),Z2787,Z4904⟩,⟨⟨Z897,Z7443,Z897,Z897⟩,Z1967,Z3141,Z5248⟩,⟨⟨(R u21 Z1163 21),(R (R Z7737 u35 35) u99 99),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2189,Z3500,Z5785⟩,⟨(R u59 Z1380 59),Z2401,Z3799,(R (R Z6952 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6989 u6 6) u70 70),Z159,Z159⟩,(R u96 Z1451 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3866⟩,⟨⟨(R Z590 u16 16),(R (R Z7298 u35 35) u99 99),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1712,(R Z2866 u64 64),Z5040⟩,⟨⟨Z989,(R (R Z7535 u35 35) u99 99),Z989,Z989⟩,Z2030,(R Z3210 u128 128),Z5376⟩,⟨⟨(R u96 Z1236 96),Z7811,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2280 112),Z3613,Z6787⟩⟩,⟨⟨⟨Z310,(R (R Z7013 u6 6) u70 70),Z310,Z310⟩,Z1508,Z2647,Z4743⟩,⟨⟨Z654,Z7347,Z654,Z654⟩,Z1858,(R (R Z2993 u114 114) u121 121),Z5131⟩,⟨⟨Z1029,(R (R Z7604 u35 35) u99 99),Z1029,Z1029⟩,(R u112 Z2074 112),Z3325,Z5414⟩,⟨(R (R Z1304 u81 81) u121 121),Z2333,Z3668,(R (R Z6887 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z7067,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u96 Z1557 96),Z2750,Z4816⟩,⟨⟨Z762,(R (R Z7402 u35 35) u99 99),Z762,Z762⟩,(R (R Z1922 u97 97) u117 117),(R u59 Z3061 59),Z5189⟩,⟨⟨Z1134,Z7707,Z1134,Z1134⟩,(R u74 Z2166 74),Z3427,Z5685⟩,⟨Z1348,(R u48 Z2362 48),Z3759,(R (R Z6936 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),Z7131,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,(R u96 Z1605 96),Z2807,Z4927⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7454 u35 35) u99 99),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R Z1975 u70 70),(R Z3155 u117 117),Z5269⟩,⟨⟨Z1184,(R (R Z7769 u35 35) u99 99),Z1184,Z1184⟩,Z2219,Z3506,Z5833⟩,⟨Z1394,(R u48 Z2408 48),Z3821,(R (R Z6958 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6997 u6 6) u70 70),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1458 96),(R u112 Z2477 112),Z3874⟩,⟨⟨(R u74 Z595 74),Z7303,(R u74 Z595 74),(R u74 Z595 74)⟩,(R Z1737 u50 50),Z2879,Z5066⟩,⟨⟨Z997,Z7578,Z997,Z997⟩,(R u48 Z2039 48),(R Z3235 u64 64),Z5391⟩,⟨(R u96 Z1244 96),(R u112 Z2287 112),Z3620,(R (R Z6830 u35 35) u99 99)⟩⟩,⟨⟨⟨Z334,(R (R Z7018 u6 6) u70 70),Z334,Z334⟩,(R Z1517 u85 85),(R (R Z2651 u50 50) u51 51),Z4758⟩,⟨⟨Z667,(R (R Z7362 u35 35) u99 99),Z667,Z667⟩,(R Z1867 u99 99),(R Z2998 u114 114),Z5150⟩,⟨⟨Z1037,(R (R Z7688 u35 35) u99 99),Z1037,Z1037⟩,(R (R Z2107 u9 9) u57 57),Z3329,Z5543⟩,⟨Z1316,Z2338,Z3699,(R (R (R (R Z6892 u6 6) u35 35) u70 70) u99 99)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z7090,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1572,(R (R Z2757 u50 50) u53 53),Z4861⟩,⟨⟨Z769,(R (R Z7414 u35 35) u99 99),Z769,Z769⟩,Z1930,(R (R Z3101 u123 123) u128 128),Z5200⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z7713,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u74 Z2171 74),Z3439,Z5761⟩,⟨(R u74 Z1353 74),(R u112 Z2377 112),Z3764,(R (R Z6940 u6 6) u70 70)⟩⟩,⟨⟨⟨Z522,(R (R Z7140 u35 35) u99 99),Z522,Z522⟩,(R u32 Z1636 32),(R (R Z2813 u51 51) u53 53),Z4950⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7460 u35 35) u99 99),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1991,Z3163,Z5294⟩,⟨⟨(R Z1197 u85 85),(R (R Z7773 u35 35) u99 99),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2240 u99 99) u123 123),Z3522,Z5848⟩,⟨Z1403,(R u112 Z2428 112),Z3826,(R (R Z6963 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R Z6982 u6 6) u70 70),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,(R u32 Z1418 32),(R u112 Z2433 112),Z3832⟩,⟨⟨Z557,Z7147,Z557,Z557⟩,(R u96 Z1648 96),(R u115 Z2830 115),Z5014⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7513 u35 35) u99 99),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2017,Z3189,Z5333⟩,⟨⟨(R u32 Z1210 32),(R (R Z7788 u35 35) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2255 48),Z3559,(R (R Z6721 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R (R Z7003 u6 6) u35 35) u70 70) u99 99),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u21 Z1486 21),(R u115 (R u113 Z2602 113) 115),Z3879⟩,⟨⟨Z634,Z7322,Z634,Z634⟩,Z1832,Z2946,Z5081⟩,⟨⟨Z1016,Z7590,Z1016,Z1016⟩,(R u112 Z2061 112),(R (R Z3260 u123 123) u128 128),Z5399⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2312,Z3652,Z6842⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7028 u6 6) u70 70),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u32 Z1534 32),(R u115 Z2663 115),Z4789⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z7367 u35 35) u99 99),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R (R Z1894 u5 5) u53 53),(R u59 (R (R Z3020 u51 51) u57 57) 59),Z5168⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z7698 u35 35) u99 99),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R (R Z2133 u97 97) u121 121),Z3385,Z5563⟩,⟨Z1338,Z2343,Z3708,(R (R Z6897 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z7119 u35 35) u99 99),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u32 Z1580 32),(R (R Z2782 u114 114) u117 117),Z4885⟩,⟨⟨(R Z775 u80 80),Z7437,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1956,(R (R Z3130 u53 53) u57 57),Z5208⟩,⟨⟨(R u21 Z1159 21),Z7727,(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2179,Z3495,Z5772⟩,⟨(R u59 Z1375 59),(R u112 Z2388 112),Z3773,(R (R Z6946 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),(R (R Z6986 u6 6) u70 70),(R (R Z61 u6 6) u10 10),(R (R Z61 u6 6) u10 10)⟩,(R u96 Z1444 96),(R u112 Z2437 112),Z3854⟩,⟨⟨(R Z563 u67 67),Z7162,(R Z563 u67 67),(R Z563 u67 67)⟩,(R u49 (R u1 Z1669 1) 49),Z2841,Z5029⟩,⟨⟨(R u115 Z971 115),(R (R Z7531 u35 35) u99 99),(R u115 Z971 115),(R u115 Z971 115)⟩,(R Z2026 u99 99),(R Z3206 u128 128),Z5359⟩,⟨⟨(R u96 Z1229 96),Z7797,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2273 112),Z3572,(R (R Z6770 u35 35) u99 99)⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z7008 u6 6) u35 35) u70 70) u99 99),Z300,Z300⟩,Z1502,Z2628,Z3886⟩,⟨⟨Z647,(R (R Z7344 u35 35) u99 99),Z647,Z647⟩,(R Z1843 u35 35),(R (R Z2970 u50 50) u57 57),Z5088⟩,⟨⟨Z1021,(R (R Z7600 u35 35) u99 99),Z1021,Z1021⟩,(R u112 Z2070 112),Z3321,Z5406⟩,⟨Z1286,Z2327,Z3661,(R (R Z6855 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z7058,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u96 Z1548 96),Z2734,Z4797⟩,⟨⟨Z735,Z7377,Z735,Z735⟩,Z1901,Z3052,Z5179⟩,⟨⟨(R u21 Z1099 21),(R (R Z7704 u35 35) u99 99),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2144,Z3397,Z5570⟩,⟨Z1342,(R u48 Z2359 48),Z3715,(R (R (R (R Z6923 u6 6) u35 35) u70 70) u99 99)⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),Z7123,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,(R u96 Z1601 96),Z2795,Z4909⟩,⟨⟨Z900,(R (R Z7444 u35 35) u99 99),Z900,Z900⟩,(R Z1972 u70 70),Z3147,Z5250⟩,⟨⟨(R u21 Z1164 21),(R (R Z7740 u35 35) u99 99),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u59 Z2192 59),Z3501,Z5792⟩,⟨Z1381,(R u48 Z2403 48),Z3810,(R (R Z6953 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6991 u6 6) u70 70),Z160,Z160⟩,(R u96 Z1452 96),(R u112 Z2472 112),Z3868⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z7299,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R Z1733 u50 50),Z2867,Z5043⟩,⟨⟨Z992,(R (R Z7536 u35 35) u99 99),Z992,Z992⟩,(R u48 Z2032 48),Z3211,Z5378⟩,⟨⟨(R u96 Z1238 96),Z7812,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2281 112),Z3614,(R (R Z6797 u35 35) u99 99)⟩⟩,⟨⟨⟨Z320,(R (R Z7015 u6 6) u70 70),Z320,Z320⟩,Z1511,Z2648,Z4744⟩,⟨⟨Z660,Z7348,Z660,Z660⟩,Z1859,(R (R Z2994 u114 114) u121 121),Z5134⟩,⟨⟨Z1030,Z7612,Z1030,Z1030⟩,(R u112 Z2076 112),Z3326,Z5417⟩,⟨(R (R Z1305 u81 81) u121 121),Z2334,Z3670,(R (R Z6888 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7075,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1558 96),Z2754,Z4824⟩,⟨⟨Z765,Z7406,Z765,Z765⟩,(R (R Z1923 u97 97) u117 117),Z3092,Z5192⟩,⟨⟨Z1139,Z7709,Z1139,Z1139⟩,Z2167,Z3428,Z5689⟩,⟨(R u74 Z1350 74),(R u48 Z2364 48),Z3760,(R (R (R (R Z6937 u6 6) u35 35) u70 70) u99 99)⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z7137 u35 35) u99 99),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R u96 Z1607 96),(R (R Z2808 u51 51) u53 53),Z4929⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7455 u35 35) u99 99),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R Z1976 u70 70),(R (R Z3156 u117 117) u121 121),Z5270⟩,⟨⟨Z1191,(R (R Z7770 u35 35) u99 99),Z1191,Z1191⟩,Z2228,Z3515,Z5839⟩,⟨Z1397,(R u48 Z2409 48),Z3822,(R (R Z6960 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6998 u6 6) u70 70),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1466,(R u112 Z2478 112),Z3875⟩,⟨⟨(R u74 Z606 74),Z7306,(R u74 Z606 74),(R u74 Z606 74)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2887 u128 128),Z5069⟩,⟨⟨Z999,(R (R Z7579 u35 35) u99 99),Z999,Z999⟩,(R u48 Z2047 48),Z3251,Z5393⟩,⟨(R u96 Z1245 96),Z2292,Z3632,Z6831⟩⟩,⟨⟨⟨Z340,(R (R Z7019 u6 6) u70 70),Z340,Z340⟩,(R Z1518 u85 85),(R (R Z2652 u50 50) u51 51),Z4761⟩,⟨⟨Z668,(R (R Z7363 u35 35) u99 99),Z668,Z668⟩,(R Z1868 u99 99),(R u59 Z3005 59),Z5151⟩,⟨⟨Z1040,Z7689,Z1040,Z1040⟩,(R (R Z2108 u9 9) u57 57),Z3335,Z5544⟩,⟨(R Z1330 u10 10),Z2339,Z3701,(R (R Z6893 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7091,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1574 32),(R (R Z2759 u50 50) u53 53),Z4862⟩,⟨⟨Z770,Z7416,Z770,Z770⟩,Z1932,(R (R Z3103 u123 123) u128 128),Z5201⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z7715,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u74 Z2172 74),Z3447,Z5764⟩,⟨Z1360,(R u112 Z2378 112),Z3765,(R (R Z6941 u6 6) u70 70)⟩⟩,⟨⟨⟨Z531,(R (R Z7141 u35 35) u99 99),Z531,Z531⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u115 Z2818 115),Z4992⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7468,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1993,(R Z3179 u64 64),Z5300⟩,⟨⟨(R Z1198 u85 85),(R (R Z7775 u35 35) u99 99),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2241 u99 99) u123 123),Z3524,Z5858⟩,⟨(R Z1408 u123 123),(R u112 Z2429 112),Z3827,(R (R Z6964 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16306 ok16306)
