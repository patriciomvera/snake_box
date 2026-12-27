import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39741 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 1071972173323550790) (lf 1138821)) (node (lf 11879702701) (lf 6346382606463792283672) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 10805673996) (lf 7583965263) (lf 7583965263)) (node (lf 139654621749430) (lf 9076545758776975998988) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7527046286980976582788) (lf 837759151358033948) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622809) (lf 9298059825442386935848) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 17248698522) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 8781559984283183562766) (lf 2089087) (lf 2089087))) (node (node (lf 837756402579759242) (lf 918829992434565166) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 96718788214909369626001440) (lf 9371783754641110941742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 135254024044577) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 135253487173706) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824393) (lf 131952334995534) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 9372062992111659581512) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654084812974) (lf 1125974681820889096) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408207) (lf 1125991174495322148) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1188989886728962057) (lf 878288798419763216) (lf 9224480033421971603530) (lf 1188989886728962057)) (node (lf 483383) (lf 7527046284777389129752) (lf 483383) (lf 483383)) (node (lf 119861130453186) (lf 1157560353560641548) (lf 119861130453186) (lf 119861130453186)) (node (lf 136905775456473) (lf 91268994875406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95668115988618) (lf 819744752982736926) (lf 95668115988618) (lf 95668115988618)) (node (lf 4094124077) (lf 9372080988917983051816) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 141303753916452) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388927) (lf 11141333030) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1288081172622204942) (lf 981883685752750132) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 9445588753034933305504) (lf 8855355988668131672116) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 134155989721284) (lf 76974940848136) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162407) (lf 91269800181796) (lf 3162407) (lf 3162407))) (node (node (lf 3288703013) (lf 1117012565295038554) (lf 3288703013) (lf 3288703013)) (node (lf 8560262142083443753096) (lf 1144031961552699470) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986913395) (lf 8781541966586139164680) (lf 7986913395) (lf 7986913395)) (node (lf 3440993) (lf 1044946171204288548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624254603) (lf 1144003925214478352) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 1540295950055702615) (lf 1157555955648282638) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 68727731871803) (lf 1107970180258906126) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114910844559501) (lf 810740302842593320) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684992669) (lf 9297996777246626889772) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 141301338636356) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 15972810788) (lf 3252619) (lf 3252619))) (node (node (lf 270353) (lf 1144021519950659638) (lf 270353) (lf 270353)) (node (lf 125907571875973) (lf 9371846811632964010042) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835670185) (lf 945833996200296456) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326259) (lf 1071964473789366340) (lf 3326259) (lf 3326259))) (node (node (lf 3288719399) (lf 6862873421732043227152) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 9298276037806919712880) (lf 44535388921925) (lf 44535388921925)) (node (lf 13724936103172250681396) (lf 7231763265011608305676) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3244397) (lf 7305793449980110340134) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112710479093899) (lf 918841536568459288) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639543) (lf 900806792127774750) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 15570108449) (lf 16577650887) (lf 16577650887)) (node (lf 1144052860663447738) (lf 8560036925811680657422) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1261056276323049480) (lf 837764099630121004) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12819325103) (lf 1135001672419491884) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 1157559257941311558) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 127556503011396) (lf 3244303) (lf 3244303))) (node (node (lf 100617059377319) (lf 981894680869027912) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 918844280381472840) (lf 179226167328839) (lf 179226167328839)) (node (lf 200118633070636) (lf 84671522439176) (lf 200118633070636) (lf 200118633070636)) (node (lf 3211591) (lf 137453047595130) (lf 3211591) (lf 3211591))) (node (node (lf 855780697969049742) (lf 8855148803294062952464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713499443340) (lf 141296371269640) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 84671790874636) (lf 2023543) (lf 2023543)) (node (lf 3211639) (lf 9076843010646034153510) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 9003056051943247773766) (lf 1597579)) (node (lf 11879686313) (lf 7526974227183351070744) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 88520081571852) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 9076689873965052117004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 43433863553039) (lf 954852741669879836) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254890043) (lf 1080956277062484008) (lf 8254890043) (lf 8254890043)) (node (lf 16711885001) (lf 107762944606244) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 1108000966584483854) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 981886983952621706) (lf 981880387217866798) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564833) (lf 1116988373153202222) (lf 1564833) (lf 1564833)) (node (lf 1153043564894748832) (lf 1157555961688080488) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3522845) (lf 16376283252) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160329) (lf 963886879429279828) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 8855392030659290234956) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211025) (lf 945847190340026376) (lf 7584211025) (lf 7584211025)) (node (lf 3539285) (lf 1044942872669356068) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92919001325701) (lf 810737552788455440) (lf 1126030762820190318) (lf 92919001325701)) (node (lf 1378164162030911540) (lf 9371765728147973521432) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 1531287651155116117) (lf 78073982910478) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905641107641) (lf 14094024718) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907356971112272592904) (lf 918823944785068062) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 1157533967026012198) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099197104318) (lf 1720474) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819095707) (lf 1144013272338382900) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 9372080995515052818484) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 7305541231908302716936) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 127553684439076) (lf 3309863) (lf 3309863))) (node (node (lf 3020201997) (lf 1135039058432458864) (lf 3020201997) (lf 3020201997)) (node (lf 181424653697099) (lf 1135043453861691470) (lf 181424653697099) (lf 181424653697099)) (node (lf 974963) (lf 1126015364691345416) (lf 974963) (lf 974963)) (node (lf 3539297) (lf 127557442535460) (lf 3539297) (lf 3539297)))) (node (node (node (lf 909811796654784651) (lf 878288798956634136) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7986405415) (lf 9298113862040845713436) (lf 7986405415) (lf 7986405415)) (node (lf 14564384979) (lf 1157560353694859278) (lf 14564384979) (lf 14564384979)) (node (lf 13946306041455445950522) (lf 891790796242845710) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 7674638256168252850316) (lf 918826693899681832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1157559257807093828) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 107763280150566) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 954865386523361338) (lf 1319057) (lf 1319057)) (node (lf 125908377182341) (lf 1135009369000886330) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020815994978472) (lf 10335879176) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375425) (lf 115462009733190) (lf 3375425) (lf 3375425))) (node (node (lf 3154436111) (lf 8855121781696298680336) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 141300398063649) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028053) (lf 9002650696090946486284) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309935) (lf 9076680881059448520742) (lf 3309935) (lf 3309935)))) (node (node (node (lf 112709673787525) (lf 981874339165716504) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825541145) (lf 9372026940224896368670) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 17248977012) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 9224119712466432475150) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 94568939372588) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 9371927868729675431980) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 1157552661139882058) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 137452107808836) (lf 3408145) (lf 3408145))) (node (node (lf 100067236438178) (lf 1144024267454660680) (lf 100067236438178) (lf 100067236438178)) (node (lf 1646665) (lf 1080973869248528456) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 1044919785072951304) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342663) (lf 1108016360552579182) (lf 3342663) (lf 3342663))) (node (node (lf 1071961176664227982) (lf 774698305979777040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232104534087) (lf 891801246032773128) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511223) (lf 882782497342259212) (lf 69827109511223) (lf 69827109511223)) (node (lf 3408249) (lf 945864786552864836) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 13221601413) (lf 3441023) (lf 1044950575827714122) (lf 13221601413)) (node (lf 16174686377) (lf 6198817661073102192664) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 891801246301208588) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445950943320) (lf 1108000966450266124) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1216014783430770703) (lf 1134996726765027356) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001528610971) (lf 9150566937645734903848) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 141300800765988) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 9076842997451894620174) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1279072875734892573) (lf 1144009973803499566) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1548449) (lf 9371909855430677545006) (lf 1548449) (lf 1548449)) (node (lf 1876131) (lf 1157562558757945448) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 134155988795496) (lf 3473695) (lf 3473695))) (node (node (lf 1044936279962468488) (lf 1135023665269669972) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 9298140910026889052236) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192074417) (lf 9224119709167897591816) (lf 132507192074417) (lf 132507192074417)) (node (lf 3490135) (lf 909835981346619428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110512261177481) (lf 918823943845543952) (lf 9076870068527682142312) (lf 110512261177481)) (node (lf 7852171301) (lf 6346391615862070296604) (lf 7852171301) (lf 7852171301)) (node (lf 134704470319301) (lf 1157532865903755278) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302006923448) (lf 135249460641806) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 79724190736521) (lf 981874339568369694) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331868826) (lf 1157552658723962918) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056893) (lf 16510042230) (lf 1056893) (lf 1056893))) (node (node (lf 12819095695) (lf 100066497511478) (lf 12819095695) (lf 12819095695)) (node (lf 178125984563269) (lf 1116992771199713334) (lf 178125984563269) (lf 178125984563269)) (node (lf 1621357445551554600) (lf 8781280757807751200776) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162411) (lf 882796796765044774) (lf 3162411) (lf 3162411))) (node (node (lf 3020201997) (lf 1135043456478969976) (lf 3020201997) (lf 3020201997)) (node (lf 120410282221707) (lf 9298276022413756923988) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528306159701) (lf 9224416946743304585224) (lf 66528306159701) (lf 66528306159701)) (node (lf 3260771) (lf 1071984262045827108) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42334217707533) (lf 783715955561054232) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292327) (lf 9298239962830412316700) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068499) (lf 2105380) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140443) (lf 1071934784022020110) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14429708441) (lf 981877088682983464) (lf 14429708441) (lf 14429708441)) (node (lf 8523341883) (lf 7896125292435443646508) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 909835987185123398) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 127554489745446) (lf 3383707) (lf 3383707))) (node (node (lf 160531650773029) (lf 1116994973108994106) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670170696942895236) (lf 8855419042361449857082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846250187) (lf 108860778528776) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 1107994370320023622) (lf 3522881) (lf 3522881))) (node (node (lf 7449468943) (lf 702640711941718032) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 141303619682337) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664461525) (lf 9395535884) (lf 139104664461525) (lf 139104664461525)) (node (lf 3441009) (lf 9002902911963730853926) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479093893) (lf 1135014318682636312) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639145) (lf 8043618178033072422952) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 17249026170) (lf 8120901717) (lf 8120901717)) (node (lf 8389615677) (lf 9076680867865308987406) (lf 8389615677) (lf 8389615677))) (node (node (lf 87421711769739) (lf 1080958479508570156) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325151) (lf 9298276000423524368428) (lf 17114325151) (lf 17114325151)) (node (lf 1056863) (lf 1157559258209747018) (lf 1056863) (lf 1056863)) (node (lf 3522833) (lf 130855172161606) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241189) (lf 981896879892283468) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 8855419050058031251528) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648386740367253550) (lf 882780298319003656) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3539273) (lf 882796790993436708) (lf 3539273) (lf 3539273))) (node (node (lf 3288719377) (lf 9371765723749927010320) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 115457848778760) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826975031351) (lf 1044912086343516172) (lf 69826975031351) (lf 69826975031351)) (node (lf 3506553) (lf 9076870048736472842308) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 40133852274697) (lf 734170311808974864) (lf 9003083075740035301450) (lf 40133852274697)) (node (lf 450613) (lf 6862900447727854010392) (lf 450613) (lf 450613)) (node (lf 1080978823225868432) (lf 141301338177548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 113643749955257345633878072) (lf 9076870017950147264524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 783713206245908618) (lf 878296495940796446) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451571470490) (lf 9298239969427482083368) (lf 137451571470490) (lf 137451571470490)) (node (lf 122610245066955) (lf 141302814277668) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 9224443971639603740686) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 87971467575436) (lf 918833290969448500) (lf 87971467575436) (lf 87971467575436)) (node (lf 2105529) (lf 9372080992216517935150) (lf 2105529) (lf 2105529)) (node (lf 128658162860194) (lf 1157560360539963508) (lf 128658162860194) (lf 128658162860194)) (node (lf 3195173) (lf 137454926381166) (lf 3195173) (lf 3195173))) (node (node (lf 19998818348) (lf 1117010366271782998) (lf 19998818348) (lf 19998818348)) (node (lf 7969930299079227113608) (lf 9298276018015710412876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1153054011731804336) (lf 8781532959386884407304) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3539291) (lf 1098987168514752548) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900812294115631236) (lf 981874338628845584) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134153036562613) (lf 7379472334386467536924) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154915848402) (lf 1044923633766301710) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827377979483) (lf 891797398144729102) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697059465) (lf 1144003926154002462) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 837764093925867564) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 891820489163980868) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 13288128548) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 1080963977066709046) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 9372080996614564446262) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474212521) (lf 6124958618387998687240) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326251) (lf 1125991176643493926) (lf 3326251) (lf 3326251))) (node (node (lf 103365905588364) (lf 5756068777307456864272) (lf 103365905588364) (lf 103365905588364)) (node (lf 1053954476615417994) (lf 9298239996915272777818) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727597867061) (lf 78074720927756) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211625) (lf 1126030756914511908) (lf 3211625) (lf 3211625)))) (node (node (node (lf 86321394720907) (lf 837759151089598488) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 8855211861385427648542) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 17248632906) (lf 16577650899) (lf 16577650899)) (node (lf 140204578791643) (lf 7231871352502177021966) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14362591384) (lf 1144006675268616232) (lf 14362591384) (lf 14362591384)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 1044943976006484038) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 137450094542886) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 918844288233209928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757857351) (lf 9298239979323086733370) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7583932461) (lf 130851011411976) (lf 7583932461) (lf 7583932461)) (node (lf 3227973) (lf 1126010967852793930) (lf 3227973) (lf 3227973))) (node (node (lf 131403519221903) (lf 6641539514444890226704) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 1157502079175065608) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135043461982748852) (lf 111060070252556) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3539313) (lf 1071972171176067110) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7526974222789667537028) (lf 774708756574732316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622745) (lf 9371783751342576058408) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 108861986971718) (lf 8120901657) (lf 8120901657)) (node (lf 140754468946164) (lf 8560181040999756775438) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 120409073885339) (lf 810743601377476654) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 9150404811357684154414) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 141303217799278) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 14094516298) (lf 3473689) (lf 3473689))) (node (node (lf 89462576903014139050622984) (lf 1144026466477916236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135164195684672269221896) (lf 9150666034429723279432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203907735727) (lf 1044909887320260616) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293515) (lf 1044926379994693668) (lf 3293515) (lf 3293515))) (node (node (lf 7583703085) (lf 918813494055895056) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 1157560353292206088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672183) (lf 7305658327697637818380) (lf 140204444672183) (lf 140204444672183)) (node (lf 3244411) (lf 8781560015069509140550) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 1335429) (lf 3416479) (lf 1098993771087822918) (lf 1335429)) (node (lf 11879702697) (lf 6420169582758764707864) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 9396297740) (lf 5436465169) (lf 5436465169)) (node (lf 136356019486902) (lf 9076680866765797359628) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1171471) (lf 900809546141335580) (lf 1171471) (lf 1171471)) (node (lf 9150418326558640242840) (lf 9371846801737359360040) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 141303217340526) (lf 14564368585) (lf 14564368585)) (node (lf 69827243729007) (lf 9076707889463073259534) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 981871590655615114) (lf 95668451000366) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564861) (lf 900815588220796974) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 135254024134774) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 137452510462026) (lf 3440925) (lf 3440925))) (node (node (lf 101716168335497) (lf 136350381572174) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 9372081006510169096264) (lf 128107132035271) (lf 128107132035271)) (node (lf 139654017663150) (lf 7231871349203642138632) (lf 139654017663150) (lf 139654017663150)) (node (lf 3457359) (lf 891820483057057828) (lf 3457359) (lf 3457359)))) (node (node (node (lf 84122371432581) (lf 756694357259911184) (lf 1108013065775792232) (lf 84122371432581)) (node (lf 7718002743) (lf 774702704026288152) (lf 7718002743) (lf 7718002743)) (node (lf 1744981) (lf 1157562552583929868) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 107761669537806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187857) (lf 837759151492251678) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 7379481350381815316524) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356763) (lf 137449758998564) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204310257855) (lf 13154598980) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288081174635479071) (lf 1080962877555081268) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1614019) (lf 9150548929844295155764) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 630578717038575624) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 107762474844196) (lf 3211559) (lf 3211559))) (node (node (lf 3288702989) (lf 1135026963804553306) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 1080983764853276750) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 8560199052099731406856) (lf 8255348851) (lf 8255348851)) (node (lf 3473761) (lf 1098989367538040868) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10403045515) (lf 734172511369134104) (lf 10403045515) (lf 10403045515)) (node (lf 3825655847) (lf 9150485866255372320796) (lf 3825655847) (lf 3825655847)) (node (lf 1540295949653041222) (lf 1098956383061966862) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 69827243696219) (lf 1125984578768420878) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 114910844559497) (lf 819747502097350696) (lf 114910844559497) (lf 114910844559497)) (node (lf 16980091053) (lf 9371783753541599313964) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1044942876494856260) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 16375513124) (lf 3318163) (lf 3318163))) (node (node (lf 1319071) (lf 900822190994817082) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 9150503897146556252218) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664621449416) (lf 8559928836122088685576) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391797) (lf 1107993270808395844) (lf 3391797) (lf 3391797))) (node (node (lf 3288719375) (lf 7526956208386795044880) (lf 3288719375) (lf 3288719375)) (node (lf 5436448843) (lf 9372063014101892137072) (lf 5436448843) (lf 5436448843)) (node (lf 13724918087124272185396) (lf 7305550241306580729868) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3211631) (lf 945863685027954726) (lf 3211631) (lf 3211631)))) (node (node (node (lf 112711552835723) (lf 89620398850072) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639465) (lf 8855419026968287068190) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 17248878696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 8781397854696597929998) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1261056277933719577) (lf 900814494413422636) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325087) (lf 1144008871808450604) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 1157560357452955718) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 130855037943876) (lf 3293455) (lf 3293455))) (node (node (lf 819750800968704162) (lf 1080973872671359048) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117661167575234) (lf 8855355999663247949896) (lf 117661167575234) (lf 117661167575234)) (node (lf 200119438377004) (lf 882790198487318536) (lf 200119438377004) (lf 200119438377004)) (node (lf 3227975) (lf 1071984264998666344) (lf 3227975) (lf 3227975))) (node (node (lf 1071961176731410598) (lf 6420241635954756255760) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114362968211596) (lf 1157516372826439688) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511283) (lf 891797398010511372) (lf 69827109511283) (lf 69827109511283)) (node (lf 3252619) (lf 9003083055948826001446) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 106663500660868) (lf 3539325) (lf 9076843028238220197958) (lf 106663500660868)) (node (lf 11879686289) (lf 702645109988229144) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 141296639705100) (lf 7583965201) (lf 7583965201)) (node (lf 66528440295513) (lf 9002920912068589207564) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 43433863667727) (lf 963859940924637212) (lf 43433863667727) (lf 43433863667727)) (node (lf 516155) (lf 1116985074618318888) (lf 516155) (lf 516155)) (node (lf 14564270233) (lf 141300398063652) (lf 14564270233) (lf 14564270233)) (node (lf 69826975227967) (lf 1126015365093998606) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1286173) (lf 1080959579020197934) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 1135002771931119662) (lf 2105535) (lf 2105535)) (node (lf 2900082) (lf 1157559260223012968) (lf 2900082) (lf 2900082)) (node (lf 3359007) (lf 16510500982) (lf 3359007) (lf 3359007))) (node (node (lf 828759099802173576) (lf 981901277938794580) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128107132035269) (lf 9298113888429124780108) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161841) (lf 8560036922513145774088) (lf 7584161841) (lf 7584161841)) (node (lf 3359063) (lf 1071964470836232228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110512261111941) (lf 819744752043212816) (lf 1126034061355073652) (lf 110512261111941)) (node (lf 1482805) (lf 7527172385566955733016) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 141296773922830) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812360920) (lf 127552879132686) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849072140) (lf 89620801503262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 1157536166049300518) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881518900173848766) (lf 15570518120) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14966579355) (lf 837769597188259894) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 7453115184498247565320) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 130852219371556) (lf 3326247) (lf 3326247))) (node (node (lf 368677) (lf 1135039060579942512) (lf 368677) (lf 368677)) (node (lf 181425459003467) (lf 1144050653250650190) (lf 181425459003467) (lf 181425459003467)) (node (lf 1007731) (lf 8781695088973470040072) (lf 1007731) (lf 1007731)) (node (lf 3162467) (lf 130855977467940) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1155085) (lf 756694357796782104) (lf 1155085) (lf 1155085)) (node (lf 11437512784544570728486) (lf 8855401011470265925660) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384967) (lf 1157562552718147598) (lf 14564384967) (lf 14564384967)) (node (lf 13946297033705831219258) (lf 909805195020763150) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 7674638256168252850312) (lf 92369916117032) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 9298059827641410191404) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1157560357318737988) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 963872585778118714) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 1144016568389845050) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664621220008) (lf 9127100424) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440961) (lf 1044943975536721990) (lf 3440961) (lf 3440961))) (node (node (lf 7449468967) (lf 5829873768000938803216) (lf 7449468967) (lf 7449468967)) (node (lf 6241755211) (lf 141300800765985) (lf 6241755211) (lf 6241755211)) (node (lf 139104933028021) (lf 9076437672385918910476) (lf 139104933028021) (lf 139104933028021)) (node (lf 3342703) (lf 945864784539598886) (lf 3342703) (lf 3342703)))) (node (node (node (lf 95118293082253) (lf 1080953530968047640) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 7527046293573482151976) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 16510099574) (lf 8120901719) (lf 8120901719)) (node (lf 8389615733) (lf 7453367389375915655182) (lf 8389615733) (lf 8389615733))) (node (node (lf 14563877001) (lf 954857689941966892) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 9150666019036560490540) (lf 17114325175) (lf 17114325175)) (node (lf 1144036915530088606) (lf 1071967769371164705) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3440913) (lf 111063962566726) (lf 3440913) (lf 3440913))) (node (node (lf 1384489) (lf 112161125417036) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 1117002666804363336) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856700463) (lf 1071941382837223432) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424585) (lf 1126030759062093934) (lf 3424585) (lf 3424585))) (node (node (lf 1450033) (lf 8855211853688846254096) (lf 1450033) (lf 1450033)) (node (lf 61028197556295) (lf 1157533965012746248) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440148023) (lf 891789696731217932) (lf 66528440148023) (lf 66528440148023)) (node (lf 3424633) (lf 9076689904751377694788) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 107761535877253) (lf 3473791) (lf 8781695125257353756746) (lf 107761535877253)) (node (lf 16174686353) (lf 6346391613663047041048) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 1157533965281181708) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950943288) (lf 1126015364959780876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87420906365067) (lf 1144003926019784732) (lf 87420906365067) (lf 87420906365067)) (node (lf 104466222637210) (lf 9298140890235679752232) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978123) (lf 14093156385) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138711704186097745982) (lf 9224416950041839468558) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10478164998020239958028) (lf 819754099167117364) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 9150666020136072118318) (lf 2105533) (lf 2105533)) (node (lf 1925315) (lf 1157559260625666158) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 135255500439656) (lf 3490079) (lf 3490079))) (node (node (lf 1044936280432255112) (lf 1144030864524427348) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 9150666036628746534988) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507191877809) (lf 7305793433487435923464) (lf 132507191877809) (lf 132507191877809)) (node (lf 3539287) (lf 115462009045028) (lf 3539287) (lf 3539287)))) (node (node (node (lf 110512261243017) (lf 89619861979152) (lf 9224480049914646020200) (lf 110512261243017)) (node (lf 11363716799950966136868) (lf 7379409283991684235292) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704738771141) (lf 891801246435426318) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854496202495295672) (lf 137448483930126) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 97316511015053) (lf 1080953531370700830) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107381) (lf 9371765739143089799212) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331803290) (lf 1071947978161569825) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056889) (lf 16778477690) (lf 1056889) (lf 1056889))) (node (node (lf 14966579343) (lf 954863187500105782) (lf 14966579343) (lf 14966579343)) (node (lf 178126521434181) (lf 9298239977124063477814) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621361843598065704) (lf 9076428662987640897544) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195179) (lf 115459862249510) (lf 3195179) (lf 3195179))) (node (node (lf 103365905588364) (lf 1144050655733727352) (lf 103365905588364) (lf 103365905588364)) (node (lf 129206375243915) (lf 9372081013107238862932) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727329415253) (lf 9003083039456151584776) (lf 68727329415253) (lf 68727329415253)) (node (lf 3309923) (lf 1108013059601661988) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42334217805837) (lf 878297595049787416) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577454263) (lf 9372026939125384740892) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 13288128545) (lf 14967038163) (lf 14967038163)) (node (lf 140204713140411) (lf 1098956382188896270) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14429905049) (lf 1080956280485314600) (lf 14429905049) (lf 14429905049)) (node (lf 4228309039) (lf 8043699245025388494892) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1157536168196784198) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761))) (node (node (lf 160532187643941) (lf 1135009371618508858) (lf 160532187643941) (lf 160532187643941)) (node (lf 8412670172895966150788) (lf 9150566947541339553850) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 137454927306954) (lf 111059801817096) (lf 137454927306954) (lf 137454927306954)) (node (lf 3547567) (lf 1126008768829538374) (lf 3547567) (lf 3547567))) (node (node (lf 61026049777679) (lf 6198817656675055681552) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 141303753916449) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664330421) (lf 91268860657676) (lf 139104664330421) (lf 139104664330421)) (node (lf 3457393) (lf 9076689888258703278118) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552835717) (lf 1144003925751349272) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 8855274917277769089064) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 10335060001) (lf 5973385241) (lf 5973385241)) (node (lf 8389566557) (lf 9224254820455253835790) (lf 8389566557) (lf 8389566557))) (node (node (lf 102815008792731) (lf 1116987276527599660) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 9372080991117006307372) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778273) (lf 1157560357721391178) (lf 778273) (lf 778273)) (node (lf 3375385) (lf 134153707094086) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241161) (lf 1080976071694614604) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9150566955237920948296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648379043718479918) (lf 891787497707962376) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3162443) (lf 891803990382395428) (lf 3162443) (lf 3162443))) (node (node (lf 7583703087) (lf 7527172381168909221904) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 1044923633363648520) (lf 61028197556239) (lf 61028197556239)) (node (lf 13798705064518622036022) (lf 1071933684510392332) (lf 13798705064518622036022) (lf 13798705064518622036022)) (node (lf 3539321) (lf 9224480030123436720196) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 40134926016521) (lf 878285499884830736) (lf 9076870052035007725642) (lf 40134926016521)) (node (lf 7717969973) (lf 6346436649659320827928) (lf 7717969973) (lf 7717969973)) (node (lf 120410953392339) (lf 1157552656979132428) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 9076897039547911536652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86871083442314) (lf 783715955963707422) (lf 86871083442314) (lf 86871083442314)) (node (lf 137451705688218) (lf 9372026945722454507560) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003676356819) (lf 141303216980004) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824415) (lf 9076897040647423164430) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103364831715482) (lf 98966985883700) (lf 103364831715482) (lf 103364831715482)) (node (lf 1450145) (lf 9371765743541136310324) (lf 1450145) (lf 1450145)) (node (lf 16443580645) (lf 1157562559563251828) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 135256305746036) (lf 3227941) (lf 3227941))) (node (node (lf 19998916652) (lf 1135024764781297750) (lf 19998916652) (lf 19998916652)) (node (lf 8560226109437932765320) (lf 9372081008709192351820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153054011731607728) (lf 7453376393276635529224) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3318163) (lf 1107994367903711268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 1080953530431176720) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16376070325) (lf 8855211860285916020764) (lf 16376070325) (lf 16376070325)) (node (lf 134154714497220) (lf 1157552657113350158) (lf 134154714497220) (lf 134154714497220)) (node (lf 69827377979451) (lf 909811796654243854) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559503) (lf 774711505823563816) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058221) (lf 8043618180232095678508) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1157533969039278148) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 13556596772) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 1116992774085738550) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803273) (lf 7231763262812585050120) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 891820488694218820) (lf 3457327) (lf 3457327))) (node (node (lf 12617883788) (lf 5829855753602429288464) (lf 12617883788) (lf 12617883788)) (node (lf 8634058123378647646346) (lf 9372026973210245202010) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528305913909) (lf 693632417335984140) (lf 66528305913909) (lf 66528305913909)) (node (lf 3228009) (lf 1108019656671526948) (lf 3228009) (lf 3228009)))) (node (node (node (lf 95117487743115) (lf 878304192119652376) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655861) (lf 9297933719155262193694) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1720353) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578660539) (lf 7305658328797149446158) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14362787992) (lf 783720904101576748) (lf 14362787992) (lf 14362787992)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 1157552660871446598) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 108864805060676) (lf 3293453) (lf 3293453))) (node (node (lf 161631296618535) (lf 109962102161480) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 9372026955618059157562) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389238829) (lf 134149546344456) (lf 8389238829) (lf 8389238829)) (node (lf 3293509) (lf 127557442945128) (lf 3293509) (lf 3293509))) (node (node (lf 131404458746023) (lf 6862900443329807499280) (lf 131404458746023) (lf 131404458746023)) (node (lf 114362968260804) (lf 725157614459142152) (lf 114362968260804) (lf 114362968260804)) (node (lf 1135043461982617780) (lf 14094008332) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3178869) (lf 1108000968195096614) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7527046280383705464964) (lf 783715955829489692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622837) (lf 7527172394363048755240) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 111061009776673) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606975676) (lf 8781541969884674048014) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102815008776331) (lf 819750800632234030) (lf 102815008776331) (lf 102815008776331)) (node (lf 1056831) (lf 837765193437495342) (lf 1056831) (lf 1056831)) (node (lf 2105567) (lf 134154512400417) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 127556905664586) (lf 3490073) (lf 3490073))) (node (node (lf 89464347826477860678582308) (lf 116559171977294) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99135754527527676485877768) (lf 9298239987019668127816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654084813034) (lf 1071931485487136776) (lf 139654084813034) (lf 139654084813034)) (node (lf 3342667) (lf 1071947978161569828) (lf 3342667) (lf 3342667))) (node (node (lf 3288670225) (lf 9298239956233342550032) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 1157562552315494408) (lf 1712209) (lf 1712209)) (node (lf 136905775308983) (lf 945847190608461836) (lf 136905775308983) (lf 136905775308983)) (node (lf 3277179) (lf 9002920943954426413126) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 1597573) (lf 3441021) (lf 1108000970342580294) (lf 1597573)) (node (lf 11879702673) (lf 6862891440528599253016) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 141297580081164) (lf 5436448841) (lf 5436448841)) (node (lf 139654554370230) (lf 8781541968785162420236) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 25840603766799) (lf 918823944650850332) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 8855355982071061905448) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 141304022646906) (lf 16711885013) (lf 16711885013)) (node (lf 69827243728991) (lf 9224281842053018107918) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 981886983952629915) (lf 954858789453594670) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 8855355985369596788782) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 141303754670198) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 15570976872) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402121) (lf 138549404860494) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 1080976068271784012) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385)) (node (lf 3391829) (lf 909834881834975268) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92918464454789) (lf 774708755769425936) (lf 1126027464285306984) (lf 92918464454789)) (node (lf 942135) (lf 7895981166252251250712) (lf 942135) (lf 942135)) (node (lf 64327403610181) (lf 10805690382) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238745) (lf 108861181181966) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9346855575561) (lf 878304192522305566) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107771) (lf 7527055302971760164908) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 141304022384676) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099734106334) (lf 13288816710) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613844549646) (lf 1116991674574110772) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630403) (lf 8855419039062914973748) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 6124949611188743929864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 108861986488356) (lf 3227943) (lf 3227943))) (node (node (lf 401453) (lf 1144034163059310682) (lf 401453) (lf 401453)) (node (lf 50033081294923) (lf 1117024657037197390) (lf 50033081294923) (lf 50033081294923)) (node (lf 958579) (lf 8781559980984648679432) (lf 958579) (lf 958579)) (node (lf 3490145) (lf 1107996566926999588) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624270987) (lf 878287699444989976) (lf 13624270987) (lf 13624270987)) (node (lf 4228309031) (lf 7822338307344378200092) (lf 4228309031) (lf 4228309031)) (node (lf 12618104422856315822150) (lf 1157559254183215118) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827243696187) (lf 747675606019506190) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 6493974569610265067656) (lf 837761900606865448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091037) (lf 7527172396562072010796) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1157552660737228868) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 16509747236) (lf 3350935) (lf 3350935))) (node (node (lf 1319069) (lf 918836589504331834) (lf 1319069) (lf 1319069)) (node (lf 117111747289221) (lf 9298077849736501100602) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621449384) (lf 8781289765007005958152) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359031) (lf 1126007669317910596) (lf 3359031) (lf 3359031))) (node (node (lf 7449485359) (lf 684626313432203280) (lf 7449485359) (lf 7449485359)) (node (lf 51132458688581) (lf 9372081028500401651824) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936101522781667380) (lf 7453124193896525578252) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3244399) (lf 8560172046994641551398) (lf 3244399) (lf 3244399)))) (node (node (node (lf 86321394720901) (lf 954852741401444376) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825639449) (lf 9150666011339979096094) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 17248927854) (lf 1777753) (lf 1777753)) (node (lf 1135045110511911098) (lf 9002758783581515202574) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10330573028833030774792) (lf 918828892922937388) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 8855392013067104190508) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 1157562556476244038) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 134153572876356) (lf 3326223) (lf 3326223))) (node (node (lf 95668787273890) (lf 1117002669690388552) (lf 95668787273890) (lf 95668787273890)) (node (lf 13423403202) (lf 9150503904843137646664) (lf 13423403202) (lf 13423403202)) (node (lf 1957999) (lf 891797397742075912) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 1126027460527210600) (lf 3260743) (lf 3260743))) (node (node (lf 1071953480082833550) (lf 7379472327789397770256) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 44535523139655) (lf 882794046778015752) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440377431) (lf 1125984578634203148) (lf 66528440377431) (lf 66528440377431)) (node (lf 3309943) (lf 9076870032243798425638) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 9463472261) (lf 3359103) (lf 9003083073541012045894) (lf 9463472261)) (node (lf 16174686381) (lf 7895909108658213191704) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 882794047046451212) (lf 14027432137) (lf 14027432137)) (node (lf 66528440295481) (lf 1044950571666964492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1216014782356914191) (lf 1080953531236483100) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1007675) (lf 8855392010868080934952) (lf 1007675) (lf 1007675)) (node (lf 16711884953) (lf 141300532297764) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747998) (lf 8781695092272004923406) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1279055281669775372) (lf 1116988376039227438) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1548473) (lf 1144009971320078382) (lf 1548473) (lf 1548473)) (node (lf 1925349) (lf 1108013059601661985) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 16778936442) (lf 3408159) (lf 3408159))) (node (node (lf 1044936280432255142) (lf 1080980469741125716) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912455598217) (lf 8855401037858544992332) (lf 114912455598217) (lf 114912455598217)) (node (lf 111225898279995991730552880) (lf 8781397851398063046664) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424599) (lf 1107993268392067108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001391241) (lf 837759150552727568) (lf 1126035160866701430) (lf 92919001391241)) (node (lf 3825639461) (lf 9372026936926361485336) (lf 3825639461) (lf 3825639461)) (node (lf 119311307530437) (lf 1157516373229092878) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812360888) (lf 130851414065166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849072136) (lf 954852741804097566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 9371729710346070769708) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967331868874) (lf 141301338390566) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105473) (lf 15973171310) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 900819991971561526) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098120) (lf 945832896688652296) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424553) (lf 135250265948196) (lf 3424553) (lf 3424553))) (node (node (lf 499757) (lf 1144046257687216240) (lf 499757) (lf 499757)) (node (lf 181425459019851) (lf 1144052852273938510) (lf 181425459019851) (lf 181425459019851)) (node (lf 2007157) (lf 9003056017858387312648) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 135254024044580) (lf 3195235) (lf 3195235)))) (node (node (node (lf 24740957921293) (lf 774708756306296856) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639143) (lf 8855419025868775440412) (lf 12416639143) (lf 12416639143)) (node (lf 16577667287) (lf 1319066) (lf 16577667287) (lf 16577667287)) (node (lf 13946306040905085960250) (lf 115458250670094) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 7674638256168252833928) (lf 954855490918711336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341807) (lf 9371846803936382615596) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 1157562556342026308) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 111061815083046) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 981886984287633466) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 8855392020763685584954) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 91268592222216) (lf 16846282987) (lf 16846282987)) (node (lf 3473729) (lf 1071965573300994118) (lf 3473729) (lf 3473729))) (node (node (lf 4228243471) (lf 6420169578360718196752) (lf 4228243471) (lf 4228243471)) (node (lf 5167996941) (lf 141302814277665) (lf 5167996941) (lf 5167996941)) (node (lf 136905641205973) (lf 9224011624975863758860) (lf 136905641205973) (lf 136905641205973)) (node (lf 3375473) (lf 8560181054193896308774) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112710479126669) (lf 1116982327987077144) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 8855211866882985787432) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 17248993398) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 8560172033800502018062) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14564139161) (lf 963864889196724268) (lf 14564139161) (lf 14564139161)) (node (lf 12819226783) (lf 9298239971626505338924) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 1071967772794011722) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 14094483526) (lf 3457297) (lf 3457297))) (node (node (lf 26940786663461) (lf 954875282128011340) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1135017065582280776) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438094895) (lf 1125984578365767688) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457353) (lf 1126034057596977268) (lf 3457353) (lf 3457353))) (node (node (lf 3288719405) (lf 7379481334988652527632) (lf 3288719405) (lf 3288719405)) (node (lf 43435743043599) (lf 1157536164036034568) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975260759) (lf 909804095509135372) (lf 69826975260759) (lf 69826975260759)) (node (lf 3449251) (lf 8781695121958818873412) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1122313) (lf 3506559) (lf 9003056054142271029322) (lf 1122313)) (node (lf 8855234388183685070992) (lf 6420178589958019465240) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027399313) (lf 909815644810723340) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445950812216) (lf 8781695091172493295628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96216999387275) (lf 756694358199435294) (lf 96216999387275) (lf 96216999387275)) (node (lf 137451705696443) (lf 9371927866530652176424) (lf 137451705696443) (lf 137451705696443)) (node (lf 1558312547588472923) (lf 14093918244) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 115457138711701987074490430) (lf 9003083042754686468110) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10478164998020239958028) (lf 837768497676632116) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 9298239972726016966702) (lf 1515697) (lf 1515697)) (node (lf 1925283) (lf 1157560360137310318) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 134156391448686) (lf 3522847) (lf 3522847))) (node (node (lf 3959808045) (lf 981902377450422358) (lf 3959808045) (lf 3959808045)) (node (lf 128107668906121) (lf 9298239989218691383372) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789224625) (lf 7453367386077380771848) (lf 132506789224625) (lf 132506789224625)) (node (lf 3359067) (lf 1044943972181000228) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756688309946753156) (lf 954852740864573456) (lf 9224480056511715786868) (lf 756688309946753156)) (node (lf 12617973941) (lf 711654508266242076) (lf 12617973941) (lf 12617973941)) (node (lf 1098997070630109380) (lf 1157533965415399438) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056315) (lf 84671925092366) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059469) (lf 1116982328389730334) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107373) (lf 7379535393577343860780) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1157555957258895398) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 11140382756) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592719) (lf 963870386754863158) (lf 122608365592719) (lf 122608365592719)) (node (lf 178126521466949) (lf 9372026953419035902006) (lf 178126521466949) (lf 178126521466949)) (node (lf 136905372803301) (lf 78074452492296) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 1071947981114949670) (lf 3244331) (lf 3244331))) (node (node (lf 12617908397) (lf 1144052854756982908) (lf 12617908397) (lf 12617908397)) (node (lf 1053962173263995074) (lf 9372026971011221946454) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 68727329415221) (lf 9076870015751124008968) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342691) (lf 1126027458379579428) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1207006484530069517) (lf 810737553325326360) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16577388711) (lf 9372080982320913285148) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 13288874054) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163835) (lf 1107963581577854990) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 14429905055) (lf 1116985077504344104) (lf 14429905055) (lf 14429905055)) (node (lf 4228309023) (lf 8855355984270085161004) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 115462009045025) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529))) (node (node (lf 160532187676709) (lf 1144016570873266234) (lf 160532187676709) (lf 160532187676709)) (node (lf 1630279) (lf 9298140900131284402234) (lf 1630279) (lf 1630279)) (node (lf 8389533773) (lf 14093975560) (lf 8389533773) (lf 8389533773)) (node (lf 3178821) (lf 1071967772324249674) (lf 3178821) (lf 3178821))) (node (node (lf 91277957943850287122137102) (lf 6346391609265000529936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 725156514947497992) (lf 114912724082829) (lf 114912724082829)) (node (lf 134705544077493) (lf 107761535320076) (lf 134705544077493) (lf 134705544077493)) (node (lf 3482023) (lf 8781559997477323096102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 734173611149213724) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 9150422822457658785832) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 17248239652) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 7453376396575170412558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407194837147) (lf 1135001675037114412) (lf 120407194837147) (lf 120407194837147)) (node (lf 516157) (lf 810743595673223214) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 1157562556744679498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 135253218738246) (lf 3408153) (lf 3408153))) (node (node (lf 57727112224777) (lf 1117004868713644108) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9298140907827865796680) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740299874350) (lf 909801896485879816) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3195211) (lf 909818389160312868) (lf 3195211) (lf 3195211))) (node (node (lf 3288703017) (lf 900799095546380304) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 1157552656710696968) (lf 61028197523471) (lf 61028197523471)) (node (lf 13798732086116386258998) (lf 1107962482066227212) (lf 13798732086116386258998) (lf 13798732086116386258998)) (node (lf 3187075) (lf 945866985710370886) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 40134926082057) (lf 734172510832263184) (lf 9076897073632771997770) (lf 40134926082057)) (node (lf 483381) (lf 7822176175558769311768) (lf 483381) (lf 483381)) (node (lf 117661972979906) (lf 1157555955514064908) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905775554777) (lf 10335928334) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 95667176464522) (lf 878297595452440606) (lf 95667176464522) (lf 95667176464522)) (node (lf 1548349) (lf 9298275998224501112872) (lf 1548349) (lf 1548349)) (node (lf 122610245066907) (lf 141303619682340) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578824383) (lf 9224480000436622770190) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 846764701413228684) (lf 954862087988478004) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105521) (lf 9297996781644673400884) (lf 2105521) (lf 2105521)) (node (lf 15638241477) (lf 1157562559697469558) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 137455329034356) (lf 3309861) (lf 3309861))) (node (node (lf 19998916654) (lf 1144031964036055126) (lf 19998916654) (lf 19998916654)) (node (lf 8560262138234951729288) (lf 1080980466318344270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9445818464106941382832) (lf 945864782526332936) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3375457) (lf 1126008766681628708) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 1116982327450206224) (lf 9597722763) (lf 9597722763)) (node (lf 16376103093) (lf 9371720694350722990108) (lf 16376103093) (lf 16376103093)) (node (lf 134154915848388) (lf 1071934784021995534) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732068443) (lf 1044919785475604494) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 97316510998665) (lf 783718705078321192) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058205) (lf 8855274919476792344620) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1157536168062566468) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 1720356) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 1135007172595253302) (lf 270365) (lf 270365)) (node (lf 125908377215173) (lf 8855337977568157040698) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 7305550239107557474312) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277107) (lf 115461875515460) (lf 3277107) (lf 3277107))) (node (node (lf 103365905588364) (lf 6346364587667236257808) (lf 103365905588364) (lf 103365905588364)) (node (lf 1053962173196812426) (lf 9298276025712291807322) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329169461) (lf 639588115316588556) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309929) (lf 1126034055449444388) (lf 3309929) (lf 3309929)))) (node (node (node (lf 112709673787531) (lf 900809545872900120) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655849) (lf 7379481342685233922078) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 1720481) (lf 14967038151) (lf 14967038151)) (node (lf 138004481663163) (lf 7453232281387094294542) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14362787998) (lf 810742501865848876) (lf 14362787998) (lf 14362787998)) (node (lf 8523341855) (lf 1080958476085739564) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1071965573770756166) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 111063828348996) (lf 3326221) (lf 3326221))) (node (node (lf 161631833489447) (lf 954873083104755784) (lf 161631833489447) (lf 161631833489447)) (node (lf 179225630408775) (lf 9298276008120105762874) (lf 179225630408775) (lf 179225630408775)) (node (lf 200119438671948) (lf 135249057988616) (lf 200119438671948) (lf 200119438671948)) (node (lf 3342661) (lf 130855977828462) (lf 3342661) (lf 3342661))) (node (node (lf 131403384938639) (lf 7379409277394614468624) (lf 131403384938639) (lf 131403384938639)) (node (lf 936861435992506508) (lf 1157503178686709768) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117027413064843444) (lf 130851279847436) (lf 1117027413064843444) (lf 1117027413064843444)) (node (lf 3195253) (lf 8781695105466144456742) (lf 3195253) (lf 3195253)))) (node (node (node (lf 7527046286980976582794) (lf 810737553593761820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416524441) (lf 900812289685913640) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 141300801421386) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946108) (lf 9076689875064563744782) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 120407194820747) (lf 837765199141748782) (lf 120407194820747) (lf 120407194820747)) (node (lf 499761) (lf 8043618181331607306286) (lf 499761) (lf 499761)) (node (lf 1826977) (lf 134154512506996) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 130855440597066) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678582280) (lf 117658683621454) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 9372026963314640552008) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144046262788374702) (lf 1098953083654012936) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3375437) (lf 1098969576328445988) (lf 3375437) (lf 3375437))) (node (node (lf 7583703081) (lf 9372080975723843518480) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 725157614727577612) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 8560036924712169029644) (lf 140204310192311) (lf 140204310192311)) (node (lf 3309947) (lf 9076707920249398837318) (lf 3309947) (lf 3309947)))))) (node (node (node (node (node (lf 1335435) (lf 3473789) (lf 8781695123058330501190) (lf 1335435)) (node (lf 16174686383) (lf 7379400274593406222360) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 76968230133772) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 9002902897670079692812) (lf 2039929) (lf 2039929))) (node (node (lf 43432789811215) (lf 89620667285532) (lf 43432789811215) (lf 43432789811215)) (node (lf 499771) (lf 9298077839840896450600) (lf 499771) (lf 499771)) (node (lf 14564368537) (lf 141298384551972) (lf 14564368537) (lf 14564368537)) (node (lf 69827243663455) (lf 1071972169565454350) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 981886983818403978) (lf 963865988708352046) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564849) (lf 1080959575597367342) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 141304023105658) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 15973630062) (lf 3490077) (lf 3490077))) (node (node (lf 128104984289417) (lf 139648916504654) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 1135019264605536332) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211049) (lf 7453232278088559411208) (lf 7584211049) (lf 7584211049)) (node (lf 3424597) (lf 115461874810916) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110510650499205) (lf 783715955024183312) (lf 1108016364310675566) (lf 110510650499205)) (node (lf 942139) (lf 8043555118842196099096) (lf 942139) (lf 942139)) (node (lf 64327672045637) (lf 84671925854222) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238713) (lf 111060204470286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82208726765350394861289480) (lf 900809546275553310) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074925) (lf 783720898397323308) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 1157532867514368038) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099733975230) (lf 13557252170) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579279) (lf 1135006073083625524) (lf 10671579279) (lf 10671579279)) (node (lf 1663171) (lf 9372026952319524274228) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 7231754255613330292744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 14094123044) (lf 3260711) (lf 3260711))) (node (node (lf 4094009381) (lf 1117024659922944112) (lf 4094009381) (lf 4094009381)) (node (lf 1486237360290627659) (lf 1135039055815114830) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8255365235) (lf 1044950571398529032) (lf 8255365235) (lf 8255365235)) (node (lf 3514795) (lf 1126010965704917028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624369291) (lf 734173610880778264) (lf 13624369291) (lf 13624369291)) (node (lf 7986470967) (lf 9298077833243826683932) (lf 7986470967) (lf 7986470967)) (node (lf 119311441748167) (lf 1107974028549603342) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 882783596853886990) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674566190327676371080) (lf 900812295390167080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9298010295745849426076) (lf 8855337969871575646252) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 1157555959272161348) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 16778215460) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 102265520767034) (lf 1319065) (lf 1319065)) (node (lf 125907840311429) (lf 1080966172667134010) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080992018976014504) (lf 9224011622776840503304) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3350935) (lf 909835986715361350) (lf 3350935) (lf 3350935))) (node (node (lf 4228243495) (lf 8043465042451602014224) (lf 4228243495) (lf 4228243495)) (node (lf 5167996997) (lf 9372081032898448162936) (lf 5167996997) (lf 5167996997)) (node (lf 139104933028069) (lf 8781289767206029213708) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 8781532975879558823974) (lf 3285391) (lf 3285391)))) (node (node (node (lf 95117487743109) (lf 963859940656201752) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 9298239963929923944478) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 16375881844) (lf 5973401685) (lf 5973401685)) (node (lf 1144052309766652090) (lf 9076545759876487626766) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10330573028833030774792) (lf 918841537910636588) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292335) (lf 9298140892434703007788) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 141301338685514) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 135253084520516) (lf 3375377) (lf 3375377))) (node (node (lf 100066833784994) (lf 1135017068199903304) (lf 100066833784994) (lf 100066833784994)) (node (lf 14362927298) (lf 9298077857433082495048) (lf 14362927298) (lf 14362927298)) (node (lf 69826572574799) (lf 115459056795656) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293511) (lf 1099009161297821806) (lf 3293511) (lf 3293511))) (node (node (lf 1071961176731410574) (lf 7527046280379342618640) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028331806795) (lf 1157532865501102088) (lf 61028331806795) (lf 61028331806795)) (node (lf 69827109511255) (lf 747674506507878412) (lf 69827109511255) (lf 69827109511255)) (node (lf 3375481) (lf 9224443984833743274022) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 13221568645) (lf 3383707) (lf 9076870049835984470086) (lf 13221568645)) (node (lf 11879653521) (lf 8043483061248158040088) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 1157532865769537548) (lf 16174948557) (lf 16174948557)) (node (lf 66528306077785) (lf 1071972169431236620) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1216014783430656015) (lf 1116982328255512604) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 138001394393243) (lf 8855419032465845207080) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150562459341049888920) (lf 111061479538724) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634747966) (lf 9003056021156922195982) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1279072873855819788) (lf 1135002774548742190) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1548465) (lf 9150548926545760272430) (lf 1548465) (lf 1548465)) (node (lf 1876163) (lf 1157560359734657128) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 130857453863016) (lf 3440927) (lf 3440927))) (node (node (lf 1044931881915957384) (lf 1117009266760155220) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668906181) (lf 8855419052257054507084) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192074449) (lf 9076545756577952743432) (lf 132507192074449) (lf 132507192074449)) (node (lf 3473751) (lf 1126007667169984548) (lf 3473751) (lf 3473751)))) (node (node (node (lf 110511187435657) (lf 900809545336029200) (lf 9003083092232709718120) (lf 110511187435657)) (node (lf 4094074917) (lf 9372080980121890029592) (lf 4094074917) (lf 4094074917)) (node (lf 134704738771155) (lf 882794047180668942) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 134149948997646) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849055752) (lf 963859941058854942) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 6862999537914772619308) (lf 8389107757) (lf 8389107757)) (node (lf 999919527894007962) (lf 1044926383820439590) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056895) (lf 16375824500) (lf 1056895) (lf 1056895))) (node (node (lf 122606218076303) (lf 918834390481076278) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 963870381587415094) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361844068098088) (lf 8559919828922833928200) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522857) (lf 137449289236516) (lf 3522857) (lf 3522857))) (node (node (lf 368653) (lf 1144046259834699888) (lf 368653) (lf 368653)) (node (lf 129207314784459) (lf 9298239993616737894484) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867123) (lf 9076842994153359736840) (lf 68727597867123) (lf 68727597867123)) (node (lf 3228003) (lf 137453047332900) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42333143965709) (lf 878296495538143256) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577405111) (lf 9150666010240467468316) (lf 16577405111) (lf 16577405111)) (node (lf 122609976631495) (lf 2105498) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 1044913185855143950) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12282224793) (lf 963862690173468712) (lf 12282224793) (lf 12282224793)) (node (lf 4228341791) (lf 918828887218683948) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 909835981346619425) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 14094221350) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447624741) (lf 1080966176089964602) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412634141899923931268) (lf 8855401027962940342330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 1098987171065266246) (lf 3506497) (lf 3506497))) (node (node (lf 7449600047) (lf 7379400270195359711248) (lf 7449600047) (lf 7449600047)) (node (lf 5167947789) (lf 141303216980001) (lf 5167947789) (lf 5167947789)) (node (lf 136905641074869) (lf 10335911948) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408241) (lf 8781541983078813581350) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552868493) (lf 1134996726496591896) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 7379535391378320605224) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 16778535034) (lf 5973385289) (lf 5973385289)) (node (lf 8389615709) (lf 8781532962685419290638) (lf 8389615709) (lf 8389615709))) (node (node (lf 972878685320454280) (lf 981879287706239020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 1157555959674814538) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 127556637229126) (lf 3490065) (lf 3490065))) (node (node (lf 22542605918217) (lf 963882481382768716) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9150548940839411433544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648386740367253582) (lf 747672307484622856) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3490121) (lf 1126035157108605046) (lf 3490121) (lf 3490121))) (node (node (lf 3288719401) (lf 7527055287578597376016) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330891) (lf 115457847992328) (lf 61029271330891) (lf 61029271330891)) (node (lf 65428660084791) (lf 115458116452364) (lf 65428660084791) (lf 65428660084791)) (node (lf 3473785) (lf 9076843027138708570180) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 22541666230281) (lf 3539327) (lf 9076843030437243453514) (lf 22541666230281)) (node (lf 3959873589) (lf 6641539518842936737816) (lf 3959873589) (lf 3959873589)) (node (lf 16174948497) (lf 115459526590476) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445145505848) (lf 9076842996352382992396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 96217938927759) (lf 774708756708950046) (lf 96217938927759) (lf 96217938927759)) (node (lf 1126004373065261210) (lf 9150666016837537234984) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765696389844770185290) (lf 17248698404) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578889967) (lf 9076870019049658892302) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 103914386186381) (lf 900818892459933748) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 9372062977818008420398) (lf 1515681) (lf 1515681)) (node (lf 1597603) (lf 1157562559160598638) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 135255903092846) (lf 3178789) (lf 3178789))) (node (node (lf 163831125229612) (lf 1080981569252753494) (lf 163831125229612) (lf 163831125229612)) (node (lf 8560262142083443769540) (lf 9372026965513663807564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153054011731804368) (lf 8560172030501967134728) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3391835) (lf 1071965570347876388) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900803498022609028) (lf 963859940119330832) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134153036562613) (lf 7895918118056491204636) (lf 134153036562613) (lf 134153036562613)) (node (lf 118761551708356) (lf 909815644944941070) (lf 118761551708356) (lf 118761551708356)) (node (lf 69827377979507) (lf 747682210068611086) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 97316511015049) (lf 1134996726899245086) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107357) (lf 7527109346167288709164) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1157562554328760358) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 13153894436) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843104910) (lf 981884785264377910) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 9372062982216054931510) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899561) (lf 639585916293333000) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309867) (lf 1107976778133979174) (lf 3309867) (lf 3309867))) (node (node (lf 11812577420) (lf 1144052856904466556) (lf 11812577420) (lf 11812577420)) (node (lf 981896882577490058) (lf 9150666044325327929434) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 68727597867093) (lf 9224443968341068857352) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178857) (lf 1108016358136594468) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1207006484530167821) (lf 819744752580083736) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1107989974287311014) (lf 7527046288075924013086) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430134471) (lf 13557309514) (lf 14430134471) (lf 14430134471)) (node (lf 139105067032763) (lf 1125977980355772430) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12215107736) (lf 1134999476013858856) (lf 12215107736) (lf 12215107736)) (node (lf 8523341879) (lf 9150503889449974857772) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 115462009528390) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 135251071254566) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 918844286085726280) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9150666026733141884986) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533741) (lf 127552476479496) (lf 8389533741) (lf 8389533741)) (node (lf 3195205) (lf 1107996569343279178) (lf 3195205) (lf 3195205))) (node (node (lf 97318524477583) (lf 6420178585559972954128) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 630578723279699976) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135043461982748884) (lf 108861046964236) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3506545) (lf 1044950573411794982) (lf 3506545) (lf 3506545)))) (node (node (node (lf 6346382602072256233604) (lf 756694358065217564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622761) (lf 9297996775047603634216) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 141300398768196) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 945864782928986126) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102814874558603) (lf 1144008874291871788) (lf 102814874558603) (lf 102814874558603)) (node (lf 516153) (lf 7896026214343152943150) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 141302815146088) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 137452242026566) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999369) (lf 1135019267223158860) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 9371927884122838220872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203907735787) (lf 115457848016904) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244363) (lf 115459861299236) (lf 3244363) (lf 3244363))) (node (node (lf 3288702993) (lf 9150485859658302554128) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 1157555955245629448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204444672215) (lf 1125976880844144652) (lf 140204444672215) (lf 140204444672215)) (node (lf 3219847) (lf 8560199086184591867974) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1188989886728896521) (lf 734173610343907344) (lf 9224471026222716846154) (lf 1188989886728896521)) (node (lf 942133) (lf 7379472332187444281368) (lf 942133) (lf 942133)) (node (lf 119860996235458) (lf 1157559254048997388) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905775554745) (lf 9529753614) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95668115996815) (lf 810737553727979550) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124085) (lf 9372062974519473537064) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 135250735710244) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388959) (lf 1261604) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103364831715468) (lf 963869287243235380) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105505) (lf 9150485879449511854132) (lf 2105505) (lf 2105505)) (node (lf 16443547845) (lf 5239505895649074839560) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 137455463252086) (lf 3326245) (lf 3326245))) (node (node (lf 1417261) (lf 1080983768276009050) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1117010363385823310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1153054011328954544) (lf 8560181037701221892104) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3408225) (lf 115462277513252) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10403029131) (lf 1134996725959720976) (lf 10403029131) (lf 10403029131)) (node (lf 134153036562613) (lf 783712102304301084) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 1071934785297694734) (lf 1761367) (lf 1761367)) (node (lf 68727732068411) (lf 1071941383239876622) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 114908697043081) (lf 878297596123529256) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091061) (lf 9150422824656682041388) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 115461875310660) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 15570108452) (lf 3219847) (lf 3219847))) (node (node (lf 270361) (lf 1144014371850010678) (lf 270361) (lf 270361)) (node (lf 117111478853765) (lf 9298059835337991585850) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789159081) (lf 7453124191697502322696) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309875) (lf 1044942876025094212) (lf 3309875) (lf 3309875))) (node (node (lf 1433647) (lf 6420151563962208682000) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9372063002007264231514) (lf 1679437) (lf 1679437)) (node (lf 13724936103172250681428) (lf 6124958620587021942796) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3178861) (lf 1126035154961088548) (lf 3178861) (lf 3178861)))) (node (node (node (lf 95118293049483) (lf 918823944382414872) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655833) (lf 7527172388865490616350) (lf 3825655833) (lf 3825655833)) (node (lf 16577716439) (lf 2105554) (lf 16577716439) (lf 16577716439)) (node (lf 1144052860663447770) (lf 945847190742679566) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1253401) (lf 819749701120606252) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 1116987273641574444) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 1157555959406379078) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 14094467140) (lf 3211535) (lf 3211535))) (node (node (lf 161631833538599) (lf 963880282359513160) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167279687) (lf 9372062984415078187066) (lf 179226167279687) (lf 179226167279687)) (node (lf 200119438671916) (lf 137448081276936) (lf 200119438671916) (lf 200119438671916)) (node (lf 3162439) (lf 135254024339574) (lf 3162439) (lf 3162439))) (node (node (lf 131404458745999) (lf 7526983229984559317008) (lf 131404458745999) (lf 131404458745999)) (node (lf 114362968260748) (lf 10805641224) (lf 114362968260748) (lf 114362968260748)) (node (lf 1135041811574325428) (lf 134149814779916) (lf 1135041811574325428) (lf 1135041811574325428)) (node (lf 3277173) (lf 9003056034351061729318) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7527046286980775231620) (lf 819744752848519196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622825) (lf 8043681228427855724584) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 14094180506) (lf 16711885015) (lf 16711885015)) (node (lf 140754468896956) (lf 8560199055398266290190) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 120409073901723) (lf 900815593925050414) (lf 120409073901723) (lf 120409073901723)) (node (lf 499745) (lf 8855274920576303972398) (lf 499745) (lf 499745)) (node (lf 1777873) (lf 141303620452468) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 134153975529546) (lf 3375389) (lf 3375389))) (node (node (lf 89464347826477860678565896) (lf 119857706909774) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 9298276015816687157320) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957436268718) (lf 1107960283042971656) (lf 131957436268718) (lf 131957436268718)) (node (lf 3359055) (lf 1107976775717404708) (lf 3359055) (lf 3359055))) (node (node (lf 7583703057) (lf 5829873772398985314328) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1157503178955145228) (lf 5436465225) (lf 5436465225)) (node (lf 139654621749462) (lf 8781397853597086302220) (lf 139654621749462) (lf 139654621749462)) (node (lf 3375485) (lf 1044950575559278662) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p39741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a8b9c457083945c6073870102291f863fb87e0a2df1aec35b84610bfd45b635d86b90a2217628b5c5430319458e02d800aa2c325041ba9160a2b71af435c86b722b6458c5e251698082002a54dc52b15354576550852522b9459e66583c719e52a0e2938a82a2cb13d430c87eb0f41458e2ac8af2a2b71af435b915aa2c30dbc66d515f8d7a1aec2a586b7178628b454d8b7d0a56457600e8bf4a2b715542ad8aeea2b31af435d85050a020e642a151578df6038a8a0c391069d417619a914102a5412e35e86bb030a15125f5c6cf0de12b6e5148ada972f00340054b39a0be142a59bc50b050a417259ac6bb0d721762596d12f02351d0e01f811a846708cc3a186f495b71adc35e8b970d722e6c2ab8ada965709148714b1b8a16412c1d44ab3866229068a081508e031c0440186f48fa71b2c3e94a29863a0c4c0da49f18d7a1aec2a280330a8525065f58be706da2fd23b6c7ef0e5f1f543b646c7801e064a19dc6cf0e5d018e0318b1b18d1018e35b86bd166a1ae459c86bb166e0cec59585250aaa2cb42ab8ab30b5a11d449f89410a020c7c18c9157009601bc03a806313e22904363826d1451455e35b86bd166a1ae459c85571566452e18e8313037128a65148a7501dd0d461a890ff0a3e342a19dc6b70d7a2cd435c8b390676452a8a9c51b08790cee35b86bd166a1ae459c893f128214142ab8ab306760f6c1f1804100e6002a363c6b90d6e2ce415884c702821aec59b86ad0c321fa4363870102250cee35c86b716720cec35e8b350aae2acc49f8941063a0c4c8a981b8a2ab011c00546c9815e1bac36486f701c9454e031800aa2a30d7c8a7c333229b41dc3af514b8aaa2cb28a4c7e91003200c4004b1b8d721adc35d8b3716720c6418985ad0b722c6a8a3d04f0335451619a875d0e3e05528a1d0cd02b9450638e875b8f361d6a37ec6cf0df944fe1468d1aa27b16e4634513b86621d56285875522731fd43d54b1b84722c6a89bcce507d6345a89ac043021144ce0938102a2631aec35b85fea25f00fc00547218a0a1404008800d07411b4e00f87210fea1b4a85fc6b90d6e197c2548c4e8e571cac85f835ea25b115c1b3512b8086002a894c2e301f604da893c7eb0e950d9e1928366a24b442c08a5123861613ec09b40f781ee002a890c03f00f51e163c284f4885713d43c2842aa23b13d488e8690a23f13d4873911da2061e72406c80d101e1ffa88dc145056e0b7c1905119883a12ba81dc315060a40ea88bc2010371303e24184388b3f1af4209859e981b30346078320a09b1af42cf4b038a1641340cc4a618b0e15ca52eca610112021c52e4a6194c20214581511586460d42882d1050601444e0a5818aa2230c94005510f8aa61462886c6cf0f511fae36487eaa21713d438088030f3d43de87b810ca213051403a811c8f0b1e7c40187848f4b1b343d284f4a20f0c0487391058e92440e407880c8e87200c3a151019916322419050ff8a3a0d4287ecc0b18120c82651cca3194a0c8287dc2bb046d43e615d8209064143de38383010d9a1d3a87ac2df052543ce1d49089a112066a3fec79b0ff9429e28590a702b543c68228774a1df024439286e18fc61b8234ac6af09aa1a52876c6970c0943ae2a6851887a30e941e84363864a0d8a874c6af09b21a52873c6af0d2943964018700a1c71ad42c690e186021f4c3ea874ca1bf1f8c3fc50dd89ea1e54407879c8f17203c3c550db8f9a1dfe407877e8f7f1fd43df50d9a1120eaa86bc6bd0d721adc5d68569174d29d6282800b001e00341f14a73863a0c4c00881bc94df1af435d8a7514de149453950d5a1720d723b3c79b0ecd41763d786c18d824172869c1bf033943460e4819ca19f056c0a990cda13e1c8239cc03d21451b163628738a1971ce419886c50eb943261d690c7a1120672862d07f06b9430e362872aa1831cac1b090bf8d8a1da236fc7f70dbd42f61f6908ca1771af435d85430a8a0da40b5835d02b642e63b3879b0e5142de1b4836d06e6332c5fc800f069d4236846850a8eef1f8c3bb471f8d8a1c7a85ac31306160a4c33050b3864e00441eb8352a16306ac857c155215b427c39850ab83960662854c50b214f1c8c3fb87aca14b34541f58ce2a1470044005506d8d761adc83650a18862175a84fc7f50e2d427635d86b921370c641899099846a176236cc7f50db1425e36183aaa097412c3bb473d8f8e1cf284ac03d0139424e2f88b16a12317ac5d5508f8b5e2e9a846c7b320df421c1d64aab8d7a1ae48378aaaa11741e419850898e6e421e3cd8778a10b0f1c1d546c38ef2142c36187b2a1070fac1d6908186c241fe3b08774a0fb0f1c83dc3ab066a41e63b990778fea1d5283ac6bb0d6e11542ff5073807a41c6058809ca0df1af435c85590ab62c52836c4590bfd2aae555855515511afe39986bf0e46056a833c00d0a2a144c833506b8356326a834c00d20cf00f40055065878e0cd2831c1ab02a94186285836120bf1eb43b0c7f70ec1417639a819aa0b7142c826819ca0b31f8c39a5057a092067282ac6c120a71ebc28550518d7e1c8c0af5041a082413e285904d8e6a412e3f187aea093057c823c733208b1fdc39150438b4a33fa820c1cb033940fe0e5815ea07b072c6844cad839632b281dc14b03c140e620381fd0a52163281bc1610319) (ReplayFast.packedGroup 6 0x2dc45db852b151d15d63f187c50ae92c265d58b090ad22e92597cb2f0bd22e7a8c6c4370bad462e674916121912e060df85808c8f1af435d86b90c8d2a7e3b3836095071aec35b811315062a7c2948b809697049c06e4b4793f21af435b8b470ad22d2a8c4c113047e2c462aa8ada8f631ec42854a8b8062026a544d0a902b929f65448a8b0a4a29f254fc6bb0d6e2a0c54f4af98d0615d257bc6bb0d6e2be458885e90bce2bda588c6b70d762be403185eb1621461e09380a08f871fdc3e150c1a182057a8c2cd191a0a295466547b58f6a142a642c7ad0a15191e5e08a990a562dea322c6470c8208fa31fc6450c7e08fa5aac55516a931de1e38c76968b2d642ac8b4495532c1c2ab8b0a954f2aa42b38aa6959f1adc571850507460f7c35e8acf15ba2a9c2b4916c961b0c74041830b03ce0c4c14b8b0d190a2bec0e88c82990b0fcc6414b0d8d721adc64181d107e62c34585863b1909460e31c8ac0a2f7155c5a2517386da0cc28b8c1af183945b61e68c1ca1b343640ce4ae7956e191c5694abb957618ec573515f879a308a4fcc56d0ad6044a4f7c9ef13f2022c4ef515d97222e3c2ab8ad2a0bf142c82f835ca2b72b6c35e86b9170a455e2b38acf0aae2e1a8a5cb67158a155c5b149f594ba27d28a0c01903ee0134364513d8ba21462893c20b0191424e2b983a9210e1f22587c4e10d552be657c9093161d448e124828d02be411c0cb439d882e084c065439b873613fc1ce50fd858a19f2850c00d023131a620685088b1b1ad42c64c51882a032208fc145023d2f1e10581b89777003c28e9140976713e41ef4b9b8a7614f401c4b8389ea45ec092479988de0cb41bc42a3827a0a8c0884715824612543cc871496b711b40714b2d827a0ab402681148ddb13d437680e2965301041db4b198e5605724dbc3df06991dc635e86bb06fe2d6a0bfc26b02fd1bc637887530ee108fe4db86b90d6e0c641898c69047e31441188b2895e713045dd4aa18fae1bbe3d386ee945f07fc20580aa8df71fc43d386fb01cb04fc07249b7936e42724fec72100150f4625b83d0936f1ae435b89b714522bca4dbc6b70d7227f42ea8b290a362c64517851f136a26dc18f831315422cb45c14aa18d721adc35d8bc70a0a140418e831903260e845508a8317652e0e58c851b145e067c28f850517360f6c02080770d721adc35d8bc7022642845c1852518c5428628d86b90d6e1aec5e38113006227f455085d50a4e2ca45d9c14d19312e6e35c86b7022615645cd4b198a3e452c58c8a2c945f1ae435b86bb178e044c18e83190e4246140068b83145e064c8ae49fd8d721aec28d851f0d6e2f1c08985050a0228a457989fd072e2e0c2928bac93fb27f435c86b7136e45ca4fec51b0a3e1ae435b86bb178e044c2828501086e2ecc63185250a4e2e0c5508397074200cc0188015145e27f40ff811308161ae435b86bb178e09b4238804900961b2265ac51b0a312eb60d58c988093452c0248325175a28b2602c45701b12eb658c86bb0d720c641898b3500160d1411a85da966b0c64189823522d92c9e192800f07020d3a58cc50507c5295628f8b3494a704fc136847901c6460c30c4a3d90121c1e3d3870680930c7418981b900911b3e367871487670a346424049809201142828a5280932c9c18e830b2296012451683b31786079c189831f023a044c35c86b7163229542ab8a3c96330c7c282831d0192044c35c86b7180a155c4fe8b19175a01340448bfe980b044c35b8ae3155a15ac6414a7982261aec35b8b5f0a4e29e25e2c51f0a312f0e35e86b70af52bbe63e83cd180906f615884c70cea452430a411382261af435b831d06320c4c18581bd15de2f0c0d590fc97871adc35e811306260c740de81af15dd2c9e282831d0626011c0dc8a5387be28b68ad8ada935f099c09e847901c5044e35c86b70d7a2f1435d8bc30096044c516813f08f209b4529831f0626046c35b86bd164e26b44d7912e977704fc8b84bb58d761adc3004b358d761ae485046f78fda1bda593c31d06320c4c0068b27176a064c28d823516692c9e35c86b70d7a2f1435d8bc306320c4c5934bb5801a044c35e86bb22be1c8428d854494a7294c2638a9b0e02038a3a5c74b06012c9e11f913d164d2d6e28e854294d3449c18047438d7a1adc2c046c9827e1b22385c6f70fda1baa366c13f0fe21b348ab4113a30a012c35e86b7135a26bc18f800b007a00fc02087432246294c53491871776018c0698bb509ae044a368c1d11969044e35c86b70d7a2f1415884c7027a1ab4189830b02261bfc38386d10d9a1c2c40481230cea0b3c31a829716b52eee35c86b70d7a2f1415884c7027a1ab427d82d502261bfc38386d10d9a1c2c40481230cea134431a84b317751d164078744a30f1adc35e86b9178a1aec5e18319062616b42dc8239164d4616280831f063200340774743863e0c4c3a140e784da185407391838fe246063d386fa99534604654836d207b40f46584ca99952072c66f5181998e072c653517f808a002a8b0ccdb19d20fac6844b7d84aa180254dc2b1022925068b0894119760dcc6624a838d7a1adc541852515352a0e35e86b715062df28bec31d0632064a8bdd1770f391bb637b87ed0f411b2e36586ec8f331b3c3cc51798f9a45de407870aa2eb13d43ce86d10e16)) (q (ReplayFast.packedGroup 6 0x481e0e48198a40b0dcc1af47ad8336158c14287aca4070d941b491a4a40309040b58166a3ff0dd46b251fd8c12170a8fdc147028603628fcc29123e542061f69081075147de0938098a3eb1f4c2c64291851e0a428f9c54d0cce199434e8677064147c61e68b1aa3df1044065429185220c828f6c2c5023d47ae3f488010ce947a60528054a3cf06ac8ed51e58456177287cc1ab21f1478e1b7835ea3c305a412091df8bea1a042c151dd86d20d928edc17502a147660d591d7a0a641640cc81bf238e427c0b291d582d60542851c03f2145474e0ee8164a3a30d941b48330a39f0b0c33f51cd82d2059c0df816b033246c68568150a28307748c351298e3a1cdc87c5127878e422e84583a8a21b1d643db8562a2131b1487cc151033205ac0df8164a1ef00fc008832300152f161918bc48b17162c0d2856096b71e9440a4af3a30e44d40df828503392a6e30485bf0aaa14b2529c359136f0ea41b483bf069d203e192912e90070f341d447f7887e0d9a3fac3ed06c11fb601780ca8e2b04ec38a47e3827a44923efc13d21ed1f6e20491408fab0c8c4db41bd8d6206f2073c6b301cd1f1e2398af286a30c8c1a847c1808e46c23d3c6b314a51e6620287988f3704fc5ad4791827a2a6a3a9c27721f1186635986188c2f1acc30b46138d66184a308c6b30c21044609e8110821b04f4086410f827a043a08ac13d02291a4635786908d271abc349468d8d5e1a32347c6af0d1d029e0a080a68153050405446158d661852057c141015d02ae0a080aa81c304fc07040e3827e038a33ac6b10ce91c263a987088edf1e9c3c847478f4e1dba389c7a70e251d063a387408dbb1d1c36e46db8f361b6a36bc79b0dad1e0e3ea87828e771f5439d478d8fda1e323c3c7ed0f0d1dae3f6876a8f2f200c3cb4795901e1e523dcc7c70fbd1ede3f187c08f671fdc3dc46d58fee1b523d4c7f50fb51e8e3fa87b68a171ecc28544f58f5213d23d0c7a309e91e7e3d084f48f3b1e7c27a474f8f3a13d2180c74f06011d363a683008e730c8c39c412182760482091c13b024502b60a080ac824b04ec09250a1828a4282587c6b7161d43f635c90fca1ff05248934c5182923142594c327165128be0a08a2e854712ec15150d7828644a2838c32321fd40e64fc90d6819b052406640c78292031a062c1490189032e0a480ca8237051408d434f86460d3a064c149019104660a28118823b051408e43b9864e0ee22cec6bd0b39166e35e859a8b331af42cc45978d7a165a1a6c32306990d4e1918352883b0ca420e50118d6a40e21a5c32306950d961928364883f0ca420f43b5864e0ed21dec327077903be0a380ee82cb052c0b243b7864e0eda1ddc327077519fe35c867e8c671aec31941678296059a0b4c14b02d1058e0a581628d571adc35546318d7618c2317c6bb0c5d18b635d862c8c571aec3154137828604da354c6b70d511a9e35b86a68d4b1adc352467d8d7219f233dc6b90cf519e635c8678873b05241ce4bbb86462eea7cfc2c122111cb63f6872c8f5b19a43324751860213d488687508ef31c8c7cf901103561de48e647498e920c023bcc21d23391cd618087530ea11c8e12487170e6a142c3d687f70e464734793877902bd1ebe093809a8ef30a1428587b30f361de43d687f70e46072472687af092244d23d7c1c91c9a010c0df83ab079a37bc0ae817320e235da3d5c03d016201ea39acfa90e2f06ac28587af0f561f8c3fa87350e2e066c10e8154a39b092428587ad0f5e1fdc3f187230e6a05740af819b21a205cc0b881bf1c9a35dc7938043035e049c6f780b10131461e0219186a05b16a42d5902c83d3072c73041e583ca0c1c0f451a5878e0cc28acd04b22b12bde28d91a480c7018c4fc8af6a3971d8438c51c9a27205428e3c7ab0a15418636183ad092241842104b2f872e003c1cf47fd8cbe1244846406380c61aec35b8b2e8c9b19343fe8778a0c310fc83051c5892210861948420a38745341af51c1804a026283fd07f075946fe0b88ca2a37b0db48ddd14f06b946e620d85d6a26b049c89a51b7801a44ba8d0c6b90d6e46828dac36d065d43be35d86b70c0217fc120843f21811b963a386e4a12343bc0af46e38f361b8a598c6bd0d761414280854b0a8a147453a839880c71aec35b8b312122018a598c5e70be22cc25b9c6bb0d722dfc31c8b72863f0c7c282831d0196003406451b38b0e337a540c52715012dae30485f28f1f1e0c3ea878e94fb1af453e8b6b0a56149c5b44b6b8d7a1aec5d2852916d546c625383bca34f1ae435b84a50cbd1fee3e387fa974312ac6274b2f965e2e8253ec6bd0d7629f28d0c4ab0cbd29fe35d8a7e9523469c8d08cde951f413c8684a7f951e2a442928a7e95531af435c8aa8a35f175c68946d183921b428d6c36123571d8439951a98356066a8d3c3f307ea334a8d2c66b19c1468e1e39096a3430fb4677519f8052036a8cec1552273142c89c8716a3371c6c0a85199863a0c640c64a958d761adc0898bbf0a4e2a525a8c6bd0d72044c5dc863b16a1465e1b085730f8a1d8a8cac5b71519464e2d1866b0a16192c86f87aea32343540af518f806e25022bac5750ec51f163f187c4a0ab1fd438b81508ff3169c34187f897571d5419a4b9f99e61a0c51647f98c9a41543fc4b7182e62fea547c6bd0d76) (q (ReplayFast.packedGroup 6 0xf1c0e5850b0ece3f0479883eb084210fc90d41e9870e02041b090530eee1edc3e2850b0ece471c84f81ab20b206640cd828523ae06ac91783cd077e072c0f484470adf0fac1d6849b8922108421f9232888f37e40088fd083d306ac91783cd077e07440e581bf24b2111c0f485870abe19a424d83eb075a15bc2488b388937396c8398df883d33f346fe81e907d61ce42889269069d111e0d5925924620fac1d68491083e1084218843f1fbe294c8f3833d24c10d861c3808120a61ddc0d587b720b2066491783cd03a2072c0df91c7213e0d843fb923c86c3489c0d5836123ce374c71090731a990d866588caf06c210c47ef43878102414c3bb81ab0f6e41640cc922f078e072c1c391d71f850e1e04090530eee06ac82c819903a2072c0cd838723b20a1472f8fcb07d60eb424891351e650e1e04090530eee06ac3db9059033248bc1e383cd077e07440e591c7213e475c72f92531bf6362439c8511164d07161c881c48103020485f8ec086c341c422340818102126c6bb90bf070e142c1b084230eb6419475b43618a9a32143f0850b0ece414c3bb841f083a124421f83ab23c20f1c0ee8f8306c2391a2e8c00d01910e1e040849b1aee052c85f90530a1641643bb87b70ece1eb475c8dd106c21ce470f4081893635dc85f90530a161ddc3ad83870ba24694604842320ca0202604c41f250e124484245d1893635dc0a583290a9a14641c38521190a1f84829905923be174493a866508420a1421f819d037e47821c3c49b1aee052c194854d0a32414c82c87770f6e1eb485f8387067a0d921c3d0710a9a107c24883ab077e2f0c1b284470682495c6044081a34a15340a592111912322c22b836308420e1c92e407d8102000403e52879912322c223c41f083a111c92e4b0f8cca19841758b0ea50b199c32f9283857219fa940c00d007549fe0b091cca4f70afc33f527588360d9a936c2750c5d496e9408078a3bf115c20e51a587060d9285fd1d9093535de24d91d91f5642fc7c390530a16486482c87770f6e1d6c3d68def24063e4c1f68e4d03ba41cc6bb836f234942fe191905320b21ddc3db87ad1bde004485f47798a3a1de285fc14b225e3c9a6bec3ed0ef12bce360871a936f0e041b24779936e0d7238bc3c724e9126e38b90530eee126c1e383ab0922142c3ad92748e2f126c93687171f2648641f68e4d20a61ddc1e383ab092241645798f26893749ec38b877909363e2c124854d190a477c21f842109523c8a24dc49b0e2e3b0224dd27b0e2e126c93f4a9b877e0eaa24dd05320b21ddc3db87ad1ba209242a6850b0ece414c3bb849b190a4a0c75f8011217e471c3d487b3208a057c0ae91df037e05cc21f841d0842108c216843109220eac1d683bf06ae495c2bf8a9b24ba496c6be52838022153428e834f077e0eac2488421087e09248efd04523be057a24dc0110a9a42fc194836906be10fc20e8421085a0cdc19e849b24ae14642848007082610542bf807b00f20804940c2c1036949fe93687171d7149f606884208ef3414c3db877720b21c5c7d58f870f5a1de46f747ad8a9a1eb23bcc71724f649b47c9927d00223eac8298777190a0e8c3bc83690a9a411428e834f077e09241d4815f06ae477e0df91dea4fb142c3b3835d07da393464290450492057c0df91871e4d49ee38b8eb4a4f30f1c829850b0eee1d6c93bc3ab092249d2937c43f06bd49a61b4926906b149b6937926ca4eb107c939c423066949be1e391d0a4db49b438b926ea4e310c488a526fa25a49ba38ac4d10e2949be1e18f86a4db1c5c8968f76a3a3142c3ad91d0a4d712a420f51c588ae0d8a1b0c3ed217a47141b04fdfa4263f7a934c3ad238b10fc8e252678a8e150c13f862e9e6312a479852658f7e471a7e8c51d06a610c47e852638cce199420f84310cfe0c0c35584e50841498669a8d2100221ce4288834ea4bf05c4697525d8936142292dc4170b2600e401b827d03194966008800f02a237f40ba8d24a4af0c6c1888145029206d4040525588fa1072929cfc31bf614741bf8fd780220d3a6c4cfd723ce3622928c51f069d493e218841ca49b02cc03b524b8a160fb454f5249822e0402923c3eb16354916207859aa47b414c64290590eee1edc3f08199033606fc1428169048217d4340856d0ad248f41d652438ece0d7a920c00f225548fe2a68bc4a47b124433186690abd48ee2c38530a417482c08152398dc61cda91bc20503c515c62c38c850a16414c3e1908720b21edc2b883ab033a15743408491050a19a43314177990a414c3d987c320b21edc0bb52358d8a0662838c37d06c92ce634086628e4705bc0a843c3a44e1c8a1bccb392465073e0e88198838b003c83841778b0e07140e781a5035a0f2c0bb41cf839e1a2c2b841c58b0e066c0cc855f0ac20b340e284c3054a05de1e187510f421834397852d0a5e05dc1bc523387d60d82918cfcd23ce3612917c3a90ad61582916c713060148ae24883aca3bf1f848ef52298fd62042913c37f06c94896124815ea44707240af52218f061e8290fc37f06c5487659c835ea43748641b08fc09fa3484c7e85219878e2c6a90bc7552349485623f862ea42708c40aa52118646147428c5079a0f20ea2907c257241b09cc06c520b828a1422904d053039241640cc47ad835e0f343d684910755) (ReplayFast.packedGroup 6 0x2ddc31d863916be18d4189830b052a18d435d850509f62d0c5a983db14aa12b25bbc6350a0a13ec189830b15b60f6c5af8a55052a12b45bb4b5fa5a6344a5aec6350d761adc189830b0c7e18dc14a8b5e8b7f2ec4292863506d2148c35d86b90a0a13ec96392cf0b0e15645cc83db15fe16fc2568bbd0c7a1ed48298cf90d8a1ddc86945bf8846141435c86bb17320f6c1958a5516ba2efc3da91c720a61ea436287770b7e344c869c6bd0d6e0eac32290d30b012d7631a86bb0d721adc189830b16ba17fa363c6c7069d4b4e3da86c525a31af435b8b8197020662967c6b90d7643765148af09763149431a83690a461aec35c850506260c2c86e9257197a0f6c1b192cf17320cb45d88b5da30a2ef4322829516b94b3e35d85570aaa28a456b50dda59e4b4429283690a464b1c3d887b915fe108c2df8a928d8f0c7418c86c695ff437457f52d18b462a4a967c66b1525430612490c0a59b0a340ce50c7a18e0ea2965c6cb0e214b260b8815aa58f0da435d86b90c8e14a42928a9ca58b063401c52c38b42343c83a8cf6a58333cc67892bd8b42142a597c5050a022cba8c2c4fb219b106c256504f82e2054454ad0cd02b505de0bb83a89527339c52a8cf094ef18246784a7194e229da53cc6bd0d6e0c74185851502964af253bca790c8a2a52538c6bd0d761ae453886450c722d645ae852714ed29c635c8b5116a6149c549863b14e12d4e35d86b9177a18ec5a94bbf8b4646125bbc6bb0d6e2efc3228b5e96eb413c0cb4b418c8a1ae435b8b4096771ae435b8b3b16ee18ec5ba4b41968218e459f51858b4e461295fcd0906da337a95ec57b03c54aee35d86b7257349bc2ff4ba18d721adc5d052b786da417a95ac23123394ace21e841ca55f4abc68c52b18ece0d72957d07519fd2e865d0865ea55b332c955d07519812dae2d08b6aa5531404953c41b08694a960e9815aa54716948e352a1a536346a94fc8d311b215a445e529d9222159c485529b8b422c4a94cd06718954a5e0e5815aa52b16a45895293a0b21ddc0ce89f9075946c68d8819a9603054438e8b010e350c7e1928505063a032418f912ea52320043ce528f8eaa0cca837d06f0e6d2c4e68e90751a0d2c2658986bd0d761adc5844b158ace2c52580d08720b20eb4322819a95ff141418e83190d8e1f5257dcafb0d7a1adc57f8b00a51b07446224aff8ace2bfa945cc710d0631b2944cd110d06343a943d14302a1027e06a809ea4ef0fac862d0c5075149d61f983eb186930b60e881cb185949a619192638296428a556c6bd0d6e2ab2930c1cb160549663e98812962f18dc31c908c962727e435e86bb0d6e2c4c2b38b16a4af33a4669836d1979494e82c85af20a548f635c86b70e6e421c91ac3ab2463124432f522f99ca33341b68d108c871ddc31b90528c7b18f4321823ea44b10fc921521f8d721adc19887590eb61ddc28583ab0b46124432f8d16955b47245538aaca4370c7418c83130616306c609836d181947264fc86bd0d6e2b742b48ae297eb1e0c4094be3835247225f0c0b102ca2f8c5f08c8702e632625f1d21b17ea05c45f1521b82de05d465851e18b72344a4fec03d13f9477e103859aa3af0bb409b5105806609f407750dd8022445286dc58724ca1582618cc2f18621422297c6090a5d42fe1b485469f83414c82c87770f8a3f02842c2e71fbf09cc12b4fd18142026c7e5c20501993f0e1f583a89f831de40cc4f87811202b27c1c1af228d3dde124815c9e630b8c1494e4d887e37ee211841c9bf310fc6c4c4a9084135de1498666995f0acc1494c95878e49da649c329225d3226194912a983306bc0cc4c179832305c1904c7f990231fc1904c0987f2436c2c64b398ba619922e0c6090b811fde207904c8f97414c28587770ece35f23d6c0d70902118a38bd0dd09291a261f683a88c170dbc6b445f3a20a1a4a2b7c57f042602721c3c77320ee41920f4c73907bd01560d7805482ef48d43bd40818be60204285875b20a61ddc1c3817703d215bc1d483ab07d6124438b8f828adf02042f9850b0ece414c3bb838702ee07a41e3856f1f0517ce04090530f8a1ddc82c838703d217cc0a5860b033206bc3448779875215642b9468987d60fcc344460b8be6052c04090530f6e1ddc1c381e903a2182c1d4922f07d606bc344460b879a02040e885f30296142c3b390530eee0e1c0bb81e90c151a2672487391bd5182e30587390ade37aa305c56f1c9117ce0408c85208a414c3e2877720b20e1c0bb81e90aca17842f98199033a06bc142860b07520eac1f583f3092239246f587390a2a498a305c5590ae60fac9128f728be70204285876720a61ddc1c3817703d2072c2b78f72870f44b40bbc1e9010205dc1c38f92888f06641e1c6c50f950e1e1f592191f0e414c28587770f8a1d9c1d483cd1bde00443bc8fa90b0e15cc0e581d11eee39341b0c14b0e7105de0f4850b0eb60d840408c850f66414c3e281e906aa324c64a832b070e489c7d485870ae215cc1f7836502ee0da4305852c870f0cac0408c850fc21ecc829877703d20e1c7bb8355192632540df816502d205ac12083c3087e17cc2fa856d0d120ea49138fa90c1605da1e1d21f06c63ea41b4923a870f07a4285875b07860d869018f8683d302041c381e923b244b4829877703561edc82c8199245e)))) (q (q (ReplayFast.packedGroup 6 0x477417b83690a46141467a922f19ca299c1b98bfb001e0d3c1ef800f0d7a1adc2ae90531636416489b8581178606fc28a8d07033a324c1d9455d8b4a1572533ccf5077e19bc7eb915e94cb052c28c4a638a9a3452368c6d11881294635e86b7149f15342bd4a4d877e2c9c33749ab863a0c64189830b0356328a11cd1dd047118360d581af18150dc6189803d0086047211cc6bb0d72426c30686b70d7208e424883710cbe153435d86010cc60a1429183690a0226ac82182550f6a1b145268439149d2936654819c93f706fc946907307bd26ae83683708d8f0744583468b8e723102342c6bd0d722e9c2d78b1a8c1b0dc429185250a561a1417b83690d761adc2828cf5245e3394191837317f6003c1a783bf07be14642ff843f21024a621b8c2f70a460dc49178d1d0c12157668d83cb94aa341a1b8c6b90472124435b8663050a149408986bb0cbe144c2a683cb0c1217a42f1837119c2176411587b50e8208a21b8c5130a9a0f2c1b983710a4a044c2f185e70c1a1ae411c84910d6e198c14284750a461ed464291c70a161b143b087bf210e1574040858b86d2495c5a98bec8abb044c26786ad0a0a0efc1ef86c7179633bc2ae858b0ac21a2c25c82af0ea11b1e3fa83a9033a0fac0df8c4120e62fda1e5c525022608e4267847505ee1af435c86ad17a633cc6718d15214a0dc485b8ba7077e12e484987a505b6205434842398a461494295868502260bdc28283cb0bc6477411c8d1d19e6338c1b6837319962fe41918519216e15341df83df1a2a429484981bf03a241cc6244239a3ba148c292852b0d0a0bdc1b486bb0d6e14142ff843f047226ac9178ce5149e461453f86c7077e0f7c8408739189526ae83683cb0d6e1aec2ff860123ba148c292852b0d0a0da435c85012086095406980d50bae16fc4d589fb064610da4fdc501063a0c2c28c854d0cba078c8c389fb21ee10da4fdc505063a0c4c1ef80c913f60004525c11f020127ee1b4834f231d26ae291919914fd16fe35c86b709f60c4c2df42398d6e1aec2ff836924ae293c67386bd0d72295420d823919e216e45dc46858d7a0c7418c814b031a234a323c1ab194116fe25790f50cc50f2e292811308ea0da429186bd0d721ab4282850109f60c7418c8313061616fc32391c70a161efc843855d0abe0efc20286c714c606940d78685078e0f2c60683ad09b213d45f58365128232ec00a90bd015e30c405889fa8d0b148c1b48647077e1b1c35e86b91772495c65e832d175e0d8c20d8ce68b7f14ac29283690a4616fc1df855b149a19c43da871f02a23242338c3c70f6a142c362908703320eb496889f9198d19be67a83c7199916fe84b852506d214142df83db149e2a4c35d86b70b5a18242dc8cf30bfe339c11cc6bd06320c4c20d8239164916fe295852506d2148c35e86bb0d722e3c54286c724ae0d8c67390750836175c53b8cf285ef1aec35c86350b7e044c4d5863b0c7218dc33786710cd60bdc3428a4b14a2425c2eb8cf094a31af428283db238e41dc5c781130d761adc21191850bfe2e342f383351995292e5258a55212e339a527c505222a0d2c00883de9497425c678468582261af435d850509f62edc5ab8b93096603e407f83df149e299402582dd09ba045457f86fe85ef26ac2df81130c7618d435e86bb05ee2d0c5ab42f78a460da42df83bf1356156c2958a4d02260bdc26c868502262c5c65e46858a460da42df83bf1356156c2958a4d02260bdc34291670cd61aec35c8501078e495c678907523190bde29183690b7e0efc4d5855b0a5629345288a6308ea101433786ad0f3a0bdc8728a4a94c72f241e38bca94a331dc63e4a4d8d7a0d3c53986c714d9292e31a83690b7e044c4d586390cde19c42958a4d0cd6148c35d86b914960f1c92b8cf10bae46141b14a4b82261af435d86b90d6e32f466483cd0bae04548c285ff1496179c8b34a4d877e148c35e8a7f149a1b1c08a83cf079a32f217bc9ab0cde11d435684050e9e45dc3d2866b0b7e044c31c863b05ee26ac2df81130c721af452880f301f2298c16e812294a314ac1df89ab0cd616fc08986390c7618d41b485230d7a1aec35c8a6f16a21b1c8b385e7169e46142eb8b4d065a332217bc7f1102a044c31a86bd09f6178430a82f704ce439c2b28a51095a03e4194894f221d294635e8319062608d459249ab8b7e044c31a86bd0d761ae435684fb178211d44d584ad177218f432284cf1902471c5ac87bf0aba157c20284b716be29440798b3314cd2d7e09e82ad00a64492599c13b05ba45d257fd177024526ae35c86bd0b7e26ac4d485190a460da43238aff0c6a141418e83130616154c5af8b59052e2ddc8be8b5d03720f7c5768b3317292dde1b491c496bf1ae435e85bf135626a428c86350aa6148c1b4864715fe13ec31f8645238e2ee43df84b30aba157c8e283690c8e148c18e831903262cce35e86b913522d745998c89001e495c1e6921a96671ae435d86bd1782044c282831d06161d0c06481e113f605840288b330bd230825aec00d19252bfe35c86bd135626a431a83690d761adc282850109f641d42ff851916862d6431f8645238e2ee43df91850aba2bfc5d7832d24ae250465d83cd217a486c8338c3096870c4c18582948b7f2d0c2df4b53801e0d3a5a1c5250b0e155c335855516ba) (ReplayFast.packedGroup 6 0x1ae48e48adf0332416482985af15c127ee18e830b03ce27ec0e88aa893f70c7418581e7062606d455646738d761ae433991ae8dd3156c81c46c7863a0c4c0dc8acf155206bc0e88c1c8d0b0c7418981b907e645c44f38089154919ce35e86b90b42162c2c383f3211e2c222c5cd1520ea33e22b8d075087114b60f485230d7a1adc2c58a550a5a0d842b886850b0215ec0df854d0ce60efc36386e918960fb41ae876320b226ac0cc46e98b461ba41f6905e8dd34b4c0d58c2a8ce71adc35e857b0a9a16040df86e913ee19cc62549f787da4312374c6b70d7a15ec2a68581037e1aec0ee8673196e1ba42d08d1d2262180421f824120ce2dc458c46e9863a0c64189830b237e429a363c03d00221414280831d06260d3c562839e8d0b0d8429686bd0d6e15ec2a68ce50b464b4c0d58c8c8ae30d84296858b0a0a0f7c35e86b70b0215ec0df854d0ae2457c2d1860d25a515c62b88c230ce7168c829909720b219140ce4571863a0c4c0dc86bb0ae206bc56b860fa4a606622b8c31d062606e435c860d15b10d86296858b03d214141b083df06b30d644fd83cd18250d6618e831303720d641f5844722b50d6618e831303721aec35c86ad183a45b45e78359035e2b6c1f283e915b2183c56b43618a0a14b452a858b03d2148c35e86bb0d721404025801106c20e7c1a783bf0ae229dc5e7835907ca0fb41f486850d8e2dfc2ab8673159201d40378a4313ee28bc37490e50f211b1e29185050a020e7c008834f077e0d641f68c410d72182468a86c712ce1ce2363c6bb0d6e16bc642876125711a1635e86bb0d721ab40898b7b16f2183e33586730c12183c5ad868c8ae31af435d86b92366337c5bd8b790ae22da21b0c6bd063a0c2c3428a532366337c1b08c3503ce0fcc3634361863a0c2c1b04a5380220c74185844714c61ae418e831314a615642aa81b515c1294e35e86bb0d721adc5d28ba70c1216bc68a9053190a1ddc3b085ff087e294a223c6bd0d72111a4fdc6bd0d761ae48d98cdf17262e545c285718cd616bc4fc8571226d1a1618e830b13f646cc66f868507e630d41b0d07306c2078a342c6bd0d761a124fdc31d061627ec1ac8a6387da310483981e302961a2a1acc6bb0d6e2c6c1d485a10eea34543b085ff087e0d624fdc6bd0d76161c1f586858d0a2e92296c58b0a5a148c35e85050a023384539839f14fe298c689858707d62e144fd909294ff148c282850114e60e7c597858b0a5a338452a86bd0d720efc1e68c1f14fe344c223c58707d62e9c2ad8a4f088e298253fcce114fe414c64290590eee1d846be8c45007a02c403d819f25a12b160588a93836a01ea53fc6bd0d6e15ec2a685ab1a3529ce2968a550b1607a453f8a63077e0f341a78011183d298e6708a7314c529fe67086bd1a2629de2c383eb16d129ce35e86b70b0215ec0df854d1a3618fc31e90d894c71af435b9053163641643bb83eb1a26434c2bd854d1a3529562c5852d03d2148c35d85050a020f6c1cb8a55087e298c66483c715b62d942f391311a31298e28283db0a02148c1cb86bb0d6e298c53b86710b4217fc8b346718d721adc829867120b212440cd82850c8a198c3374a5583d214141ed85010a460e5c296858b14aa298c1e38cbb14ee16945394a778d7a1ae453b4a73990a19c43b083a506b1298e18e83130bd9295628085050a460e5c18e831319920f1c2f6ca6314e514b60f485230d7a1ae428285010a5a17b452a83db072e298c53bc5590ab62dea531c6bd0d722d8c2ab8b668bdb14b42dfc1ab192d14b629692d30a5a31948299059149e0662296c6bb0b1607a429186b70a0a14042f68397165e0c8c52a8b350a3216ac1e5854d19f2161c0898a4f03321ccc39887b30f861efc2968a610ac2178c1f590a5079a17fc2df8c12949f0c7418981b5239117b60f486bd063a0c4c2f681b5158d17b60f486b9149e0c7418985870bda06d456545ed8bda0c7418986370aaa298c539c1b51589298e35d86b90bae1adc28283df07b60d141918b350a3216fc2ff8a631a3916fe52a83230a0213ec23183cb176a44bc2df45ed8d7a1aec35c85050a0213ec2f085ed0bc62dbc5bc8b7f08c6155452a83db16c9293e35b831d062606d4566458b8b1633cc2d48cd30b1633cc35d86b9063a0c4c64287610f6629dc6778bc30a9a33d45278cf10cd618240da8c9103562bc2527c1e919a6162c6798c850ec21ecc53b8cef0d7a1adc2c08a731786153467a81bf0a161d6c82990590d761ae427d85d70846293c11f85550aae0cbc56d8197197a0cdc142864514aa12b459d4a4f837e33cc6698a4f0d761ae4282819d0332339c31d855914aa0f6c5cc4a7783d2161c539c1130a5a293e2f3835e8b17334c0f492bb0d7a1aec35b876921861804120855d1956057c0df81cb0b0233ba2aec6bb0d6e2df217bc1bf0396059465541e98d7a1adc17b8a4f04721aec35b831d0616157458481e316fa477418e830b047214142ae8b0903c6079c0a582f70a4629cc92b8cd306e607a42c54a73961206fc35e86bb0d7229cc8528587178216a4829857120b2156c0cc4a738d7a1aec2c38ba48abb14148ee82f706d2148c66f92bf19de331c1b98bf7001e0d3c1df83df0aba3454537c5a90101157635d86b7063a0c2c2ff8601087e420462090730162078c0b0803885ef)) (q (ReplayFast.packedGroup 6 0x1ce460d432f8b8201cc35e86b90a0a0f6c1978adb07de159c5ca432f865e14142e08ac307e60d1c288850f0a0213ec18e831906260c2c1e383cd186230344fe836487df1704282807307b629f40898ac3068e143435c86b7063a0c64189830b06ca0da41f7910106621d643ad87770a1618dc91a8ca487df141403983db0d7a0c7418981b507cf06ac56a435184d616b43ac875b0f6e142c2b086370bc60abc0a68b210baa2e2425f84710cea452430a432f8a0a01cc1ed8ac3068e170435e86bb0a46146c2a5838906d216c453e850500e60f6c1f383ef063a0c64189830b065e440464e83c706a10cbe282807307b61af41978ac5150a2a341e385b2865f044c282807307b61af435d8ac7078e2e4c1a8832e958f143435c86b7199219ac66683672552197a562c6bd063a0c4c5628b890ab606d45724ac58d7a1aec35684bf0b660f1c5c985ed04d611c45e891648b6733242f685b30b7a156c8ce45b18d7a1aec35c823f0ace2f0454c8b9506ce0f1c1d28c8b19922f9c5dc816f2552329c5d785b123b12b0e0398c58958301cc28e838119d205d45f64abd82ea465454b4a7d8ace2c42307c5a119ce41d467945b58f6a471c38f907702aa16f419943518d7a1aec5c983310b5e1d521a3c0730b82143435e86b90d6e1414280831d062606d41a3865f0cc212441428a7d13f22ae40d58351032e1cdc3989059210e427c3079053158205542da8abd19e12b0635b86b90a1a0d1c33082850b8229f44fc8073157206ac0cb90590cbe124439b90870c1e414c189831d036a0d4435e86bb0a3a147c8b08cf10b0e16bc575460f86260c740da8073157206ac1a889f907d60eac1e385551976147c3078ce0957332441f58c8c94fb0c4c18e81b500e614142e086bd0d7229f45708ba70b0e15645c383db0a3a2eb253ec313063a06d403985050b822ae42ad915b07b60ce428e8a7d17592ae635b86b90a1a0d1c33082850cbe1244189831d036a01cc28285c10d7a472456e85870aaa456c1ed851d23150d1e189831d036a01cc35c86b706160d1c6488cf503562b045708ae30c760a5455c4ac180e60d1c64881ab19ea0c4c18e81b50b821af4282850106a219ac678851f157b146c1cb916124ae161c56343518d7a1ae455e434786260c740da85c10d7a1ae41a389f907d644dc64681ab033241641a88abd847e159c576435180e6170457b916120a6161c31b8112868f0c4c18e81b500e614142e08abd239240e44d5855b0cd6456c1ed834706720d0c53e8350957b0c4c18e81b50d7a1ae455e89ab157f2b8456e855502ed2af655e863d0c7e432255ecfc10b812ad635b86b90a1a197c24885670d871b0c1d3432f999214042118435065e41d43ad8d190bc6142a2f6c6bd0d762e4c2db8b888b83326c0d58abd0b82345464d8ab51a2e162c684807319de144427d8b3714e21244256907519be42f42f690970d1645b255ac6b70b16143435c8661050a2a760d591468b832af468486bd0d760c7418985ed0a3e344c3048ab50b82156c2aa81b515d517062f68abd0b16342464d91c70f52147c68986090d761ae454e85c1029a437255acabd1a12162c2f690530eee147c68986090d761ae455a8339157e345c33592c716fd2afe0398cef0a1a1ae435b9234956b2af468485ed0a3e344c30486bd0d761ae418e831317322ad45c945ed80e633bc66383c70a0a0f6c55e858b1a121af435d86b9193614848e3909f20ee41941988423258e176c115919d02a6155c2958b928b1701cc67785050b4a344c28f8cc707b60f1c2f685a90b1517b666385050a020c741898397257e17b255ec07319de143435e86bb0a3a146c2a58cc71a260da41e3921e956b155c0da8ad6955349942b14a738a5205422dfc6bd0d6e06ac2bd8c9a80e701cc28685bf178633e22dfc0730b7e29ca53fc23f0d7a1ae458a8b0a94e729cc0398a7f022608fc2c3866b19ee146c67f4a7f80e629cc55a86350a1a13ec5548cf70b0e15841df8a7f0962011c1dc4aa980e629cc55a8aa90a3633fc95a8c969553168c31b8cff0abe146c5544ab594e616ac9324aa98b0e33da53fc6350d720c74189830b0776011c020829703722aec322918294ef044c2aa823e94e701cc5398c8094eb16a46824a7380e6341c28691a0928305bc58c40738a1a469c287831d06260c2c5e187c1225a0a5c53b8073076625040f38c8314c72d1c57d49418a1a2f0c288850f0d761ae435b8505063a0c2c02283b9001629d41f18069212a078c4a08b3102c231943008a630aae08fc2b38b489283141428083990d7a1ae44a08b3d0aae2cfa039ca770a1a469c28787c1225a29cc02083b90a0a1404288850f14ea0e641858313052e14345e183b3001601cc53f8ab50a362502539ca770a1a469c185850f0f820c4c14b86bd0d72141418e83e303720ecc5394a778a1a469c28787c11786147c53b860d14ff0c4c18e81b506160a5c35e86bb0d721adc18c83b3046e2ae45618abd157e2b04557856723c129de02083d7077129ce55e8ab70aaa2b02531d28b022529562ac917a94a7006436443618b0e0d841f589f90c1f1af435d86b9063a0c4c0da8c8d03562bb43078aea86c315941d183610b0e148c2d686bd0d761ae418e8313174e2e942db85af173a414c3e28a61037e06d42908aad0686156c5c24a438d76) (q (ReplayFast.packedGroup 6 0x1246748c91247606ac36087ba80930bdc0cb853906320c740c98313036a00c419c80490c1a046c03e404980e60bdc0b5819706d20c6418e853903260e042c486b70d721434249865f0922198414292930f7600ac288850f0626002c29081b500621af41a3819b007a0dc439b923d0092421c1d6856713d628ec298804f183516266778c9b198e15c60d5854b878e2aca249d16f00e60c2c189829705ee065c29c8319063a064c1c08521036a0ce41b4816b09260cbc0f383b314c633bc5868c40892713ec259830b06260a5c18e81b5063218340248c830926152c666915f1566328a2a5c68322ce2b9a249cb9f19e9065e18e8313036a065a1a8c3df0e720f6a1a3c31d0616079c556432f801a1eaa0cbc073065e32440d582f702d6054438d909f20b201cc677850d0d721adc8e48197238e0a1431f866119e90cbe17b816b00e61414197851d0a360f6c1a38313063a06d435d86b91a26326c66383c703562b641a88ad6868f0cbc189831d036a1414039851d07b60d1c1e38365074d0f9e1d490870e390e9e56d86bd0d72456c8ab83e715710d1e1978313063a06d428280730a3a0f6c28d83190616440466481ab068e0e9c65d83eb14850e9e18c8313063a0c2c88081ab199201cc249867086ef1bc41bd43518b7216dc82e434795b61af435d86b915b22b5c56a85af0ace2c6a197c32f0a3e0d4464d8347198d0d461bb858706a10dde197851f19320d1c662435185ee0c7418c832f0a0a01cc28f83db1452064c35e83130616044c1a883c7079a440460681ab001a1eac0f38a4f154d0d1e197850500e6147c1ed83c70d761ae41a385db04560ddc56d82f702d6143435b81530e3a1c6c84f90870f6e152c2c38567238e0e9c248863d0cbe34422a5c351033e15821bbc2f702d6162c64d8361a272054a1a3c2f702d6108c1a38c9b035629048324347865e147c5148423078e141403983db068e0d4617b831d0632064c35e830b15aa183400687ab03ce456c4fc8b04868f1414039832f0a3e0f6c1e38adb0ace41e4832434187922c6a197c341193a0bdc19785ab0b1605ac28686b90d6e0d0468d865f0cc2124414281ab2526466a1a0c5a5065f0cbc64d8c9d19320d941b0432f8356471c84f91d505ef1af435d85c10682161c17b854b18c50bde1a083510ab2170417b823f0ad2161c197834706ee0f1c2b88cc50a3e342c9618fc08ae30f1c28e851b1916332495a84938b424ab21bbc36906820d442ac85c105ee161c197834700e61aec35c8c9119d2147428d8cbd19e2183c28587b50eb61c7c19981550b762ea21a8c5c10682161c1a380730d7a1aec1a88ce90a3a146c2a58cbd19e20da4198860f0ea90d4617b832f0d720d445c3833980e6141419c83da86a30bdc19786bb0d722ea435e86bb0a960bdc19786b916da17041a08587179a0bdc11f8589065e0d1c1aa80730d5a11d41a887470e5e1fc41bb851f1a164b0c8298ab50eee34441d3868709261e821bbc0730d7214141ed8521150e16b4135861886a31ae4282837706560f6c5c3434185ee0cbc35e86b9174d0bde19783470b8201cc35e850506820f6c17b83510b62044c2d98b8500e60f1c8b38cc90d0616842b8866e8b671af435d850120ea10d45d28b85173a0f1c2db8cc88b63155c2aa850500e616c21a8c5c106a20cbc17b85570aaa141403983410b630f6c56d852f8ad205da1a8c51b05ee1414039834107b60cbc1a386bd06a214bc95583c7170914be35b86b90a1a197c24882f70a0a01cc1a083db065e14bc8b385a90ae31adc35c850d0ff914be08986bd0d762e4c54283a70ee61ddc83b90530bc6343c2b88cca86a3044c28d82f70a0a01cc1a083db065e0d1c2e086bd0d7614bc944835100e61a0c31b863922ce1b0a297c1130a36141403983db0d7a13ec83a84ad0a5e331468883c70c722e3a297c07309f641d425686bb022614141ed86bd0a5e18e41a8cccd0cde32945c98a8506a215c629583308a5f1af45d142f7868e15c40398cf30a5e146c2d485c100e633a419790530f8a0bdc530452f80e632441a08cbd068e1af435d852119e24b042a5860f0eb60da42da855b06610d061a380730d7a1aec28e851f068214bc6488ce919e215c46798609152e2b041b2457180e641d4673452f8682044c28f832f068e170428686b90d6e14bc64e85711a36197c3308491050a06ac837819a8ae31a0c957452f8b820d1c197851d0a3e0d042d9866b0b624a6c6529053238e1f143d18a61037e1af435d850102ca32dc0b88a970a5e16dc68e8571151916c628f850d0d721adc32f85d50952410c2d845d58d6e1ae428690b48b67342c33592c31a2216c635b86b90a1a1984142865f09224a4c82943418a3e1474197834700e6170428686b90d6e161c2aa8ce91a1619ac9618d110cbe1244361432f868e170419783410b6229f419c83648b630d04197851f0a3a2b0c1a385110b620d9419c833d0702175439c85b31a16306c1e685ec8b67144435e8a290e7216cc30683cd15a9175635e8a850ab628a453645b186820cbc28f851d0b822b0c1f983470d7a1aec6158c3b188a0d9419e8381157a2f721a0c32f0a3a170456183f313f20d1c28886bd0d720c74185823f14fe159c54c836506720d041c08b95079a16c488885b3007a079a2d9cc0b02ea2f622d8cc3b07df) (ReplayFast.packedGroup 6 0x1adc189830b0a2a198407c829283d3145432f80ff0cc10756058803680fb14141a8402b98b207a41e381d50a0a007c015877107b61ae418e8313036a01f456c81ab0c8e41d464b41e983aa00ac00f87712559075635d86bd009200ac2a2831d0a86007c1c4831903161dc42d381d523b2322a03ec02b0d76012418e801f18b20f1c33581e90a0a1dc41ed8adb0c7218d435c8313036a01f42eb918506cd07a602486bd0d76150c1b4854502d632740d58ab283ab00ac62c85a700921af435d854306d2485a0cbc26d08f2185c0abc58d013f1f4c3f7407382e6056a015c02b18b2027c24881570c7a191402481e90c6a1ae40399053190a41643bb87b30336065c00881d514e22d040b585310ab248ec52a90d3066e107c67c4197813e14141ef831d062606e451683130a0a0f7c3228635061618e414a86bd0d722d12039c09f0c7a316435e86b90a0a0c7418983db032e01cc0dc8adb0c722b645ca9053163641643bb856721a645c20cbc50507b600ac04f849102ae18f4322804903d218d435c831d0632414c64290590f66066c0cb816b032614c40068a5503ab007c1928313061644bc14b41978056027c2488157009207a431a801f064a1af435c8313061629c414b803f00161c8417b8b730c722a045bd41578c6a0c7418c83130616052c14a818d14e1027e31a801f09f6027c89684ac813f316435c8505013e0f6c0ab83ab15b6190c5c84157813e31640ab83c71981055e015863518b2027c5a18b51003e41d42c383c70ab2331c5df92d2813f007c19581d502ae41d45df8197050a027a0cbc31d03aa0efc197831303721ae45a8819714590cbe00f804903aa0efc5938157005618d435c831d063200445a18a7116a2444c64983b316a9075662c85ab212d055e53b8c59063a0c64189830b079a305c0ab85ab013f027c82941578d720c7418c8313061618ec63f89a321ed027e86f90590336156c325402b99ee44b400fc02b003e055c62c86bd0d6e0c7418581e10b020752015c313063a06d400f8157009214b462c86bd0d76141418c80830056027c2a28543074e062c00a839107b60cbc039860d154a279c56d8ad503e615a420583818b1a2a84056409f80560c4c18e81b5009214b435e86b7175a027c2c09160813f007c024852d070234440ab8c590d7a1adc1f3903d0afa4b4c28a863f013e43ca1f3caab02ed00ae1c0801f02ae01242968c59063a0c2c0df81e300560f9c66d8bad1a2205dc96983c721de2efa1f3c0490d7a1aec2a290bb02d6323467281ab160100ae35b801f02ae0c7418581e30d7a15ec28a8513037e0e04024852d0d7613ec18c8313052a0fa483683ef0a8a150c1f3818b096600ac89543ef975a34448918d0e87d30e04024852d09f612b467b83e786260c740da801f02ae316402486bd0d761ae43568505063215142a183a7031627c41c883db065e01cc30689e714422b4c56d8ab715ae2b6456a8141080607fc23c826d099a12e416882a50ea10e065288381003e313c0ab831d0616078c8c343a780921af435d831d063215142a1803103150e0600f8c5914a207560ea8157063a0c2c0f086bd0d720e045838b0b0aae0e9a0eacc5924ea2a44620409f98b20f1c1e683ef1989007e024852d003e32c40ea809f009214b462c86bd0d720c7418981b515c22b742aa8177037e47243a18d0883ab01242968cdb18b21af435b916107da16040ee8c3a813f01242968bac803f316400f80490d7a1aec2a183690a8a05ac18e8319190e062c0d583910a96329a00fc0490d7a1aec2a286b722b2007c2c081bf03ba05840a5809f0c1a00440d58c97192631d204fc313063a06d462c809f0d7a1ae455f409f98b2473464683ed1855007e189831d036a012435e86bb0a8a0f9c00f8ab9035649fc556401f87ce2a4462c80490d7a1aec2a1836920964564189831d036a052c2a2816b0a0a337c5fb8c9b18820fa40d58151239a1c6438d81610daa416400f81990336028c39c81f1059a075404f83df22da1cec5688adb15ae204c2f390e687cf012435e86bb18b20c4c18e81b50a8a05ac35c8447193606ac56e8ae102a215541f3444798b2012435d86bd0a8a05ac22387630e3614e464681ab02a114e602486bd0d76150c249c36906b9111e189831d036a1ae435b90590eee0ea41d68491088e0a143228663135647240cc4447833a1ba40cd43a782ee15545834381985a1b421b8c28d20b50d660d591cc8673010c3d740498a1a1af435b857b00910bde18e8319001a1c840c98a82832f156455d407d8d7a1ae48ae4073863a0c64189830b079a0f1c6064049832e0bdc29c8339063a0c641898193005600c40da80490c1a01f4890811a80931404282819705ee14e4024839700e60c4c18e81b50632064c018802b0672144428686b90d6e0d641979121068e33bc2c58cdf0d1642f49188b0c86b31404282819705ee14e402483970a3e01cc189831d036a0c640c6833906d21aec35b8359155a0584300835906260c740da86bd0d760e9c1b88ce919e233cc2c3860915d50dc61e68c1b088e304a1acccef1a120d64689404986260c740da819705ee0c6429c8193006200ac19c836902d601cc288850f0702162402491210c1a44ac1a3404980e60bdc0b5819706d20c6418e853903260e042c4850d0d721adc2498661050a))))) (q (q (q (ReplayFast.packedGroup 6 0xa840fb8734955705840f14aa783524672110d0450442057a552c45908412a6622a84208beb1a0c2fa4a978862107a54ac5a920a52a46193917e951b146c30d8542950f146c30d8544950b09943e34a8387e607440bb4105828a050c0828c4c8a73137429c4a81a3d618622e5c5cb0cfd29fe188831b036929f63cf8a798f1a110253bc6cb0e9929d612f8a71a45a0492536c5a90b4a3eea519c13d028204ec4e5802f146529ae1b6921c94cf09e4531c48701dd29560e8857294a3032494080ca949f01d408f4a4d84160332219c433047d292e1b385ed06c9290e15d823494830b0c88b4a3ba29e0d6a3d9c7b30e3128e60db88e4945b00048994a2989d21a9a4fec4a7084127ee1eb83b693f3153c1de49f1836205424f5c6970af5279e1b4816b0a91124e3b3849293cb05240a1809a939f05bc54a87229357050c0a38c04901f186c2ec47fd8cd6168c55447bda1120eaa3ddc4dd05ba04923d5c2b10ce91dc628d87598c3615223aac16103151d4e1ba836d17d10cbe26f832e8e8f010c0938a4a83770e241b241b7836e0c3c0dd4743807600d423e8415047d1cee0ff840b0b191c8617684e90af21aaa385c26d08f21bc6072870b01591ba623e84628dab0214368c2d902491b1e13686148d87120c23d83628d830bac27285fd0d551af602283b88d77191c2ce841700711ae62a783b88d6f09440b446ad882a032a345c2f109d204da343c40d07c51a16270865b0d4d19ce17586a68ce315ec337c5830cc7081c82645ed89be17b2325c4e723ad191e209859c8c8b07740b4464388c2036a31fc02d01dd18f6300860508fe18ca31bc36f066116d613e80d68a6716d4299460f894a1082306c18502c917b623e829a8bc70adc07c811a8bab13a42c145c184120ad411e45bf852a04022dac7670f7916ce20985968b631a5c2ff45af894a0eea2c5c3c707511626160811a8abb17ec936452d88fe18c2289c54d1969142622c841c82f70cec39a824502f5141613385b90c29140627282eb0bfa1a9a27dc2c30cf9111e246828101dd0fa61f4804f00a627921f4ca3900a2273a1e5c21301990ece23e848b01b50d46006811e868f1c040714321891a18ca18fc5110a890c76252841e863301fc03c820b0195007e00f91f88627007c8f9430b803e482a17bc01f24b90a4600f82908537007c6344299803e1d4a14bc01f223508fe00f8508847b007c190423b85320c0c14d402b847a0c3411d401f803e00ac2a88ba0822746ac1ae4063877e0ee2024caf302a900ae0318c71003e0c9c02486b90d6e0c74189830b052a00ac0898519036a238447b863b11e9044e031801f0a9e319203ed2590b1900ae01585be80c731c4031864500fa0c4c185823f0c72044c2ab8295168e2dd211fc565063a0c2c11f81e3052d08fe17b8c7100c6191435d86b716fa31c411f868300fa191c5ba42f798e208fc03186450d7a1ae4189830b0ad20a545ac4297a07229fa031cc7100c608e6146919280c731c435d86b7047217fc63686b70d7617fc2b2831d06320c2c3418113047e46242ab829704ae078c0314297803e0c9c02486b7063a0c4c0a58519036a0ebc57442398626012435d86b9063208e484c8c711a3244fc3fc42398472116467f42398d761adc300831306160a542b280490d7213ec18e85d70aba078c83680d504720a5c25883b315f90a5e00f83270a020c4c0238101023e2cd48518436847341b4656407d8b5631c2015c01f0a9e41aa00fc29700fa00ac00f850504720f6c3b88d11077e1af435b89ab0f6a436c3628b811a2d0a5e282823907b600ac03e801f07964a8211cc01f00fa00ac11c866f0ee234440248a6706d229345fd9189063a0c646528193088e0a5c8ed8719213e1ecc29991c7005601f400f85e316250a5e35e86b9052d08e603e802b003e4a5418f823905ee44ec666431f8a260bdc015807d06d23334015807d003e4a5489d42f780fa00ac00f877100922c9c35e86b9063a0c641898193088e2a145438557036a29aa11cc07d0056012435e86bb06d208e42a18d1080fb012484e807d003e317c22b83e8852f156c2ac8a9880fb007c62c86b90d6e0c74189830b00fa0c7c28a800705ee06d48b78661052e0a4c03f84a90c1a29d447283cd068d0c7e00f832500160c7c01e804315de007c896801f064a002c18f804314a20c74189803d037201f48c48c590d7a0c641858c8306a206bc60b43518a5a2b5218fca51063d0d1e62c808118410c7e1a8831d0616079c00f8c590626203c18f81b9068e0f34555916d03a22ffa1a8c01f09f644b418586b90d6e0c4c25782930cc501f600f850507b61dc41ef86bd0d720c7418c8a5106a201f4514803d029629e417b818d052e01dc5f0852f91ae234c2ab88ba86a3007c28283db0ee2316418e830b03ce14bc1b38c4118761184584858718920d44089452f803e14141ed877118b2012418e830b03ce14bc1b283671a120cdc2308673010234522a5c4dd05ba447229cc2dd0d2514be1f989fa8a5b159c2974513803e1aec8ee8b64888f34445fd817519490fbe26e82dd0ea10fa600f850106c6107419f843c87cf32143d9923a874f12a40814347863a0c4c0dc830b03ce0e9c5ff8c41035e0d1a1d3c50507be316434286c686a3178c040432f883612ba17bc6b90d6e145432f42978d72) (ReplayFast.packedGroup 6 0xc3c4ed819513ae302c0f049d3828204ec4e98c9113b5274e02f8a11027605044ea819513ae05844e9827313c20af463989d893c304ec0a089d5027231c42ac89e080bf050409d82c1142e207c410811d001a017c0054a11827e050409d89bb1422285e160806b023928460a0813b027e26ec09c8a13192228640ca8a1502c20b9c1028a11194a08f415e8a16994b04ec09f8a1304de285e50b8c73829a31ca651c2b70525328603590fe8ba302c405e85d0993b03d4850800a993700d41388c8c8ba30ba409b84f90ba2002a64cc41100da0f7a63ac41718e9325e15e8234991b0b0411e82091919324e0798c91856e43d2646c20b0069322e22c8d88990f0af408f4b0984de2c220edc1db0d6d320e28e838b0a8d3206270823e98ff05bc8674af98f862be263bc29f18ed31f620b859c98ef098c3a44c7584260322638c2e7040e08f2636c0ef01ad31a62d890eb21da09d428e863295ef153457b4c6588f6137c11f4c638bae0afc11a4c319862445262fc9771472155c4b94c5988fe18746224c4f87920eaa625c5491893150c1089112988b18a424680db01b231061748256969b176430182bd169930ee11d829505c6040a61ac4e50ccd30c61a985ed083d30b6288827704f61522615c91712360d5c48f4c23a22a308623d823e983f14449334c1d8202138c0834c1b87ae0d3a60bc1c903a23f62609c90b11b6155c4874c0b8296002a602c28d1ad925061b7894094eb0b5453a4b31807e2cc22a5c6af0a952e461938b9095b3154456c480f8a36203a5e9c51b17a52d760a58b5c83e710040f943bb808e0eea5a7c047169d2cc65fd8b3097ff09e411b4bfb89420ef25fcc04114952fde15a829297db05c49434beb864e052c2a88cb4979b052c5484bc197821d84822835d179a056a1ddc55107752d3e2a88b4e846708cc0724be986da05c458c4be7881e2f725f0c54917bb08442cd4bd98a9e14625e9c61b0bad2f462a7859a8eb305ac3ac4bcf89ca1a925e6c16b217d2f2e138825697930bc43554bc3807600dc107818c978316142b94bbf879237c25dec1d103392ee61e481a90f792ede3c58444976b16a47ed4bb184160aea2b0c56102a129a65348614975f13943544b4984622b4a3dfc22b1691157e3df855e975b181c8f24ba9851a36025d3d0e7174b04945d1c6cf102d2e8630d85dc973f186c2ff4b9d8b523eb25ccc4370bb92e5e1468f38972b0b943554b938bbe175c13d852c9497153c5254b918aa214625c7c5a90b563c7a5c6cf5f0b4e3d825c4c4610c051e8e1e781b10f452e1e7be851b1ef11db630b876d06f52d165bf8b448f6706ac0cc4387870e162a3c4c7b324751c263848788970b0fcc8004b818e3a2dfe3ad920296fb0c1c0da43bb89560eea5bdce7b0b0e39e25bcc1e10afd2dde17381e096eb084c108803896e709d43194b7187da41fc3fa4b6f8cfe19825b6c6fb0f551e1e3c384288f0b10a467e8cfb0f092da636d871c96cf3e8c28d8fa096cb06bc0cd4b639e122d7e28d8f0496b71a5c3334b5984aa47325a9cb53238d1ea601a8c510075170e3d485c296af0834826417da02205f419d87d896ab0f3c8b9414fa13e053a5a9d07722e52d462d285ab20552d3e25583bc969b09bc11a4b498cd2158a5a3c5ab20492d160d5912896870fd48cb4b418dc2024259fc16904e2059259ec44d0b612cee1b68d78832705940b4827103252c4e2d485ab1f7d1ede1b7835c8f47142c82991c70eb61edc84f87a3066115865898560966f16ac7454ac58ae62b149644a73840a08f23d1ca730ac119be28686970cde27aa298c36d213e41dc3d1815122e615642984b3588f610da599c11b00ed2cc60208b0707712cbe106821300f52c9e1de8b2589be12c2590c07723de01fa15dc2bb03692c5e12a8358962b0acc11b43ef82760fba2b1c1550ac62c4e3db871a962310fc3014b0d872600e2585c3db00fd2c2616f823c960f0f5411f45898b1201ea57ec2df15f92c1615b811a96030f1c9234aff849a16d40b34afd85c205a257dc4ff08792bde34b865e95e738ec71f83eb1c712bc603c82c100f52bbe1188e9495db09540b34aeb846238ba3aec75d0669058e120816295d30bbc3544ae788b2180a572c6970c01292e1de8a4b07712b8e1b783328b87181c2e14ae189c215ea56fc3d507712b763af835e8043037c0104adb8a22143c5cb4ad9894a0ef256bc48508391ee623083628b8b1ec43da8bab0f721c7c2e2855b02a92b561b6928e95a70a345674ad1851a066a567c1ab00912b3610381e082f709740bd43ef8d5e0fba53ac13f14e9152e09d854a959713145af430b807e0c2a55ec2cb15792ab60a08aac957716848fe4313820a0c4a3edc4770fb5039e09f80e683e707cc55d4ab584ca1e6a0eac00d03a90f461fe83d08f5711e455a4191898e1eaa0c7c191062a063a4f5c54d13d51b1e23c86c693f701044fd45af8aa216ba3e0c3290f81293e1608a4e94530bc4514432185020c822aec47f0ab90f2e20b83ca8d0b0b943424ac989164412563c32514c917d62d385f4958b1f143924ac384aa05a2560c4750a4a185a55fc20103c12af614f825b0e992aee2b5858c957339e474683eb1cfd058610182e702c207823a2c315061e08d2125c0e504961d143794ab789c21aa232ec65d05292ad61368616955b)) (q (ReplayFast.packedGroup 6 0x36422c830901ae095c0a5832906220cfc20d912b109d0d3662e831702860c240a389d501b2035c22c8257069a309400083110a0e0c24021803d179a0a4c4df87d4869b313462e89d5028e050c06c834d07da10fc0008149006e00fc53f8bdf180202944e89080869b0d344f4804718ad0d36000834d083e0ec462b49e986220c2420d884e93ab27546264345868a107a4f1c14b242127562df8c5c939b16a46358c5d08b216ac6378d891899272e2188508938b05240a189c5014a27ba4e2c149028627144f489cb00a6275404589e2939705240a18145139a022c4e549e9828605140288087009e28c24e2c9d1009e27124e8c149028a27a402989d093c30c5c188831b06122f54608836f1819218643089e093db05240a189f314be021c5b049e1829205145fe83e9229527660a4814714f628ac00b89f28ea727643a98cb893bf140c283839f13b221846238c39185e27762d48a6a93b31d4c661837317c9270e4ec8cd1138633724ecc3ed07ea33b24e4d207138f411c91149c58286051451f8085146916fe0a1814506220c241d385be93870fac1f98c329383062c2a349bf883604124dec035030a0e5a4ddc25508c526e6081829290c305240a1886090e307240ad47538ea62fcc1b78cd890c3297443089ed01162772430c149028627d242dc50309fa050c188850706120414185829290a7072c1f58176909f0a4c08248458c6214b456b481b82ce080c0b4480d8302075c0b247a98902121c20e4797841e03322e8ce5d1cc60fac72d43f9826e0c0c08d43b7807e0104259437b860a0c0c11a437785d2036a1a8c4d90d5e07fc2b391068677180c35341398ca628a207ec4d50c761a44406867481f710dc928843881ef11d400d852b06ee02b2078c32722a9024e1d284b70f3a017e3cb849680b70d5c1bd405986ae0fe2002c059027a04ec002805b019e034c51b4059887e017c02d8005027a04ec0498a3300b228d2049c0cf00b5017e02d800506c60da40678a3280b7001402f813d027e04ec4ff80d5141a024c1748843028226e4422800b01e22804105805b0192314427c841114160d8c503813714120d5c02380fd199e0e9450740f1827e04f40028843108a04ec4ff805f0126002c0a089b901e2105407b80c9061e08145018195140a03ec87a40f7827a04fc0a080051372210c422813b13fe017c049800b05d246dc02e8041026e28242718a0f14160e9463d40f1827e04f40028843108a04ec4ff805f01aa2834049800b028226e4503803b041e05845018195140a435c27c84e30192283c505836300ba01041ab8a09074a333a049c13d027e00340db89d71401017e09e813f000a210c0a089b9027627fc4228093141603540058a0d004e281c1b1805986ae314a002c33b00b204fc0a085d110e2001409c82b700be049c1db400582720adc18785d106a2052c19d805900be0ba409f8141000a058440d80c9004a13e442480f1026d001602f80d50676016409f81410f5200040028c9d01ee21c21a8c05900be0d4442983510ba20cec02c805f056e049c4dd83b78ba20cec02f813f012e024c850884886a3174419d805900be0ba409f814101aa04e418782b716ee206c06484f9026e03c407a80f78192314420883b706c6275c07b413980be216c2e8833b00b20ba409f8139109e047411e80f106a221824ddc13f028221c64eb89bc90c316044108205040600d242dc33b00b2017c18a830d04e2214c1a887a890a7049c08e484f81e60472424c58110432084429800a903726fc4de81951381174602c81b68677033c02f406186761fca02cc05f019e003409f814100b202c401e881b1032002a02cc00d00be0ba409f813900c201ac02c80bd00da324c42d823d022e0b142c0884f0ba2302c4268b771091213e09f8861109e156c438485b80be018405e8c9300b201ac00682e9027e160442d800b104209340f0485ba076214e4268849832a2142410c84f032a214a2c0c85910b6002a030c00d00be0ba409f81390282206c64d8035103226f41388161137e06544e080f3052e1a2c09b800b0422138c0308041139216044e389c5138615ac1d28cea81ef04fc5138a23144a288450f83a506ae333a02fc13f104204ec07b805f007e00344248847001503de09d813f104203dc45289d71425229616081b281ef050409d813f104226ec187820b040a284c50a819514320d4402f813b027e2084424884701ed22761738a72913310441ee4821904247b444e80231042017c452813b023e0c3c160889914b6010c0648c75082229642aa8a5693a710441f148a59042275a44ec821028204ec08f82c113ae2752410c05f007e00344ef805f04e620844e98117027204ec05e8297047a0b9c4ec88a5032a22724ecc13b007e00348db89db032a226a4e9c03f001a2762410c05f028204ec035881f104246da02fc9d300be046400680b113bf050409d881f1042002a4ebc1ab035e301a4e9c05f007a046202fca1113a6008c02f811900b202f44eb8273052e04ec4ec819513b7228c452800a93b304ec44cc8971132002a4ebc9d3023228440118059017a275c1398139027608f417389d893af28444e98023023202f402c813b0606275c4ecc89d1136002a4ebc1e118b60ca460549d38232050409d89d313be0184006805f13aa20845998b050606) (q (ReplayFast.packedGroup 6 0xc288927098af315c62a903b012e035a62bcc57029a237c10b88e098af22ec0ca88c498ab22f40a688da98a7230c00e892c984b309411f4c3b8c3e18a413a828118760d9406b80db189b139c2314c4991d20d5c4764c479106222c1ab8886987730cc31386290296001c28a8315060a105411f80cb073e0d9c27384e5014219c40f14c39809606cc08f884d00a6210a61bc84b02b22142619c28104fe18a413a8003007600d420a8c31847e30be06d8c2589ce035a5efc14b04e22f7a611c2110296120413e823f0b1e06325e5c14b179530860918ba30d21305635a81fd0e91304626b84dd133930362dd82670c29301e1468f6e9803037406c82df1fbd060e003823b05c2060a5fecacd0af52fe60a9821f19092fce3a2814b06f6078a5f2c27317bf0bac12b4bdb805630aa5eac93506ae24b25d8c20303c12da6241925496c3052c06c908501b92d6e20e84df083d113e22783669663052c00a8019002e245c4608b098a82063a583c18f11812b7e003851515bd2b5e4d889910b76249a53fc511005609e46314a7b8a221034207854294e7052c0c78511091609f46244a5f82963ad475b8d4b1d7e0dd40b988c694bb0e6c52d8a5f1ae235cc1b68a5c94bf052c52d81731ee20dd452ec9650a4e258a52dc8d311aa14944634a598412444a52bc98306ae25921bbc377026d293615c8294949725542b688fc947f11645144a3d851a3b1a502c3cf140928ee0d78de0946f06bc6e84a35851a3cba519c55b11b928c60d883cd147128ae13e8003000e01fc03c8209005a444a513c2311e2128961618a23841a06d2510c2311e39287e0018007056a06dc03c820b036928661fe83a507ed285e0a5820103c52856288814b0bbe3b52509c1c902de22f2508c4670881283e51e81909417001c5054a0d856608d2505c2b3187528261468de4940f06ac502cde9078e37b2501c94512f218ec0d781ab1bed28060d58f2e93ff254c4a885b7129127d6444832d110927ce019911293df23ac029896c809f013402788e48f0f132c23387870f3d27b626683fd012527a6001800700f22ec403f49e58c6a0a524f1c8910ab622124f0c2e3195d277e0a5818f117623cc475851111ba17742dd89bd1d8605d478849d99b1627561248dae93a309ac2938616939b07fc05649c78012001c875431b81b20374243831a938b049c06c49c3835205520c1c103056e0a520c0c181030608f24dfc2c5023526f66a582311ab526ae6d682311af125662a68b5a913b10c401f4861851a3d82410c8210b021e9c4a8482190b620840ca87a711e5216e42887a71219213e1c28364807f00fc20e47d592ae256428c403f807e30c23b2c03f11391d4e01f8c228e8700fc610472b807e31c2369c03f19011ae601f8c648cbb00fc5844655807e32322f6c03f1661173601f8b068b8300fc5fc45bf807e292a219c03f086514de01f87428a0f00fc2f64503807e170200fc03f003d0bde01f82f6852300fc148429b807e0a6a14cc03f053108fe01f823e847b00fc11e44fd8b9a12141908633049e036a1f4c25502ce180c29b827f0b9a121431943b7808a27e21d8c06f14990e66021812f1fa10d360938b4b067f036418dc27301dd0c5e5b491e88623003c548430b808a1ae2184c42320f505260e488da828f1c74391414582de1b4c0ae41438e56057a082c9c721a100fe01f8c5d1356315201fcc5d007e04148fd843f109e00044f284910fa9041601f849118ba0ca427e831702860c441848147020a036406b843f08b2095c0a5800b076e0a540a2884f0fa9051627e83110e8e2f34259410598ba0ec401fcc4d0286051462e8103000205240a389ab007e0c5c06b830901b2116412b833f006e10fc20f8423008e29fc0828311052a001c28384fd0a060c2c021832906360d340b281e70732144c21e43998a0e0f743a98399185e2f6c61b8bfd079227621ccc50707ba0c5c0a4814506220c6c18489ed07d2303460a83ed14750d360a1814518ba040c0008149028e26ac01f831701ae0c2406c845904ae0cfc01b843f008605844ef8143028a31740818043028e035c0b0841f007e140c8a98147028631740a2810301b20ca4082831106120a540038001029226ac01f831701ae116412b833f006e141c02384fd0a060c2c1ee804314fe0c6c28c86550a9a166c43089e1184a27145ef433f8a0605242838147137a0e6201fcc5d13560ca44e6831702860c441848147069a0da401f80d7001e0364120843f08b2095c0a58c0b0cba0414142885b137e010c20f8295184a10c419e85190a9a0cfc2df87650e7a08a41188c66937f041418883090525216e1888309008e0a4a32ecc5d0cba213e2538c4c8cbb051c0a180d9087e124432e87d5984a2dc462b465d98ba0ca401f800f028e050c06b80d9062e0c2422c8257029644ac62645bf993e0204647433f93860d6a01fcc5d0286051c01f833f0836036219fc34d007e0cdc2818c5d1356141c1cf833f184a0c5c0a1831106360c240a3810510b60a4c14a8d8914fe116406b825713c615340f38bdf138a300201fc50318ba26ac283834d073e147462685bf007e011c00083df06a50ec62548c4c867f31741a6831702860c44184814701b2035c22c825702961ce419f841f13c60ec43a38c4c87630c44184865c867f050c18b8c5d028e) (ReplayFast.packedGroup 6 0x32762f8890687df27541f788189937326c0b88231205d326e1188fe29903145434f857a986f07f40fa88f0984b240c4c08569130d2cc610b8a4a9093000c00388488fc724c40ac89028c5330dc42b427584ea18a2378c45b06cd18ae14f82ab12a5187e40a87130f750e862bc81e284f745e409242758c3e09ec14082750fc62154598801d1052105448b4275850209fc63d84ff0c3e0e840018511000e145413d8c25123618ac1b2891704ea105c20889230a8e0ee41a789190a52365c6cf8da3065a30ac1d2891d254e248213ac28104f609fc63d8c2510aa18ac48b847704ea244c1fd861f04b220a464081fb2076020c378462b850209ec13f8c7b184a09d448984ff07f6187c1d0814b0a2a0c541828415082620a449181fb1902078c1c0857b0a4618ac2fb80da990320a448d814b000e23e404e8159011234e21c0c14b062a0c1481d81e3010615941c04c7b800600d420a803a98e714442c7854698a700744ea88ff082e15ac4b14c3990c600744ad4c3390a2005c4134c319fba05d47bd47e3850209fc30f827504321f8a60fc0890ba11f8e42b8c53002e105441546858a2a163c2bf46238a2a163c2bd461f8742000c0a5827f04f609d41408315060a23043f186230c3e18ac465862909f2036c342853703c61aac45e88d90ada2af660f8d7a8c47188c13d827f118209d4461800305020c341828abd186200ec20a823f18661a6414a8c629867188c55e8281000609fc618803b082a08fc13a845f0c0930c63f1827b04fe2304612c3a11379307e1188db2957b09fc3f1827b11820e840018281006a26f23f1c27f0502212c09f827b118209d446183a1061a0c54182862911961f8c55e8415081a104c46488d30d6a2bbc2fb88cf08da318c14a865b0c6a27b44684aef91a6208c465814b000e145446c857b0ace078c45e809d01122bbc7284abd9096232c09f88c3118e11dc00c8823082e104446988c90d6a085c4628293052a18d44f688d101fe035a3f1c27f0502212c31488cb09f2187c13d88c104ea230c1d0851102960c54182862b0d0a078c35588bd11b215b43f18547118e105c63d47e3917a232c0a58007082a208c04e80891cc6092474b46858a46212c09f88c30a2a0c3418285650b1e15fc4698c1f2076035c35a8415024e208c14981ff0e7623143e98abc8c530a0413a80db0c3e0a0413a8c248c3f0a0413a847f01b513ce00c88c689e32324227c8d30ab222ea1d0c61f0c52144413f827b060a0e84264823f089e232c26c84d3099a236446788d10d4e19442ef841b08c641c421b444f8c520e84264823f09e613c4276861f0b5a144413d827504b20c1422789131236136426984cd1252247c49086a70d0a194431a89150bbe249c16582a5083619d4231880b06ca1cd420a81fb1051113e13a827f0c3e0e8431484c9047e0a0413d844f0fc631ca549c41b0bbd1f8e00e80170c4e136426687e3082a314c4b48961042e1a144a147e39056210441c82170d0a20b2313c95b082a20ca227c003000e215c42a886309b2133443988690d0a085c2c043ef803621721d0c27f05020e84425844f10320fbc42f827510ae30cc30f862918de006c42e840d1861167e75a81731d7d0fbe140827f109609ec42a8003000e0c3418a83bf187206d4426807b029a37421d0c44f1866189c314827f04f6096418683151902167c46088cb1046100c54981b311760a9c0fb83a1119201441f785c90ab6235a1f7c8cd023e11cc25e887718061f8a1d0c40d047e0e841cf833706ce233428384e709ca11cc468889511b212d41f74a9384fe167c2278275190230cc313862905022a4c64d88c89527000c003830d062a0efc549459f98e632042278c330c4e18a4001800704f609d4140830d062a0c1400b882b0b3e2a4c64dc40d073e30941b3459f905206cc10b882d05260a545a7859f106210341ef459f904a167c2ac883a940723945018976992724dc4908217129932460b88d7498e730cc30f862704fe09d46394c8f927a155449c4c7191ae23242aa88d298df31bc6384c8d88ba08fa640c44f1866187c313827f04ea320446389d518e53206639801d18f700644114c7398e2352c63788c302e2355a638c14b1a9931be1248d5c93b3052c4ec4c6782e2360c1b68d8498bb05c46a64b3b9ae62cec6b84c3b9196231c1ab88ce93ab005c00e882e889f30cc31386290006001c28a827f04f609d4140830d060a30ec2278c5b13aa215c42a884b18ba1724633823f042e160414982951b121274635c4e50cbd319e4378417082221ac2aa885e98bb113c42e814b16b6219411f8417082221ac42f8529065a3f146cb816f1f1127561868315036a275262bc2a902192ea6239847712b9275661d86290c4e30cc227861f0a2a09fc13d827505020c3418289d517520a4c6c484a924d6172432f84e5047e1aac20b80d7024e40ec2bf4ba9860a0c3413a827b04fe189c30f8c330c5230ec22789d50a2a315c254926b0b9219924eac29518ba244c4608915122e00745d48c6502e22752632c14b051a364262ecc5d1186318e10b88c498bb052c62e88e11256250c0a6801d1afe09246b74c5d98ba085c6294c5d9752053410b88de98af18a43138c331876113c13f827b04ea0a0462b444f882a0e7c227823e98af316c52f8c571182245c00e8d4898b7)))) (q (q (ReplayFast.packedGroup 6 0x139c4fe484582121ff608187f5856e047a089c1cf07ea044a3f2c20303160c140f047dd8352066238cc26f04ae0c0c11b46b7844a087c5af463782e2171664291c7208a427c2e2815c8c1709d4127860287cf1c645fc43718b560dc219ec551158d08e611c833d07ce3abc7548e9f0462182c6e7912d1d4a169493c8ea700822b6c5358d488c170f3c0d881550e3a1d6c5a983351d4e108c18e87fd1d65094635b825105da035a304c60906da182a304d1ff1e95171610c81528a1f478c8a68636869309244a0433d84720cf41a4851d1d550d2611c8ea2867b08e474f83e704723abc29183e70a4208e42d282311d520d840b5817502e23a846a483e90a46059c126884502ca06fc896850f001e302c752802b1d6218241a4841d1646108c19e8abb163e00e43ee83570146025436f808f1c390d26120843f01a62dac01d87e506d2490a11ccb63047217b475d83e71dfe16943fa83490b8a2b4c78145c58b8a49aa678c1a915a129ae1b78a6b0a152fb61f69060975716ac2d2903496c708e41a483e724f22b542d485a51e352d4e3ad8b5295ab116456a850896bf450c0a94add84623bca56ac3c708461084248907a8feb1fd411c85ed07ce2b541188efe94d71d9c3ad8a6b06bd2b562f68eba94d710fc6fd83328613107424883088feb0d2410f927904730f9c75e89dd04711e160d49146847308e475e834914d62dfc38e906287cb0c3c18a8236847308e477c8349078e0f9c3fa8ebd06920f9c77691a32432471c5d584cd07ca427c83b84b506620dac3c2823120c52a9e1f6921894d708e477c49f7878e27da11cc0470a1a0ef425583e71e1a3c24248823893bb08c478447f58b4a3c22031c75b00c60cc23afc1d120b5171621185c486930d2475e83491dbe0d241f385111e12169411890f7154e376a1a4c5ed06920f9c77f85a51d7614c61188457835646721a4c34908ae427c29883e725463c22298c3e7238e16ac2d485a51e36322c78e43e988b20fa428443499d6e14741f385110a1e3afc75e8ec30b4a44b475c850b0ece0d2421f835f0fea0dcc70f92411a950d268968eb90a22143c210841d09220d2485e912b1c3d115e1f3906304623b940d5823107ce3c2428e8f11043a14442878ad523b6054476a89bd02d605948db800f225a32240df8ddf1de62bac1e683ed218d0f9e3af853107ce147c22b8edb0a620f9c22c8a6b13ba1d7c56e843f0a3e14442878ee71d6e16a4285876706be48cc3fa83731dc6388c6a79069230e37540df81dd0362413c7644a6b8a6227742f6875f0a3e3b724eec75f0a3e3a8a3afcadd0a620f9c21f8b630ebe0f1c5af84571d491d7e4ee853107ce115c5b18ea507ce14c45b18add087e0db4535835f0ebe41dc1998423063a3aca4eec53107ce116422b8b6315ba10fc7a389dd1ead2d8e56e853107ce10fc2f68b6317da0db41af875f20ee0ccc211926b1e0629ae2d58a6a97db2d8c1f385310bda115c7754b6395ba14c41f3843f078e49e42d48b5f08b2115c77a4b5f86da470c8b94b558a1641dc5a9d08719292b7628d851f1dc2146c75585310a3617b477d853107ce146c56e842320ca1d6c22c8b531e252b7629883e70a36107c9358491234616ac2d48459206517b628687c08a630f9c21f851f0a22143c2868b5f1d7a3aa476f8b551bb646dc6aa83750a623bb422584610bda3c2c56e8ef896ab3af421f8b551dda118478585a90f452d561b691c316a92b762d492168a630dd40ba853115b92d4e2d4850a95ab05c45f68a9582a2427c11291c687cf2b5428f85ad1d7a2d8c76f83e7152a3be41e383671dda2d4c567c227043e2b3a54acea90a1a011c1de43e78a3e2b5476f85ad16c63aa475e85110a1e124454a8ef9008e12ac78685ab19e20f3c6ed91b71aaa05d41ba83e71e0e16fc7768531238d33c628f8edf0b5a2d8c5a983671dd92a561e383ab0ee61ddc83b8a95066245cc78583690f723bb256ac51f08421074248842315aa33c47518eb30c1e41f47534ad58b5610742108491085e147c679849d094e08fc56a8edd06ce3b6c85e8e230086049c1a68cf58172026a56ac41d08461084248851b20fa0d9c77d8ad51dd533ce20e84230a36147c7518eab15aa0d9c7524cf1892236242538ee920fa3c0a356c2050d59332626a8cc8996f135465b4cef842209c411e434789820d1a02cc3ff00b11bb609f84c10dd933b62dd8cce99d31374045856d174d339e13e818a84f707cc04582d904f530262008c0899cb133c16b85e90d2248a430b4791898e1e42671c2d509b60492670c303061e079a66fc2050191337617786a6938f271c2df4cdb88fa08fa66cc2df0a05334e2048477003209943644aa18e762a844e647af80121eba13fc27f04793346108853f0c8d10ae237832d0855333e1338618999b172431945358a6a41321a3c3470221332e16781249993179c3484cc78b9218ba662c4e3026d28ee0d58a3a998702140f880ac981b11c46064cbd8276100c0438cbc9983132c53e4cbd89b62e0a2edc22b0c0e108c2dd85db065a3b92516ca2d225532ee1a780391836326265cc48d050218ba65bc5f10d2101662698058996317dc90a49cd88162732656c1ab035e37aa655c62f08a311442104ca989c60362653c2b305c208f2652c64103351e260ba878923cd327e1f581cb2191) (q (ReplayFast.packedGroup 6 0x3df42f0899d117226d44c384d702761ac47c3829317ee0c3c15b88f71126131c5db89690aae26b429d87f6976f11a41ab83ff176d3e1e3588987094603e414d823f112625a41fd84c708d20d5c5dbcbb70e9d3df630285150cc20b7c32f85e10c6a3e8c8128f8718423df2812c8a912f2308660882dd18413f8e2ac855b135118b60a588d312c623c43168922984b309494e856d0ad626b22a5c97d1156261c234854a9fb7163c4f54fd99b8e0f3c7374fd78146105431388a712d235f447f4fd18ab6259a7e0c8f50ab226a27ddc393088d3eb61dc84ae9abb236447b8d5d12513e8e5fb80f9143d3e1e44b855b116d3df647b855b13693d7e26184c511213d1e35a86b3134d3c4e0a58de91e2605d40b78fc49e27052c59d8d9698b3316411f4f118d2614e426a88ae9e0b0bbc17086609677319c59d4ee989b609ea773c4e305c603fc09b4b9589ca2e52768c56b011238b273fc1590ad6398a726c66509c2198271dc2df04ad38e600e85291b4d32f617880a098bb0b6465e4a4989a620043ce459f98ba29242cf4dfb911a311c441887b110e15ac29490069bef02147464ded841a16725d2c4dd174a1a3a3cec14108d21e726c8c4df047d360e244839699d3137c06e4c459d9e3c1c7768c9f1df12e2e00e8b1d9ae2365c0b88d828f571eac23c86cc95f3154425283b4956306bc6de4aaf9bbe08c46e846738bf219ca327c64f24212aae5de81d115f21cca530c3cd21b505f6294817c8db3200c1e680a50ee61b6402a46bf83921afc90347c584060b9c5554725a52e411c855457387ea4a940e987250f8a15ca000c001113b147c44e43c383a2073c1e18a60949305bc0ba8ed0948f20443c684448de71e2c37946958be21a52157c2af15620a8458e42af855e0aac1528aae8f3b10243ce416982d20632522ca49148a12fc2608a46948b292452284c71715292625e84c3098a29224f2c28f0cc1192e04b864a8edf2d8c4de45cb857e172a215c13b085518a6494891b113e35f447c453598aa053444b88f71afa23a2053c535029609d40bc8a250006144405386290ede11fc242848d09122154426884b06c6445442e803b0c591dbe13a8631047e17dc2fc84e901b918a613a80df0c5218c411f85f9185d18b60a68de88c5311fc13a814b0c5a037c23f85d58bf2036a053c535029609d40bc80030a22311405380df0c52175424284890c3a10741b1911500761dbc4f289bd122e3af46338da693cb052c5b1476f883a2894396c8bb03563af22eac62901be145411f904d040e175231ec14b13aa3172314cc4508fe17ec11f84e708b7037c06b40a78a6a311422d848d064208fc22f80a688b714d4622814b04ea05e4512800310aa2134425814d209a081c109803508b617ec0538633137a12241f7445b800600d44258275029618f430286290c3a35bc11f83ef08b60e7a180c275185e18f430e823e82f308440c640a7988a18142f082750c3a1724129904d040e029c494885511f2033c16d889f19d2246a053d04d040e084410981eb047e13245128007014e23dc46c8911108221cc153814d04c60504067809911720b6436a808522ee30a43a440a78d5e41341088213061e07ac11f84c90482289400180a718aa236c48388bd120a209c42882a708ce098c0a080cf01de226c00a803905ba0da4180874b13ca1dbc3968125088a05e40439190814f1abc8268213061e07ac11f84c9144a0b6c6f680cf01de005400280a704c627946fb82a7029a364439a872d102e05e40e590e69bef225c36a882493cb098c35791770e2631dc40a8b5f0d22279447040a78422084c18781eb117637dc41188950e22021436580a70096013408f88769bef084c10888230daa22526f6c23f0a2a175606c85d50b2d311613a814b0a5a18c4316cc450c5937ae28a86710b2d37a66b88b3b06ea0dbc7ca4aa383ea07bc5514de583de005c7c34d719ae23e240b98f7098bb355c62e8d4a9b670c3c08f4dad86ee0362563cd231a5e349c0b8836d1a4a2b1c694442b880a12f42154d918d5e0b6c3a545f38d5e17ca50ec46f08ee2872140c48d050218c26bec2db19d134762e38c311b19171e0b781711b5514d629a830f0cfe34742e390eb0b2d14d668e853521d616724eec9dd1d791a5616b86949abb053475e4d1da09a0c3c33e4d1b835637b268cc6af09aa17c488f4a0f85ba1a42111ca0f0f21086e10d82230091345e28384df00220f643a94d158eea1d849194d1387a608fa688c36d118d343e0228ad89a170c6c20e45898b1201e2549c657152527f63a2865c877749ac4fe83ba9a1314342ee4d07882a026a682c45f047d2a7e28583f5153d0d1628f843106960d1488a4cff9c9a0d7a3faca2d0fea44d2228c49d08a133f606d8cfb888e180a3acc51b0eb105fe2a689eb0b06081c5bb40618a5611d4667806102fd33e62d48d3299ef137c2594cf3807a493266fc0d7089a03ba0c2c32921d501760c2805c981708040da4bf989c6475a5b5c03d024e2dac11e829124912dae01e81d9016602625b1cecf02de3af25afc1f5054e0c02591c0af2596048a356c02f0d591976159865c963f19442ff437f86fe11541b1409580822b6202ec16506460e440078bbb00721044605809500ba337a56dc303061e078255dc3ed06b927f625383d707a6011c216823f108a) (ReplayFast.packedGroup 6 0x134c4554a47827a228c4a8895309ae1acc23584c714f926d6164814b0bc203745f280d8932b08140f045358a6a03724bec36f118d20462db8a808d33000c0a58bc285ef10845b482f68a6b483416482eb000614440a5825701b21a642fc823f09161ea424380eb14fe445453985dd0a92128c46a88c1119a231c4de8ebd0b76289c1ba8ee48947052c2cf41c38592052c06e80d905d609cc12b8699038608fc3d4881083870b2406e814b05d6036413982570d2e070c45782eb0296095c2f085f913320a1c48382d907f61acc09d80070a6a08f40c5829d119e09ac1d0874d0e6a1b2c3f985b312fa265c2518ac1132a341c4af497d98fa191c41b895f0036330a2d9c5110a92104c18f4535920e14d42d988cf12fa26542ca831e932b052c3ff81c903a230c23ffc14b0ffe05cc0ba8e4492fb001c05d8098901707240e88fdc8fff052c727816f1cc116ce187814b19de08240c7899711da29ec2ac896e8a6b0c3c4838367048222bc288814b000e14d40b58cef041e063c41b80990a8602141b48d39163234f229ac90706ce22bc00185110296001c46784a30b2a16cc207895f12fa02841a78b3b0116350a251c8cf133214440a589970a8a149c6d581cb1b150a1e0a5800703ca078c102809a838722bc16480dd05d6052c06c827304ae1a5c251890705b217e44cc8635050e252c329865b13fa266c4ca891f09720aac2dc84d104ce070a143c01507f6266435988af02760a141678287032a23b4521891f04ce14d411e81eb01861d3441b86cb198514d648f89990a22001c16182c11336176408085b91d5d128e0a581e30186000c0a5800703ca080c68380388743052c0f781fd120e0e844cb41c38d6204ec0a586750ffe202c8bb8735024a07ac04181c3047a2b6c48342c98a6a0b244ce82dd1822128c28a863516c2037406c890704e6195c330894b032a048c4768713144a20544cb85690d25264e48885e7121918a64aa85e712a10b2631485351822128c0a585150c6a2d8406e80d904e6195c12b866105920c0c18381b5132626d461085cb148e2452610c9b5027608ac52388fd11c207b41538ac90a7217cc40a82630e26231436a9113005a20b2564ca4b128d291e357813b02461c448bb87130d9620543498ac9148e236c88989f3005a005447f882703ee10240d780ae959306542b688e8936b26d44aa4993959230042f3899312a930064a8819512192b7656e8eb8961324a42f38924959323dc2f388f294f3179c2f5893e941f26cc2f8893a902314440a580d9090e03ac2468a7f14e6247c2ee876f119d1a4620b857a8c5318a420e84a31e1518a606e85150c52198429a84a3029618d406c8273090e095c66382c918223084091899d13661c3c2358a788c53128c314422d845a08bc2f945358a6a22b445c88af09aa128c28a863516c2037406c889b04e6121c16d86570cc2331c45a85e708d6332453c88108a6b128c28a86910a6a18a433346918946145431486608caf052c71d46298296300229ac8af1172000c00386350cae276c1688535116a179c66488110fd6303444f80d9084629fa29ac0dd000e000c32b89db04ea128c0a5825716c20c0c183889b036a065444b44ef891a0362251c5ff0946172c13a86050bc2001c28a863509de199c27582b901b2123411f8b0901421a44314813b182230844c3891105b2022c09191770e262b2446c8263141e289447b853518522d7a507c263130e244404582d90a2a160c6128a0f045e3942564c5150b060b7c11e81eb19b233bc47b8c25054e30fc5648e508d23001c05085150b060b7c11e88b1115e22e4455889f0996226c34882db0ada225466c8cef041e225c459881f054e05040448351045a3942584c14b000e1d94395809b13d60792348c8ab11720fec0f5814b000e14542c180a111360b6c2b6869110261b2c3e98b09103e02240568e5102de398a584c2131fae40444594ac9845a1d22523c8f9117a291c0fe81f51216289446d4a4791fa31dc45e4a0f930e04ec0a589eb135a30548bb81250106022c0f28910936b23dc4c9c1951221152e0a58b0889df128c32b854b0c6a17844da84d509de03642ff86050006001c61089db05a21a4440986cb1156052c0038447159200540178895103e026c20181fb02fe079405680891135152e2f084a30cae17fc13a863509de0364246899d1172152c23389930b92333422383910879152e32b8955059e267426b81230e1e1e342f0844089df13bc4ce88b912aa261c4b484d7059e0d5c2348123088a1e3438744ef89de26d42a58c21114d26d661088ae8a97000c00384691842276c45582d106ae291c34844a38bfe18142f085150c6a198432f82df01b212347be8367136a03e425184ef1946152c4b3899b116e26142348357148e283a651c875111613bc6238883141e11a452340f981f2328a277c4ed09dd152e4da85150cbe17fc302866105be03642468f7d06ce178431a810b098e128c7c384ef89de135426c854b12bd3e1e2ff85150cc2197c30282df01b212347be83670216128c263813d136a1abc2f0863518422fde45788ab176e229a251c2750a22103414d84a3093e0a4c5fb830f05663e1c3198d83066e177a7c3c40d0006052c003853b13d6078c1ef83db01420cdc0e28b20936b145432f85ff0c0a198416f80d9091a))) (q (ReplayFast.packedGroup 6 0x52c28a89950afd1f4627f8631029614543e885271322296c0c689b5840615fa4c8c14b0a2a10342bf81e1157e080c45d898b8ab223223e8c14b04ae15941fd8515131620ac39d87d10fd615fc235814b03c22b6c55f820311be230c13586190b5a08dc489814d1f51262e235814b04c217ac7488fe10c2e07243f787d30e76163441381eb03c10e867a380db0aca052c49a8999132e09841d088cf031e06341048033005a07ac10188ed0e8a257c41b8907123e14940a0873b05a60a9c87043a184c2265c2b283fb0a2a149c0fe858d074215fa0bec01b02f90e863ec810b05e2052c0f08abf040a23b441b83a1129617be1658aac8743194c2ab899a848f13fc318814b02160bc412b84f9179215941b383fb0106222c0c6823d053a25b40df8721012e262c2f789351332233c4cb883704c20e8429389ff0282091a2f7cf4707f62644506893b1306269c41e825d09a607f40a089b50bde299c123c24721c5299e0a081fd04ba260c1fd852912ca10344ba83f70e9a0b2c82d43f78d961e0c05583cd07ed26d60a589b51e6e05040fe825d02e62734523c24514ed26d60a589b4941b0fec5238a0d1262299c4c04a4784d6052c415883b0bd6149c0fe8d0d16563f82506c3fb141a1034523892d12c6299e2f589fe948f07ec1ab80f693ff052c4ff4a0d8296291c4978a0d12e5291e0a084d308d60fec4d08a470ca2299c2f58c8e94cf11ac53e844109861e2c4d487e713a1291e0a58937133e28362f589ff8a4e26d67f08fb3134705bc55049919e8e0fec46188d51196234c411846b0bd6134c0a08991081a23242aa88d71342194446849a1943212dc9104991918e296c1ab900a9317049c085497f802a2a824b6c0070a2a027420b857e9117001c0ec80bb01391f3e4cb883713361cec44587cf100206424b0c58f0a22052c2a285430726062a448c14b000e080c0c58cf503c1207e10181e28f3f1e7c44d8089103d21d620683b88f3f022c043882688b7116c425458984ea052c2c4478d882e09d4001814b08562e6c0bc45898a7a05e229ac1711ca113d60a580070a2a228444d815909ea1054206881f11560ee460f44f5916614440a588a70a8e14a44058e608857000c20b841300710b261ab876c84f7145434e823d0b2615fa0e1c0070141042e4da853506ce13fc1fd81c3059214440a585150c6a037406c82eb04e6095c34b85f902161084215866504f6283435885d909ea22c44d089210276135c23585050fe21e9425f8439131513d627f83fb097213d43c6846b08ce16223c6c13b09721ac466045898872263a27ac8b5113e11ac15585050b7247aa215c2eb0c6a194c2c48007021214541de83fb00060a1c050842b082e104c512807b09ea22c44bf8961107225c44778357010e01446e144f5800e028427a878d116a22a445388ab103e1acc25b8141176d1e36367878d0d66295c63c442b89ea001c0848515077a0fec21584150f3e11ac4d0890d130625d44d383a50ad63d523cfcf47000e0284084879f116225fc4cf8839121215ac0438e868f3f001c050878d115222ac459881f11360e94386c56b01123a02215cf47000e028427a81090d9e1c34215878d1152229c45588b3113612dc1d2856b19d62eda3c6c13b0f1a251c4b582cf096e45d23c6c13b097a024c480470d800e028445a890d097a260a2c4c515000e0ef4206840f082229ec14385888d9f11ac23489648b13001c05081090d9e22d42c489828d9f001c05081090d9e229c45588b3103e226c2928357011239e2367c5891066240c4c0895b010a149471e4589897a209c0438af2897b022c579442b916225fc4b0899f0856242217acdfb10ed09ee1fd89a31362132c359846b04f610342078287097909ee45b813b12ee12dc660410b859203740a582eb01b209cc12b85f90d2e26d429a84f90386001c28a86350ca2196c2c4870d04f60bd408581011f5909ee36784ff09f20fec14d840f08220a1c27a8f47097a21d409d879f04f6263c3c6898290eb22b440f84bf02822fda13dc13b0f3e09ec4c6878d13011e7e4ae88ff12b620bc25f8c5c84f704ec292827b120a240c3c6c4bf176d09ee09d82d904f625ec41984bf010a2e0a25ec8b71362259c4c289a9121e10ae292827a85eb1b3c06e80d904e60fec17a88b7132222444d889770276135c25e8c970d661e7c49387eb18190bd636784f501ba036413983fb05e90bfe3588925123a227c48b85b708550bd628885d70006001c17a8c9721f6040403f8a3b10f10bd63c682f502760bfc45a88ad113e14142db91ea8d9f11ac233898e89eb135c54042f58d621e3427a879f0f4a1b3c3f5880905ea22d4282889e85eb048c17a82cf13fe19d23c6c4bf098625b2386c4ff09f21444003870d095e04045a684388e1b13fc0038515086e0f4c1dc45898592196c32880dd02960bac06c827304ae17e44da8535038618d46c485090e1a1e342c48875112204ec26b888f0d6613fc27c83fb0006052c220878b0fce14143a7887d0986299c3a288850536104453d92c48b13000c2888007169a0c6c08c8afb017e0f642c4478d8006001c2358469111e259420a840d0b120462386c3fb148e2c6426b82cf02461c3438788010f1a11042358469136225940c8831b0b5a0e3457d4b19827a0fec45a88b70d6611ac2638a7d1503) (q (ReplayFast.packedGroup 6 0x2f24165830d062a0fec001800701ee1f5c3e986ef0efe0efc5658083163202a42358d89084219440da807b023a3d7c3d040a9803e179407b87d70dde1dfc5658083163213e40858bc9077e1f4c13a8f4705e20b2c054830d062a13fc1fd8003000e11c4519804b00f628bc0cf861494670efc0a081b30cfe28cc26187a18f42134c474898100a228ba58cc30d062a265c517804b00a206cc476447188d611c421c89889597042c17884f91792007c18a814b0a2a2de23bfc0f70bca007c08582f109f22f24165830d062a29f43bf81b511c91dfe3eb86ef0f9a1dfc13a856507f614542068a7b0afe40ec0418b19107e2b2c467483f8006052c41f4b19861a0c540fd80ab015a012c00d81b311c529f63eb86ef0bca042c17884f917920b2c054801f04ea0c341fd814b0a2a07dc53e840d14f615fc81d8083015602b4025804d002a063c093811d10ee006c4414af392be006c4674acb919601644634a8181e6199253ec9730cfe17be2ab897681ef179408582f109f22f2416580a9003e0c3418a856501ee265c39d852512be06d433f840d11da3f8c4b740f78bca042c17884f917920b2c054801f061a0c542b285ef01ee06d447888e50e76103429288e281ef0c342b281f701ee1cec2ab85250cfe25dc206896681ef09d41fd8003029614544b9840d14f615fc4c0896320760d5c04180f711a620fe13e8037031d17be00f810b05e213e45e482cb01520c342f7830d062a18542aa81b50cfe23d230ac30d062a06d447845ef8cfe3f8a2f5c8f10aaa23d22f2c01f02160bc427c8bc9059602a418683150bca06d441245e590760c342ab867f107d0b2e20b8a7c8153007c13a830d02160d9c0018511000e1454054840f08261c8451183b900f60d3c04e8247053e23b413c896e853f145400383b9053e238c47988e911b631240448e7d0bca39d214fc0030a220d3c28a8007077232b413c87d506ae25aa13cc051140d091e41b8825106620bc119c357195902a62d6801f04ea0964186831509f2042c5e4856507f606d40548837107620f4412846b03f204e4293882304e22bca09cc1570c3102a600f82470ca21084085813904ea16b427f8511015215142a1827707162e62054c01f09f2042c5e482f1015215941868315036a09e40a082751e8e09641198acb08d62a042f78939129e23c449185eb053e0b2c0fb8a688bdf09e412c8275159611ac7a383fb03fe2c642f586150fde1fcc3e9858d0a4a2d3446e85ef12292d360ff8141169a238414f82cb0e692d3610b85591657251420689429633230c579c27d01b52b2e49d8951042e2492540c09f0f9f24e44a78217124508ce1868315036a145400383bd04ea09c41398c7b0466269c46988f1124621ac0a680170f9d08ce1398271061a0c540da827504b215940ff8a81013e24944a888f3053e0534119409f88d6149c04f8618950309d418a83fb0296145446a88d1109611ac2658a810e16020c5bc4a81828209d47a3856507f61454540423384e209cc63d81410a2a001c1de82751e8e09642b283fb04662354468884b08d6132c3e78a81803215fc46588c72076103404189a111911f3e6bf8d750bcb179404042338f9e21b4236801704651f3e2358527199e027e04f873a84f3050413a83fb1332265c4a588ed03fe0a8413c891f042e24d41388273119e31ec4338527029a005c6bc427984ea266412c826f04ee24d446782cb0a4e438a123c01f04ea14442ec80a984de09e406d401f89f2042c5e4856505e2052c31a8257048e163c53e87070b5a007c34580db0106222c11e89610cee2a0429183fb0a22052c2068547031600543e78f9f0232012c5248aa10152265c4c089630dce1dfc02c4a49907620fc2ab88248f9f1f3c524883b103a20fc419882f0d6a04f4263819109a611a49484a49954222344d4898112c6131c0c886b11491068e40e8223107d007e27c810b1792091c178858f0296144428a801f081a15fc2a38203024e078200fc4f902162f2412382f10b1e29f40018007003e068c11e8aad858201e40db41a384021a1200fc4f902162f24123870705e2163c53e80032242068c07a8db3003d2a067dd841893c724bc4a2821712311e1e47888ef11ca23ac35a84b70f0d068e27c810b1792091c38385ad05e2299c0d148098b1e14442a282030d091c1e2c784ff0a2214543178545136a25820d1c58f021629f4291856507f618d451981a305fa278c43c42fd84460644027880723ea20ea0d1c58f0a46159427f863503d60bf411e829112c20b1c31785cf148a19d440388090fa61c1c5408791009e068c4124a81911a1cec40e4a7d8a2a264404b857e94cf001c09c8651020d28ce4d489770ab223d2506c927146624624cfc931128e085c48d42478296042c178825709fe000c06d8247082e104c0bc87d1807203ba1d0c95f0d9e256c4ab888311c6134c56542478296042c1788257048e1a2c6c484ff0c6213e45e4836707f618d47a383a113221f4449c89a7107609842f5846b028227fc0f08abf1302080c47884d311a628344b1840d12e627b4565899f01ea2232506c46b06ae006c295876c93ff14542bf47d1932213fc31885150fa227fc2bf417d83fe056412e817c93ff20f4001814b03c22afc10188d513fe10344b28a57007214a400d8d9e93ff23cc2ac89749323) (ReplayFast.packedGroup 6 0x183c21080cf0ca200dc0c784670b5a0f8458c8975119222144ab897704d611d40de446789fe4aca1d0c13d021a042c1d0802b0006052c0678037031e128c41188c71182212c00c89bc8743007c08685f909fe14445cc801f021a17e427f826f046a144433b918c832304f400f810d0bf203dc34b810b05e20d9c27f80030296001c31a807700f2285c2068a7b07b24254127868b019e362401b818f05ea06445218511173106460a5818f009643ec8e784a311aa235c46085b9044504f600f810d0bf203dc08584ff000614440a5841508220d3c2a181910ca20e842ec813d016a02fc345818f1b1210d425188d5118e230446685db119104f6288801f021a17e408580f7082a150c0db813c874310442888367082a150c7a3814b04de27a40db80cf0d32063c2388467000614441a7836707f60e843048f1288cf049c3a280c4832303dc288801f021a17e420a85430006104408580070a2a06443328a1f00fe04f61b380cf027a31ec1388698827b052c0c7813c832303dc288801f021a17e420a854302160bc41b3814b000e194c083868b0c1602d405d80b9047a0634161813d894611c2086c01f021613fc003860304ea0434328865308ce041c34580db032204f23e8c8df11c2085c46e47cf800e000c03b810714751e1e0d58dee827b042c1788007021a19443298467020e036c345801f0c0609d407b869709fe0fec001814b013a078c50b8203061e33cc3e880ef00720e4c20686330b5a1c3409e476b8f0e01343b54787903a0144442470d835628da09ec8ed10f204f43c344678a2a001c0868651077a007c30185cb0ca609d407b869702160bc40a58635058a08f440281e519261f3c35a880704161f444cf8a4f14662a040a089e313da0e94386890708ce2412540c82b042e20b2519c91f1052246448e846713df05044f6480786ce007c34b80f7021a194c30185cb100a1f3c08582f10296079413a82c5047a201c1078b79133e19fc30d89ef105230ac47c808916f527be0a581e51466085c49a882b125a27bc47d4a33905a252c47e894313df02241ab8e24900f09d417882c5047a0854060811e900b042c0868127137d1f462e4867e8f430dbc0b78fcc821b007c34b810b05e204340be868b0f3a02d408c479d8296001c3ccc09d0563078c187811a82fb145407a8a80821b007c301827501ee1a5c2f0810b05e20d9c27f80030a22001c31a810d02d605f41588a17036e012c03c84150a8e37ec319813d0b5a088c4cd89a912ee26144b386b51ebe2fda3b5c04f10610ac631a810b003e1a5c07b8603021a05f415884150ab7001c5c1800300fe2bca029c3a511dd013e027805310490ac600186350216007c34b80f70c0604340be800700fe05ac13a836709fe144420c85470efe29f431982b1098e16b433a88050ed6088c3d0801501721a2c6c4872101f627bc2ad89730aae23922adc55b18921e620c8c0b901dd05f60b5827506ce13fc1fd80030a22001c20684110a8e00e431985ad02fa30dc03b824714fa1dfc35884c70322201c40086cb0f3a013405780ef07dd1e76476879d11d105f60b585110a8e0bc450b81b71bf6012c11181a3135226144b3893d121e15ac0be410d8a2a001c086865b077a007c301827501ee1a5c2f0810b05e20d9c27f800317ca10342088a33013a1a2c06d829103d61c1403b82090fa11c161b383fb036e29f4123813d0efe1ac4263870511da23a44718bf789a62eda382ccad009a1c1468d477f836e1dfc4c24705809a1e4438286cb01560fb42ab898097cb000c0038a1f00fe2f0e62f85eb9fc617aa5bcc54b0066036a086c0f70006001c0868415081a2de25c1c003000e01e462f4b7980f22d3662f8b198006001c03c8af3836e3f040db8fe30aaa23c2565c82500322132086c01f0c0609d407b85e1021a104406d8ac711a6233c46488cb118e21dc35a84d31ebe04f45db4ac78296083c016818a94930d9c05d80b9016a444c0db8470821b042c1b382f1003e1a5c07b8a330c0609d41fd8003029618d43d080150072292411e818d053a148c30d802b058e2b1c0db804b021a1c0c382876b0d9607c441b8833105e11a402d41f1815e07fc0f8890a958f2074443888d10f602242b58aa09493000c01c827506ce13fc003818704121d143198077149216b44cf877f0d6229f411184c70322013440088ed0f3b238c269879c94fb21e46238cac9467000c0a581e303ca285c1018cf308e11e8600f860304ea13fc07780da8eff266c47a823312cd03de00f8697021613fc30a860b01ee180c06d878d01dd03de34b85f9019e03da390c5110a2a238c7e887d48c2b001c20b8003081e1444209834f0a2a0ee41b38b2f041a08442ca8247085611c430a88e304f21f5230ac5110296145400d8f131bd2319c5638d1d1b3e362c6d181b1079e214a2f2c14b035637a2238c8cf1176232c11988c681ef105c0018413006e444c2d985988153052c10381e2803f042c178836709f2000c0038bc9003e0c3413a82cb0152103c209858f0e42288c41f809d00f610ac123829f133225bc4af88cf11da2bcc29580511a5d02a600f827501520c3418a80f7036a23ca07bc01f04ea02a44d385e502160bc427c8bc9059615942ac897514fa103453d873b12ca20fc8088a5a815317940a0801f04ea3d1c08582f109f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc288814b0a8e00e42388df11a5e05bc6fe407d8216007c049852504ea13fc03e86050c5e1dbc0db879d009e1dac4c58993835637ca4c5c367036e013c3b58935995a001c28a83b91a360fac43ac981103f15644b5476b8c0a23dc47688f111be17c470c856711d1013e3b5804f11c91e7628a854b023a19dc15b86608edf13e4001800700f601e4160854b036a0c1c100809d026d01f600f810b0006001c03e81b700f20b04346c11b0a97145407a80f30ccd01f6049810b05d2007c29284f90a2e052c0038515077201f404e812703c60c3c87a86610cce19fc2e4911880fb145400383b90832000c03d801f0a4a052c0f28c2500fa0e4c8098fb11462385203ec10b05d213e409b8d89003e052c049852503ca309413a82570bc20fec28a86350a96085411e82910cc2172c33b8d5d0d1a30dc3b7891f1246135403e468d95de2302292c5150af5024e00f85150af6007c08585ff01261e6408680030296001c28a868d103e309417681e3142e02b418a831f0a4a10341dc807b0f3a0e3443a8fb31c2e28c480b48758006001c03d8587107625cc13c88f0906f260c29389808f3b13fc07745258216007c2ff80930f320434346881f184a02b418f82ed0296285c0f28003000e00e45a5879d00ee14943928a5b027a26cc2b389a68e4b052c7f08fb31b5e385c0b781a90e491496003800300ee221c419895b13062604474804d0a4a385a2b4c96912c615a447f481f8dd6052c7f28fb705da285c056831f206205c44698a5b117610344c546eb800e0274375479982960ba47ef46eb86ce052c00385151d2e403c7f281c9120e240c1ab83ed11fe21d480d410d821a283c4cc46cf9332249452b8adc8d1b1954612868d04fa2b1a346c515000e10441dc8003082a14441a785430bfe0d9c0fe8381017202fc0b68341a062404c7f690071d1a38541f685a9068107f628885430bfe1a32049c01f0bfe0d9c08580030a22145404984150822150c1a7857b03fa31ec32a8c2507021a3646c88d5119e296c2f390308cab052c17692368703052c68e8a5d1f61024e00f85ff0216024c0fec0f701b5043653c899d0bd224d207bc2e9179502b60a582ed103d01f603e868c8127007c2ff836707f6001c28a863518f6024c206857b077202b407b88d91046234c46788cb119213540ff85e70ace1a34807901b10260fb41fb40f7803e31ec056831f0bfe052c08689ad132e20ec43585e703f6005c07b8d7f02e2363a086c01f18f6024c05685150af60da418f85ff03fa149c32a80f710e604341c0886281ef005c07b4655908220dc31385e70703159c81840ad8a2a15ec18f89b3134e20f443688d51306005c2b385c6812731ec00f8093015a05b609e89a70a52259209ec5270a56258a056c01f18f6024c1f7831f0bfe36bc056810d90ce21cc2f3886c815b35e40a58d8b02da007c2ff8daf13b20fec08580f7134e266441e893b05d2095c05683810392264a07bcdaf003e03dc42085e7106d03de0a58d8b1b5e27641fd810b01ee265c49a82e904ae0e0438581c9120d03de00f84f907f6042c53c82e90e16369c0418d89026d024e18f85ff11b2235441188cf1096296c46385e7003236ba00fc10b0296001c178801f0bc21a5c07b810d0bf204f4049868b019e182c37586cf0caa1e623d5c26d0f5527be0a583ef0b8e22941f58d851b3e05c46b948a58296368c6488d868b8f052c6bd85c71b19195663d831f06ce0fec0018511082a104405a80bb012e0d3c08e88a5057a18b4524823303fa195457946eb8a22052c3e286eb082a083c8b546eb800e0272367c367000e31ec367809d02960ac2367c0b50176229441040ad84d207ec056870b0dd6266437b86cf01c9024e08581270125208618f80030a22028c20a84110c4e0d3c46585e511d1195600e8c5312ca11b629381968467219c42e82331099024e09e810b02fa0b1407a8d8901ee007c08685f90d2e1784178836709fe0fec001851102960794067860b047a20841058a4f0caa082420c831f07360d4c21c86350b5a06dc025809310c620cc23688ca81270c7c7a389ef146620f44188837107620e440c847909a6149c6308092946711b4433886d10d62144135856b013d11b6134801703e21bac3f586f70d8e0394236899893df2354411884b1192234423c89ee910b052c0f2859f1046234c45e8ed11195208609e810b02fa0b14178801f0c1608f46c4810d0bf213fc00185111042030489083d90cfe08d45cc4821827a042c1d0d1ed02f906460018007104104f600f810d0bf203dc34b810b000e04f40c883a114f616cc3e2809d0d162d34382c00714650e860c881b70742064409e810d01ee007c08583670006052c442840d07a6033c01b818f08e230dc1f7870515e728ec6b28a379892238a382c01f027a064407b85e1000e1c14519c6510ca6041a442c5f90d2e0bc41fd80030a22052c003834f071a093c44281e3013a1a2c14881070ca22d32442c0cf0296063c0f5821503ca020c40289751062232442f8807802e1c2a402c14b031e167c22743a1827a007c08685f901ee1a5c085836709fe052c00383a1081a0e6c12780cf18f61f140c6809d061e08243458d89100a19fc2ad48058a22119e3a28b98809f1dac02788788743064409e801f021a17e407b85e10216000c0a586350742) (ReplayFast.packedGroup 6 0xc34085805b0cfe05f408d405b80fa0ac413a831f0b5a027c1868315036a000c28885d90bba0bdc01d829f02da30dc13a8259027211c40308619132e258c4c0886b0fde00741ff872f00b511c6235847512bd04e61b3899912ca21b452b801d1b3d018609c895b123623a461c814d00c104e612c86190fde1f4c3978315060a052c20081f3027215940f188ff120e214400e805a853f09d412c884b119622ec46a88d314b610040fc8479053e04e217bc01f0216120c11f84e90ed50a7e18a8305029615942b581e3117907f6435884d0aae21ba04fc00301b609bc03e830d062a06d413a8259060a007c0858511000e14541b3829f1e620bdc2d685d90bba185411f81370866120c305803b0a92413431681fd0ca21aac1de85650afe0f6c04b807b100a091c2388975013e25ba0fec31504ea14442a4904d06ce0c140a585150ce2078c612838103f9185628a84e309d2199a17bc10b061a0a7c79880db04de01f418a81b504ea096400f85110a2a18d433f83771c9a1a2c11f860b08ca2c3c30a904d0a4615241ca82f709061c94157c92510fa249c157891d09822042392c30d062a06d40a589bd16c61cb2375c1ab11751856001814b0a2a15fc18f8097006a14f62cf852e853f036c127801f021609d406d812b047e2d3c001826f00fa0c3418a81b5060a14440a580070a2a049c0f0829f0d56299c2bf85d9209a15241ca838f01962c841ed804f07372abc506429f803e042c13a80db025608fc6c4800304de01f418683150a22052c28a83770b0619fc2cd85dd063e30942418fab007634740fe42338e4a40c203ec27101b5007e0858003000e007c03e840f082e104c14f8233060a0c3413a8377144619fc03d879d009e0e6c67780da8737000c01b8367029616cc23883ef0643349492f8d22846701f420b800308260a7c01b8599081e14441a78515000e0ee400f83670216052c88983210736289433b807b047a08cc3ce847105da275402785831a56349c6948d251a4634c40d58435878e214a1cdc3210b5a01f420b80030826103c28a8007003e0d9c08586350cc2197c17180f91f4601e40278a7d04461dfa190c07d0b32105c0018413053e00dc889840f0a220d3c28a80070772007c27f84f90a2e0c84330865f052210f488c4321882e000c2098037081e14441a78367000e289433f927b00f60a74162823308e2013c53e826913aa1f1c57d89bd12390a7e03e85990006103c2888413069e105c00f836709fe13e4085814b000e0e6c29e8615144a19fc03d8303058a091c02783210b1e078c04e80cf026e18146c4862f086a0a7c086895f12de26241968e028643000c2078007082e01ec2098367029605e4190842b08e217fc3cc810d1c2e34cc0ba8df48c2b14f41cd807d0b32104c20b840f003e0d9c0858003000e1454330865f01260b8c1488b1501f23e8c3118079009e033c1908de30c0a04346158df50462386a29ec39b00fa166428a8007081e0ee420b801f09f2042c28b814b0a7a198432f80930522188c88c81790856298a29ec39b00fa166420b840f003e042c0018007144a19dc29e807b0f3916662c986148a7b103c20b8a23009e000c003807b0a2a16141b3814b047a0ba417686050b0602742cc888502d614f408686eb1c0238242b98dca910b13fc21580ee873701f42098417081e007c1b3810b0006052c0038315061a09d4139827d036a17fc08685b300f611c41bb867f0f3a013c6fa8e0102e2385a1bbc30d060a1454330865f01fe0a4a158c26f01b5024e28a866105c60ac203ec01f09f2042c288814b012609d4292807d082a104432a8c250736151c563820f031602e405f83771b12145400383b91f563bf45188ddc846708cc431439b8736007c08580930a4a01f432a8c25082a09d41b384ff029618c431986050cee0ba4067823d0d32082c060820f042a11c21cdc01f0216024c292807d0caa309420a82750a22052c28a86610cbe3b9c52480b902d6151c10acd1d0b8e3dec0b98fb080fb042c00f80930a4a09d427f807d0a4618c430282e905620854085801f09fe024c13a807d0a4618cc318860505d2033c29283670296333433b823d110a049c0f2839a910b007c27c810b0a2e001c28a8f310cce0ee488c476b8a9626fa1cdc0030a220d4c27c80070832309404e839b026e31ec2a5820900ee013c6ee42158216007c27f809304ea01f429186330c62181417480cf0a4a0d9c0a58007081a1a640c782b10cee08f410a8201013a221210ac0030296148c0c78007042a07940938b330b3e11c2158c14b000e1454330865f01fe3b9c798809d061e078a03ec07d081a0efc00f80930a4a09d41b380030a22001c3b583d5056201dc0cf876f1316285c2a38c25013a05da4c5c5150a06082433082c3047905de0a58e8d2026401c1f6880b02ed1dbe1818b7c8563007c27c810b000e152c158809d07f10ac6085801f0a9614940a582ed05611dae03e840d0216007c049852504ea0d9c27f80030a2206dc123876b0ede02b42a3803908e218c431986050f3a29f4067804d07de23dc47888e90ace36aa3b7c10b06ce007c292807d081a1dac0db824709f2001c04e876f009a29f42a5811d060604da3b7cc2511ee23b447888e911c6236c26a81ff18920224604476b836e1dac0568c251c0a264c51b476b836e)) (q (ReplayFast.packedGroup 6 0x110a158c5b912ce1f1c4c242678d8e1f9c3f4878b1002110c2208c2b09da134c3158675130904f6015886710aa21743e3886280fb0d9c03e40e384da1b34363407d8216257c31a805b0c2a007c11f876b0baa180c06785e108ca14440a5813d00fa219c436826701c60ac437e85490b3e212a158c85d002a1a64291886307fe0b22071c86d0456144424188650bba16ec78a80e30f8a3344428886b0ad6218a071c483045614442ee82f7109501f6115810b00fa18d402d8615003e08fc3b585d50c06033c34580830bc21194001851104ca0ac424785dd0982038c00a8395006a039405b865523021aec1bb87f1131a263c4e888cc81c7016c00f8615047e01f431a810b0ed6178434580830baa180c06782b1091e130413284650296038c8c087f1106a303430b88cd0a46167a41ac22b0a22177417b88d489830994232814b19a220d4889818f14b20c3c10785230236038c3d586f521ca130241ac26508ca052c00a8031072a03940c686f50df24604187820921ca1b2c3f8811b098230344c689cd106913064c7888f107a23cc2608b2c856308fc3b585d50c06033c232851109060ac437e8699030e1bea37ec5110296444c0c782110a850ac62f080030a22052c01d85490562167c46342b18296167c46788cb06ae134c22287930dfa2ad209ec10b12be18d402d8615003e08fc3b585d50c06033c2f0846502960ac44c48483027a249442a891704da1fcc07291810fe2185c291852b0d322c1a3f9c015003a00644608829041e444a09ec01f0c2a08fc241810b0c6a016c3b585d50c06033c2f0846500061444521823513fa00ac3a28bf3053a0afc2d689ab0076152409e8f4703fa1fcc4b288d51c72269a3f9c13f0d8e09b43f887f3230203942978c13003a2a8c4a182cd0e6926ae288814b031a1bee2cd85428c23184413686fa9313221448e42b18216257c03e863500b6185400f823f0ed6175430180cf0bc2052c2118885124a215415887c511f226240c6830f04123cc44cbc8dd032a24524c4c5230f550ac602d810b0c2a007c11f86350ed6257c2ea888505e2180c067848f11822624251831f01520ac24c4c003006a195415845d5891a17524afc6350216016c30a801f047e1dac0a586050bfe033c24489378c42187434c802b031e24bc2cf88c0925f052c0c789bd15ba052c75e8b63144e0dcc463476b8a221dfc5e480db0766123424380eb14fe1dac53985490946233446a88c3119e230446c8c0d05ae48a465b4921926223ec2b6893e8aaf16c42ab48858a2200ac11a86770bad1fbe421884d009a20623c8c5dd0cfd15be0a0813f1031155e3bf80da80fb042c093807c88770b140be42f5800e082c100809c82ff145433b89e4814f001c28a81d90add01f600f8615047e042c03e80cf1021027e4618c63118101f6085809f05e2007c02d814b01b6095c34b807d014e1d142cd413d803e1d142ce40a780fa00ac085809f01b6052c02d82f104ae17e403e8b4f003e185428880a70bae1c141628234814f052c17882570bf208fc0018511000e120c2e984330a86325c3a28a430d32032c59083dd0ab501f60a5809f00b6042c17880db04ae17e45a7801f0c2a08fc0018511000e01f42d685dd0866176433b848307b61c148f6823d165e150c34c814b0a22150c0c7859f1096235452d87a680fb052c04f805b02160bc406d82570d2e17e42f08d89003e185411f846500fa120c05389dd1e8e247c4928855123a246c491826d027e134c20086ed10fa03d449084b51981029e0018cd1014e00d41ca821318f9029e6688483029607941ce855680fb042c04f80db0296016c17882570bf20d9c28886cf014e150c34c818f02fe01841f7813d00f905fe0a5810b013e036c02d82f104ae17e428880a70a861a640c780031b12007c30a823f091e10ec1a783670d2e1b3c0f285e108ca2944063820b00da012c38282f50a5e09ac09e861700fa1fa43f78c3921ca1f4c3c889a903e6243a053c10b013e036c0a5805b05e2095c00f869717ba1444085809f01b6052c02d82f104ae17e400f86970a92165a04fc01f0c2a08fc02d810b0a2e052c44286050bfe18740bf848d0c42122434c802b013e029c1ce8092813f052c0c781e5184a167c769809f1c592216085801f0c2a08fc02d877f10230d9c28880db0766123424380eb14e629fc2a485dd0946201646788c1118e232c3e3c35715b91dfe0a58c408ed71784246879902191856085851509c613a430a865f05c60ae409582928e5b052c28a857b03ca30947698e2d0492041202dc72d00b6007c08580ed0e5f04ac11f472d80b60c3400f810b1e621854076823e8e4b1c94279c3ef104613cc42547258a2215244de89251182245c2958d688aaf0ac41bb8557137918660a58ece8aaf21944668017106911c60a5859f11aa233441188770b7601346ef437782963b3c17b88d5117a16ec0e58f1485ef052c7678ebd16c605c44de8395144d0ac60a588c111f22d8c75e8ecf02e2072c78783951ab1027e0e488bc80fb0d8c6cf89ab185501862888549000600ec42588c1118e296c41180191355016e04f806100fa016a09cc93b126e24bc35989ed12610186085876b06ed016e00f82750a220c5402d904d0a92027c186810b09d208fc241806102fa19fc15885dc80c30c3408d405b813e) (q (ReplayFast.packedGroup 6 0xd1a133c01f09ce11fc11f83fb04ea024c288814b000e18d42fb82f119620ddc38286310b5a15941b285df0a4631cc2c78c4d14b2062c56c843110f223d40f583e105f9086e00f847f09ce00ac2e585cf03d249ac2fb836508c506e6273847f047e0fec13a8003006e15bc0dc8917122621f441487f304be01345eb82ac837309d400180370372086c441804d105d086e273847f047e067c027840f054e09941fd856f073611dc10d8019009a0df46378887111a091412485f706a2224a10dc2a7103a20ec41986b5150203fc41c84bb099a442c08841b9854e099400180370296086c1cd8d21003a0064411881d031607ac0dc421b854e09940a5892d110620bc0fb81b99806374c12287de8347024c001803700fa052c10d81a305ee1bf40c78211061a09dc29181b9065e099c4b2885d125a220c417804d0742374a133c07d0126086c0d182f7000600dc37e82770296063c2918211061a06e4197826710da20f4190892503ee334a133c07d0126000c01b86350436068c17b86fd04b209dc0a5818f0a46084418681b9065e0e6c23a83d10fde215410b885901fe21a467288730e0a099c2dc886e87a3052c1d08dd303523ad21d0c2490f550e6e42b882b0fb621fa1bec14b1ade06a4692437b84922db2197c003006e23cc47188dd109a2b2c6a582310f4d0bde00180370ade235446188c71096208c43b86b304da006420482ad036e22ea156c14b055a07dc02680af148e34920d1c093000600dc288816b07de15240d182f7064214ac441882f009a06dc4714321907a223c02681b711e50bde0498003006e14440b5854907de068c10d858500fa35e40d482f7036e237a17bc093000600dc288816b0a920fbc0a58d8b00fa007c21f89d902b2180434b85c71712049c6cf8b431a85086e049807d0296000c01b85110a86063c0db821b118e212c45d882314b621dc00c804d1a5d086e0db85110a86000c01b814b07de30dc0d187ef02da362c0d788f311c623c446f84070492065c6bc81af043649820d1c14b0641024e0498127065e007c1be82f703461454273847d047e10342098511036e013c1bd857f0292309438285d907350dee00f84e708fa08fc17b81b70126049c094800301a2068c0a581e503c2202410185370885024e1be809305ee007c0d1832f01a21454003807d06f63cc433286670d16027452087cf0fa10dee00184e708fa08fc0a5830f061a0dec88985b3036e110a1bec2f706570e8408c409385ee068c197801f09ce11f411f840d0a22024c32885d9065603d408c432b836e145400383b900061444027832b06a61c346ec8dd5078e2392195c41b181d024e17b81a3065e007c273847d047e104c03e85110a2a18042bd80930aae0c3c33f85dd08362e641be8c4c85ef000c003801f09ce11f411f840d00f601e4160804b03460cbc209807d0a22145431a876f036a0bd410081370afe152c07a80f302fa1aac4f1899f239e11645cc8c93065613341d284b707a2125c3ca877c83471454003801f09ce11f411f840d0826000c0d1807900f60b043b781b505ea080409b857f06ee152a0d1c01f0a2a001c273847d047e10341dc8413029606dc17b830f034615ec049867f0f3a013c6ee8c2503ca049c7988667095e44b449a84c191d223c42b388f683470bdc1878307036e09d400f80d10a2a001c273847d047e10341dc84130c6a17dc65883770c6216b42bf888b07260e2c8d2854123ae1304374926b198e047c0278c710986005c0d142f7836e09d400f80d10a2a001c273847d047e10341dc84130006052c1bd85570bee0bc41bb823d0afe2b6c0938119009e0bdc2614557836e007c273847d047e103420980070a2a15ec0858093013a30940a4804f0a960b1408e4149836e052c6e38993029237fa17bc2750296000c00f84e701a20dec88981b70a2a001c23e823f081a0ee420985f705e232c4318823d071619dc17b432f803e034428a800709ce11f411f840d0772104c001851102960cbc13a85cb148601ec0158745190e08d42e7804f05660d4c33085f706f6444c26182f7898214bc2f582f6898733e469980811a550dee23e823f0a6e0e4c0c6432f8986007c273847d047e10340018007065e01ec3b782bb05ea04da197c4c3003e145400384e708fa08fc20683b9082614441bd857b05e200ac2ab85d7065e32bc59c4557836e007c273847d047e130c28a841306f615ec01589eb0ba6194420f8885189a09dc1c2838308850dee003837b17e602721bdc01f09ce0dec09b44ed860a08d2261c1270252007c00384e708fa08fc20684130006052c015874503c20aec03d8c87009e156c28a857f0ba61c149358c251c1d13060db884d10be09e440c44438296167c38688ba86ef17dc35542f7802e20c2133c86f0446210a085c14b05da078a03ec0d5003d016e251892f1181007e0a5810b003e016c30a823f04ce01f4246848901b60d8c174893704ad01f6085805b00fa16c43bf801f0c2a0b26408823e856308fc24380da84cf01f400f8615047e016c085841d0f5212142ab407d803e185411f846500b6042c31a876b0bc201f43078421083a1ea45b4842f085a1214361802b0bfe2c7c32d813d0d9e00ac133899b123e252c28282a50b721fa4400867509860f6c4b7426784da00ac13382b1122e1fcc61580e50de6) (ReplayFast.packedGroup 6 0x7c05d848108fa04740ea847f08ca052c31a818f03222354465884b11922344359813f13d9064600f80bb090211f408e81d5094502ce093811a80b7007c05d847b08fe14442eb848108fa04740ea844906ca00ac05986fd0a92016a059c01f017611ec23f85110bae00ac059848108fa04740ea820d05e211242328093012e01f40a58635061a0964141818f0a46049c08d8293055e3af411881908167024c08e80b3036a007c05d8481023a024c28a800708fa075427f83b10772139c22482b50cca049c257411d836e007c05d847b08fe144411985d709ce083423e800309fe1d4c04980070a2a0474015832b058e196c1de88990e1a28e447188eb11e6176c46e411d803e02ec23d847f04661124240846500fa052c31a811d05fa1c3442688df11ea23cc43c88dd04be16e47678249037904760be811c846708cc00f80bb08fe11ec44282a28273215c09f8138854708cc0498515041a007c27380bb05e2112423e848108fe11ec04b807d06561c1422686ab0afe0f2c34c86190a463ac4124893b10ae244c49985bb0f4d08ce049801f0176139c00184ff041a194432984490902119404b807d062a0c340668bc7002a14dc13b832b0c321c14649844d1092038437a90e504660924758423390fe0a8c495420d8126007c05d847d06ca139c001851109fe1d4c23f809700fa10fc0a585150b0618041068543184a3c3c78b8ed31d823bc4771821b84922fa2106c093041a02dc05d8515012e160c27f859a841b024c28a80970b06007c05d847d09ce000c28884ff0ea611fc03e817f03fb084c2cd417f8c0214542c183650a22052c2a18c25031e0e0446188d514b623642f490308177024c04b807d003e139c0018511000e145411f84150822105c05d80b501720d944b6834f077207f4612820d04ea0aa40bf8131047905fe00f85110a2a19dc0bf86610cbe0acc54984ae841b14440a585430c02063c1c088d91186235452d85e9046507f628a80070126007c273823f08220ee400184150a220d3c04b896d06ca02e405a80bb082e052c17883771792150c0c780d108b2049c257817713c2199415f823d178e19fc2d6829f06a20e0461c8c53109105de0a5818f000614441a78b9900b500760a584150a22105c2a1818f082207f429785eb1826208400e85c70ad625ca04fc007047a0a4421d81068127007c0688093003e139c28a8177013e0af415d820d04ea11fc10d85cb047e278433082f106ee1a2c445823c85770af408d802b0ba605f2106c09f02ee0af4276809f02ee0af434680030126052c01b809f05ea063c2798177057a007c273820d089249ac20f823f023a04dc32885090d5625b42bc841900ea14bc0b68d68841b000c2888093222a052c01b809f05ea063c279801f09ce001c28a82bb047e08341b284630d2e0d44207832f077227bc4ad435182da369a197c01f09ce08fc049814b000600dc0c784f300fa001c28a840f07720d942318b3b0d2e362c4f780a90fc508360018511222a007c273823f0296063c03e80070a2a231c4668a1d041a103c1dc88c906ca232c19684631b2a364c34b83eb1b310aee0018093029600dc04f82f5031e13cc15d4321865a158a17ac511185a312a15dc177013e0af4049807d057608d2106c14b031e212c46188d514b609b410642bb8296000c01b818f08ca13fc18a8259209a128c42588c311aa296c106c37b1b15068e0a58dbf0492372a04fc1770126007c28881a3058a08342a5809f24d61e44156c47f0bee0d94626409f82ee068c162867f003e05dc10684e703461d0c07982c5012601f42e4811f058a000c01b814b000e0ab403d8a7b031e027a156c003006e14440a58a25036a150c104809f8b3e027a106c177137e068e0bb8093000600dc00f84e70a22052c28a817d034611ec11f820d0bb209d4582866105e21a2c1bb85f7111618c40c58c72841b05f400f847b0006144428a8119160a10f43328d17069d068e0018037003e14440a585150bbe046c582830f061a19840c58cb10e4905de0498003006e01f400f84e70a22001c0d1804b00f201dc15d817705ea177c156820d081e06d43fb823f061a11fc52c8548855b0ab40f5820906410bd600f85110a2a11ec11f83d9081e2bec59a85d9083609d432f8a590bee151c3184177800e000c0d18077033e01e41df804b012600dc03e801f09ce144428a8a2505861dbc8e781b503d608241008547064211ec3a185c90b9a0f641b282f50afe04dc3828c250702296c0bb43218a22151c00180370296167c42588c311a6231c4118a1d04be101c52942bb800e000c0d180770e8a0aea17ec5110bae00aa17bc40f07710ab600180370a22052c154854304ce063c14142a98a22052c13a847f138218ca0dcc4711181068e0d18a3b0371099e00180370a22052c37e854900c3167c03041b9836e068c0498003006e238c5658d488347024c001803700fa052c0d18275043606e442b88191086215412d82a904ce07dc0268d2107de212c2c4818b040621ac42886b505a61f7a133c1b9036e21320dcc0030126068c10d801f08fe00dc03e81b904ce07a415682f704ea000c01b85110c660bf45128a590a8d0bf6001803711c6237456589bc85ef052c30d81b7031e18f445d42ad803e11fc13a807d198e2ea40db88df11ba21e4475825f0552)))) (q (q (ReplayFast.packedGroup 6 0x139403c80850a8501e600f80b309ca08fc03a82c3144a0e4c03c801f09ca296418f80858ede0dda03cc315036901d600e814b00ea08240c682710b6901d63b781d5010a02cc16181b7003a007c00180070a2a02ec01c807903e201d428381031aed07c60ea8a170166289404281b70586007405d8003007200d403c8c25000e012c00f85150772083411f84c901a6117405d8015042a07c437391770446240c36a88aa8447001c04c814b0f3e174429a8e8c842b001c04c814b104e085441941f183e2100c2058980841b145400383b9000606dc50b80b3144a0b0c01c803500f230941b48015003a0264025801f029618d41fd838501a613d410686e703e2209c3138215905605643cf85d0841b440c8bb8539127e261c3cf8ce280f3007c001800709ca016c11f840d00f107a60a580931b162724112926083ab02cc512801d0296001c28a876f01362afc2bf4079823601e20c8c5390d1e22d42f488a0810b02cc1618a25036e012c4118c0b11a6102c0ff801d112a18d445e808501561b9c88191770322194446884d10da1064694f853911b105f60a58e6103963a32059c1b70006001c087823f0166103c597925a8177052c003809b03ca027c05d87ff012634dc0b88d388167043c11f81b70096007400f80030a22052c00385150c6a1dbc059807501c2026c55f857f02fa09d41bb898b184a00e42a3809f0c66235c43b85ad044505f628a857f029629ec03e8209107e0632059c1b7021e1dbc11f83fb0096007400f8003000e01e416081b503d60c54104820102fa03e41bb8c97016503e628a865f01f21982059cc71000e0264288831f0bb202cc0c881e903aa25d448c8527037907a67a388b3134e20ec49189a902760b6413580ab055629da0eac5110bb207542aa892683ab06f42938555136106f672782311d1d02ce28885d90f3e02cc0e881919216243c2aa890081670c7c059417d800e06dc087800300f20b040da8201062a08fc28a827b0af905de12b8c6c81c3007c23e80e080fb01f409bc00300720c7c00380990176047445e88d30ad6232a08ec16d0125043e00f851509be31aa07ac31501dd038600f8515081a141c635823e80c314440a58543031e0182060c79f115620cc042890281771e7c0e889028167052c48d883719363ec204fc14b0429024e3ff8d4280fb14442a380030072052c03e816d1a3a3ec203ec5110a8e001c04c8895104622f452d8df680b7007400386530ca2042200ec07d036e024c001801f09ce016c03e80b3082210541b284ff18ea027c28880bb095203d423180d1025227ac09c80c10e0a0ab400e40c18126016c00f809f00fa02ec00184e7016613fc20a8365095204a409c8c7508c627ac28a800708220ee46128149037a3eaa05dc51518ea192c345857f184a3ab203ec05b013e024c00f84e70006001c05d823f082201f403f80f507f101f600f84e700b601f43b7813680fb024c035801f09ce02ec11f841506ca030404f807d0952118c09480e10ca20b0c30082750479038600f80bb09ce024c11f841506ca027c25480bf082e104428881e9055a27a42a181768177012c04f805b0126007c27380030a22001c28a84ff08ca11ec23f848108fa445408e80f50252113409c80bb00fe0c6410580150a6e0a640be87050d5629142bf904d0a46043c070885f10da215443285db10b9043e37a918121ca1fc4087887d111e33b4444417d8126016c09c809f095214540f48583144a309478340bb823a007c23d80030a2211f488a8b4f0175047600f847d090211fc27f805b0126139c28885150c9604dc3458583060a0c1c06586fb0d3102ce11f84810321027e059805b0126007c27380030a22145404f817d03d2199417880d10272047411f84150822105c165836517920ddc50f8459003b150c390801d0a6e1a6413b85d913ba283208ec09300b602cc04f81e905e204e400f84e701a21454332800309fe1134355857f073a084c29b820d0521027e28a8007077a02cc049801f09ce000c288811d0e0a027c208806d047e1d0c44c847d2229027e02d811d01260bc400f80d10166139c00181d5082e0e741098537013e08360c4904c83ab02cc08e87050876016c04982f10272007c28a84e7000614442bf8bc9089a08fc20a834f023e007c273811d05e2024c02d81390a2a15fc1bb85111792113411f84150a86116423080b30e0a10ec06886530296030405f806b013e063c33f88490b5a208414f835118a60e0208ec515000e0ef4059805b012601f400f84e70006144433382e30272047411f84150822105c1a781d5018202fc148827502fd0756049805b05c604e420b8c250a2a160c142807d0292075414882750c021cb478b41d58a22105c2088515184a000c20a834f0b06030c107854714be06f65188efc823b024c02d85150cce0b8c09c801f01a2139c00184ff023a064606480c7041e14da09cc14b13290476059854b0006007c28a80d108fa139c28884ff0ea6113423f8465000e0ef403e814b0c6a160c05d807f027228946128f1704923b4a05dc4ff07b502ce02d801f09ce145409b868b05c6199a02dc01f09ce000c28880070a2a02ec27f847d0ea6083402d8651077a0f6c00f80bb023a120423e81d500b6000c288847f000e06442a18549144a1bf403f830d01650646106805b0ca2) (q (ReplayFast.packedGroup 6 0x22e427281bc832301bc00e88970182007c31a820f0522096413a827d04ee22d442380e10d6604fc23c82a70e921d2c88187eb032222e45ca86530bc2141445b411583a2007405980c100ea001c050806f0a22052c04588e9022a06841488275041a088c065818f082a150a106c5110296232c2a28159106e3f720d0c1d10182052c10783e5119603840ac814d1ef5045600e8511082e0e74109859d052209d40c481150a9104de0d088a280eb007409b80750182105c0fe41a18116251a03ac075000e0074050806f1c7e0a8c10688db1136240c47d84db05aa04ec150814b1c6e38d461381250486068491642a391fa08360e5814b1c6d04de03a8137041a001c00e80a100de38fc15182ad11d2065448142ad9e8e0ab445989a711e224e4485813b09b60b5413082a103da29c2156c56b11f60aa610b802b11f10a8e4a788fd0ad6251a106c007003a028400f82751962309471f413780ea05b400e801f0a2203040de820d026e09d423f8cb10c660bcc2a3820f047904de00e801f00ea05b406081bd041a04dc28885430296088c0c741378a22150c0598215026e038414fcbff01ad083600f807502da007406081bd06ca001c050806f0a221454181830f061a083415f82bd0cca19841bb854302d2085414f84111b221204528429f8006001c03f8f6303a2236c48183f519590836186830f003e01d40b6801d018206f4059851101c2083423f82a90c66151c111c02d01ad0836186830f0a22150c0b48215026d06f623e8415047d05b600f851509be30d209bc14b1016085c47e4075800e0074050806f003e000c2888075026e05b41068c2505ca194c1bb8293061e0c3415982b700fe068c628854302d208540de81d1182506f60de817d11f1068e001800700fe02840d1420d800e02840018b0500fe31d40d1c0c1009e36ea0b6c13700ea0074037801f09ee139408782b905260c140b6845f0c5d05b661289210c022c1400380a1000601fc63a80c1009e068a09bc1372506043a09bc075003a007c0f48411081a103c61282e506ee0a4c53d8137061e0c340b4407580ea001c00e80a1003e38fc05980c1082205b4105c10f03d308fc0b9c48101ad05b600380a11c7e0ae41498305162a0864070c8f91236022c44f407580ea001c00e80a101c219fc003801d014201d428a83b906ca0384149830505ca01bc00f810f0cbe12bc58280030a220d3c003807f0292035c22c804f158e485463a8547042a0d02070c06f003a000c2888007061e0c3415c82b700fe052402780c918ea031427f80d7005a151c297863302da3d8a03ac06f003a05cc18782b9056e038403a4173803a01bc1498307000e028408d8075081a38fc0b980c080eb001c050800300fe3144060804f1b8d01be00e801f000e14540db8075041601ac037847d082a08fc26f84e5021e199c08182c3052643d417080a102e7032c08ac02f01ad02ce4508931011623ea037c01d00de000c059803b022a080434c406f836e01d4035806f016602fc08a81730162007400f80070a2a1204515823f09be139408781e9020628942bf8c25042a3d8a0b9c01f04ea11fc682852c822b06dc03a80b3017e01bc288806b003e145408a854308fe08fc26f84e5143e199a08ac1b700ea02cc05881e90a22007c05f8a25021e08fc23f848100d611ec17e85dd00de29142328523002a012c00e8a23143e0a7408a891b113e246449384db05fd04560018511069e05cc08a8eb704623b920b9c85d11062a144ae411593ea045437f870322ee1fac0b988ad120a25ec4a4808b09b6332a0b9c32d053d02ce0b98a5901660a620b9c1b700ea05cc0f480b5003e144410685470a92289423f810f047d08360b98223036e01d40b981e9016a000c0378511069e007c28a84a3118e2324106857b09ca08fc23d847f119a08541968ee0841b06dc03a817303d202d4105904c83d3052c10681e482e7000c0db807500de14441a7819f003a007c21f814b0a2a0a8c1ce81730532151c1b2857f055623fc48588bd1bd214a4789809f0f4207a2155c1d1013e232c0458894854700740e1429f99da25d20b9c00300de14441a7820b033e052c28a839d01962b7c1b2857f02a20a0c47f89030ba20a6445e8547012605cc59d42998a22052c0c78a5904ea150a141c36502960754119827b06de072c72c427b8296072c72d423392c615ac4ad41519a8a39447318e6f1cf605bc0a891cb23c5080613880d683ab052c0e58d3880eb00740038201037e026400f807508fa000c24080370a2213fc23f81d50a9213cc119826b16ae0852135c1c91a8508ce00f8075090211f4001803703aa13cc288847f0a92052c6c58215003e01d423e851108fe000c240803703aa152427f8b5684471dbc50b421582da296a100c01f00ea120423e8003006e075423f8465036e012c00e8007042a026c100801f00ea120400e814b16ee035a10ac4f3104e23fc4868851117a07ec204826b0d9108360a58515157e3c1434e8a250af507c647f890d0a5622f20eac47d08fe14440a5818f14b2150c059c30d144501d60598a25058601d460589fe810b072c72240798396399203ac0750a4602cc1618a25003a052c003809b03ca030403c8c251ca2398c3b781b5239e0c541048a8704ae3a5c124882b1272268c461407980ea02cc512801f0a22) (ReplayFast.packedGroup 6 0x26c0c4805f0f2e01b408a40c58a2a15ec2c1814b000e0ab4311903b02f1018600e801f09ca1a7434b8bdf047e01842da889080c3007c272823f029614542bf86850826105c41f8178809b07a4026806106060312030c67f009a07a428a865f0bc61982026c061009a007434b8bdf0b6a007c026869700c22f7c272801d02e6080208dc11b15ae16dc49242018a2a08fc15482a283d30184026801d051e07a434b8bdf01ad07a600e8061051e0804026801f003a01840f4828f04ce0abc23f80d7167a195a157c0070a2a08fc1568583054f052c15342ad8d22026a147c1e900c2013400e801f0296001c28a848104fa0a3c31f809b04ce308c2be82a785c22ec2133c51501f2099c0dc428f80c2013400e801f09ca1a7434b82ad047d07a600f81e9051e120428a8661003a018415380d717960c0c33f42a7803e11fc59e804c851f05b4030804d003a052c11f828f06060c3c18682a71fb606320f4c01d02da0184026801f0d3a1a5c5e581e9055b145415382a98b2626d2153cbcb0b6a0a8e0a58707031901860158060853f1ac435989b08417017c08ac8a912f2187c29c4061822a018202fc05f0416049438887130f06205434989871432269202fc8ab116212dc50c83a500be1e02105c13b05f60b7416a89871366269449f83fd134209cc23c887280c3007c030847d009a01bc00e814b000e145411f840d1a0e104c2bf8adb0cfe17ac47285ef12e5046e2de8ad680c3007400f806102360c3c14f867f04150a86272857a853f046c18a830700c2013400e84ff03ef068c636411b809a007c0fb848102360c0c18680f9047e03bc0d1c003007210ac05c89908237046c11e804d0d3a1454133828e823701840fb804d003e12041b2801d0006144400385150c6a0c1413a80e915ca0a7c11f8463023610f433f841b069e19941ec88450525046e026806f003a107c935811b05260a3c32882a1082e103c2bc81a2854314442a4814b0a790a7e28885490aca052c28a84e50b06128c0f088c3112a235446c808305ae17a45d241b9803a007c00384df0371099e170858283ef01840fb40f9821e0ae40b640c5858a03e2030c01f0aba000c28880d30076031423d843d08720d3c229823f0822103c03040c58006007c069803b06ca14442ae8549048210fc0a591150946230446a88cd137a16ec52f8ed51de62504772404d80de007c0018511029601342ae8267062a09c413980c5053e043c29b823f08fa15242cf859d0a5d0a7e133830d0cfd083648d856d11f106e64dc816c818b099c186867f003a099c18a814b060a078c0e1801f009a157413885b304e631ec27f830d0d8208340378003000e145407c866116420a4c06283a70872277c2cf81b884cf007c02686c1029614541338307061e095c22c8461053e0a14149867f0cbe12442558c44853f013400f86c104ce0c3c147c51516dd099e1338515009a08f416f8b6e84cf0134106801f0aba00740a580070a2a0c0c12b845f01a6113422c823f051e0ae41628667020212bc13383b8851f052c026830304ae007c22f844d047e1164069820d0aba145432f8661051e12bc12d826788221034207826684b7001c28a83b8841b007c0a5851507ca09bc38c865d046e17f415f866083ef007406b41ed91b6068648581918ab22402059c14b03a2072c6df40798296080c0c5830503c501d60e48f7a809b007428a804d050e0c0c33f8f04809b01bc00e8007014202cc03c807511b6226c48188fb104e04ec16a84db080607dc092871122ee1b2c055804d10f6035c0c888f9054e096c3a48c43046230a203ac079016601d4003801d014201bc042820d03420a3c06b8bff1236227c46e882909b607b420186d10e221b2c0d480aa8343001c0508085041a04044cb819101ad06560ca88dc83230af45ff4079816601d45a78007003a0284037801f032204240b68491034201e404241a191f60aa447e4079837a0d940a58079041a16940d0829f0ba2423472e429f82b20d82148c1cb1cdd068646f81951255064600e807501660a3c0c8825904ea0a4414f81a085230a14003801d014202cc1488e53010a0a82148c19104ea02cc03a8007003a0284037820d11b6226c48188fb0546243462a82a709b61acc13e8a7510a1083611880788343001c00e80a100de23e448d889f12262374492808502760b5426d81ed0d661b448bb81a70e9106460598075000e0074050806f02962c54148820f0426064403c80850462248c48d89131cfe2302042c14b010a394203cc14b00f23a520c8c8db1136240c47d88f9117a242c09d82d509b6096c1538c15026f45dc0924115821e4a0c0b640b3803a02cc08a82170321045600e80b3018201d400380a100de045444d890311fa0b5410682a3034204dc12c825b162a0382151c06f11b607ac0fa81f9052222f4485839d031231f2106c01d120623f40608b4f003e0fd41f9820d021e06f41b28ffb0543169482d420d803a030400380a10ca630941ce821318fa06ec0158add01c1068646d82a7032300ac0704137803a226c26d813b003e18d42f9891109ca2e54329865b0bee06f44878909121a23fc35884b907fe11d43a84115803a02cc0608075169e01bc00f814b0c6a07441698137022a22ac44b81ed032222540ac825d19663f547bd83ed07e2069c7e785f306ca))) (q (ReplayFast.packedGroup 6 0x1d141498a3b0fa103e627c80c500b6020c28a857b0d3a052c4f5801d00da40ec0bb40ab829613e406289eb00b6020c00e806d207614542bd869d04ae00c40fb405b80a601bc00e801f000e016c05580c509ca05b407c80a105c20a1a07cc14b03ca236c61281ab1ca10316029803100de007400185110296001c11f80c5081a104401c8547013602ec0f288bc818b144400380c50142026c6838365050e02e405a854705de03e445d84c1013d03e628a8007077221d4288854700060d3c07c88c912e625e42b3809e81f314442a3844f0ab2281c4b183cf1e2503160a581e503d902ae02d805300de007400185110296001c28a80ab047e105c209840f01360d3c1dc81e500bd02ae02d805300de007400f800709f2132427291df0b36236c44d80a1120624440f5821305ba209c20181250e221b2c055804b02a1016e00e801f0296001c28a805b018a103c11f8d9109ca05b41338061077a0b8464c820701360782062c05b077e00c4026801d003e10fc28880070a2a0a844f5857b047e1a74206841106ca068c2a3809b08c606e462d82151a8639e42878e6c80b71594018806f003a007c0018511000e145406280a7013603e415089eb0af608fc0de83fb06ca02e405a834f0a8e118c0c881b903d2194402d81a1147623920f4c04d003e144428a91b90cc906e613a852c834314442a38565009a01bc00e85150626199420f82750ba63d1c3168559112e23a447188ef11e604ec26d847513410646037801d0ca6196c2f585110a8e000c1a7851511ca23244b5897311521f544b88977195a275c35a901109b63c4c25c87d706d61e9207cc007003a031405081df0136029c2b2801f0c6a105c2bc823f0992137c07c823d04ea082a062c031003e052c28a80c5047e05b4150806103130b8456640c580de14540038565003a000c0a583fb018a27ac2bd857f0d3a40ec09c81e104ae01ec0f58151112e23a441288e511be136c1fb82d50e2204920a8c1ab1561031600380030a2210ac20984170b1e0d941a7807b016706240d58093829622ec47180930ffe2cea02fc003000e01ec46d890104f2209a029c03100de007400f80030a22001c28a81bf00be028402980610b0615fc11f86970856104c20b840f06ca0d3c03d83b90165014e003801d037e028402f803100de007c28a8085018a08fc26f84e5021e03e41de81510322309474081ab11d2014c472419181f2000c003859b060e2cbc08f81b882a30134003801d037e028428883db152e054419b8e87184a49142cb83150a7608d42ee41518006144488a85c90a9237ac10a817c818b001c00e81bf0142017c042803100de007c21f80030a220314207840d0822151c01c80bb0dd5031604280030a22052c00385150772031403d80bf082a105c1b2834f050606ac0a840c5810a06fc0018511015e03141a7838d071607541b4878902f902ce0c4806f029606ac05988bb1a7e05bc72e41899c8e2ac47248d3706de238a059c06f029606ac51888bb1b7e05bc261405f837e007400f851500be018411f806d8a2a15fc20b80c080c313942c1405f80ea01bc00e81ab112e022c474403180de007400f80070a2a18d40b5805f00c206fc03684f90992137c272816d01420ef41428bdd184a02cc060820f019600c41b2814f80ea052c0e48fd51f9e06ac1f688e88167052c0428e63187a06ac0e381c1033623dc398822d029d01b603081bf00be00740a58007038601b456c80b31d0e072c72f40b3800e2b640a58c1680eb07440a58074815f06fc04280c5016606c447283cd079e39aa036c06d003a01840df823f038601bc02f801f0006001c0578369037a1034060807b010a0314059856b11d2189c028896a818b3a045188148815f01b400e8061037e08fc0e1804d00de017c06281890ab202bc0df80c1011610444544189803a01bc026805f00c208fc03680c5037e06240608411103d062602f801d00c206fc11f81c3010a0134037806d035603161b281bf0386225c47188e9011615ac7408e7b018a104441281151cde316c743411586de0db455040c5800614441a788e5078e39ba036c01d00c206fc11f81c300de017c00185110296001c03680c5022a334420b834f06ca030403d8085035623944748fd90396174208ac1bf038622cc4788981011602ba062c1bf0386103c20888f1018202be0d5808480db013411f8061003a007c288814b000e2b6412d840f081a10441e988b313020d9423185e1151a35f441f89ad031a17dc2334061809a007400f80070a2a01840368ad9077a127c11f80af05ee242a057c9030b0a08fc44d80030296001c28a83b9081a10441b288270182118c546818f002a00dc4e680d30dce23ec8bb8ce280db0074030889b00de236c02f801f0c6a031427c84c909ca240c48882dd17ba242c61281f908021a4c40986cb0fa6163429181910296063c00a80f909f20f7c02580af104e083c036818d060a06e2062c06f00c2236c02f801d047e03142088417034103160e188db018a103448180c106ca06ac7288e4b07d63922062c82711b6000c288814b000e01ec4808279069e0e341c5818e80c3017c00e814b000e0794101807903c60b840b68cf5047d017e0308565003a007c00385150c6a160c2bd82030b12031411f84c909be05b407c8267054e0b8411e86710106) (q (ReplayFast.packedGroup 6 0x2b6c81d872b0af5156e00e823b128e145447e85831496022c71f4559803a33da2abc01d10c115560a58f32853700740038515077a0a6c2588b271951141661280c11a890a6e28a8007077a0ee400185110932141411f8d130536103c2088365006e15542a384f30296167c6ab8d511a22353a2aac003006e0074288814b08c21f942a1868504ea444c1838cc50d52152e060853d984a38b2282c515000e0ef424c85048a732f544984535836e2382299c99d06ae25a2154c51105510cb64808905065a23fa296c903120e0d5c47f414d829a2a22295c01d0cf114860018511222a0d4c23e829a8a1f007451a4507805e0362282c7a9089236b2039c37321aa01ca27ac1a90d7d13b62ff8b730c0913463d990ad23cd130e209823e85cb0b9435443b58a9e0ed225dc01100fd12e61c5834a895f07440e58e5c8957114c099831a893f105c04e449789ee10e20c2c01d03090cfe19f80dc836b2ab40da40cd9a7e07246c34069841e10440348025019911d604b91d688e310b41f14467851a3d4a163c1b7058d118e0d7878688c3052c0c744559a262be2227c1bf0c190e361c6834e888734547e1430988aa0c2454c443b8a160fd4958440b8392488c08290910e520b3c84383ad075212dc38a4409963a35c420481751f8906660cc836506ce11f42a7840707690f3e1e7840a858f00ac1634199833244b42df8367008e2c921fec6a703c2160a1f1c499047d0b0e1468f44833317041b2836706d210ec22183fd0e1a066439b875b06620f3c6ed4199803a0b0c23e854f033206fc2bf841307c50ff62e0831d07fa2be2221c365003a10ec2e082c3169e1a1c57c8f3c887b00745c8443b8a9e17041b3843b244e0d9423e91a507c708fc1f184df076910ee1b2836708fa153c21d90710ce21a6c11f443b8a42271a205d0cb183110260b78d70880f0d941b3845d05350ff61b283370d0e0d921fcc7b507e306a438f910887cb05dc3df8bd287bf17fc2e191c687a309b4072427f840640da104c20904fd0ede02283b7230e028409984b0879706ac8d8425b84b6472c90243b182ea0dcc2999204874f168c8e343a1884645421cdd065078e4432152c41d08420ca428d8cb5173e0a9430d842f0aee1b4c1c9854287330fd48d68bbc870b09241c0c28d02090dde0238ad886d7493c54b843f09222dc21b0c5a9238d0d4600e90ea868f10941b5833285f72e044f8400d801a0bea1a0c4811b210cbe2348d18865722fc45e800a8247136c09140679096286c03391628643010c0504319804e1054066428f84e20a3a189c5a70f690c061e781b1062e27c217fd0a924450bee193916885ef0fcc0e890c885e7143494242018a3e1474288866f09fe0802161c55117890aee91c808e855f06ac1e142ab87e60f0a154c54917ce150a153cbe10a850a4615382911cb10a9e0e481d11f8d0a9630d8b9f0c060bac55b42a38462096a150c5910a890a4e24186d2851f080c3aa427984aa0372133c36d19fe46d212dc17502a5092e23986ec845b004465d420b84be092a100c32318d103f615280fc83fb0b745d241f984c62d7a0fbc473068d07b627c83988237108c08d41e9901225820dcc4031bc906b60258a30834b0c9c5ec41a18b522eaa0c8c485198d06260088c1a82ef146c5d0416d8c36146c2eb82bf1741043e0db820924b503e63da86c5039d03160e483ed02b643c41d4409383561c74909406f88fe08fa030c1b10e45016e20883df07b601a488a404d85da0b9c06b403184be09b449d401f82963c4c3d08de8803b013400f803108fe144423d85d70cee177403784f708fa000c27f87530902007428a836500b601840418093018a152429b839d01f215fc15540f98a22152446d88ff0bca22f2062c093003e00740378031009a11fc288847b0bba175c33b805b08fa13fc0a5851504ee083c0c6823d0a862f7434e85828127007c018801d00de013423f851108f617742eb867700b60184041903b0eca05ca030c01f003a01bc018804d09ee11fc288847b0bba175c334867700b611f427f84810a2a01842a18549185a08445ee823d0d3a160c395817280c308ac00185110ea610fc030853704ee1a62030c3650296001c0c78061014206fc3318f47042a052c0c78365012622ec47188eb1e260c846f4409386ca052c0d58f951af23de47c481ad034a0dbc453895b10ba050c26d8a7480c3052c0c7839d012608540d58e4e80b711f41b284f70006144427f8753090211fc0a58007013600dc17a818f09e6014c0608093035634da029d03b046900c6037801d00061444003805b00a600c40308417082601ec1b2834f015703140d780aa818b225c4748087104902ae28a8007077232b45038d1b07da25aa030c05300b6020c00e801f0a2a08fc0b6806d00c207f4060406d82960622018c05300b6020c018804d003a007c288814b000e14542078d91047e0ef4272810f02da0f6c6f5806d073a0624060406d838a0e442e4854880a7016c0418053006201bc00e801f0296145431a806d047e139415081e5117a226c481890b018230944888c37080214e440987d32022163447f85230a4e027c486802f04ea14b42fd830080db016c041806f003a007c001814b000e145427c80c500da27ac2bd903b15b61a740f0899104ae02ac206807b01f20e14374811f074e) (ReplayFast.packedGroup 6 0x252c104868102963d24799815f0e4e1cf4105823f0a4a251c20983571285082e0c8801d0c3a2d444ee822884131a0403c851503f306fc2c1419180f2007428a81911452160c00e823b0322021c4a38097105a100c0418003000e07e43cc877f01ee160413a88c512a207ec40341f9803a08ec0c88087128e28a44aa80790aca020c49581f9041208fc1d989430416252c34a8bf500b1082e00e823b032228a44aa82d70006001c068820b0b01082600e823b032228a44aa82d7010e251c04b882d0806050426c80790a2a15ec35785650106001c209840f12860ee44a28577129a12dc4d0832f08ee252c068885883f306440e1c133010d064600e823b032225540d98cdd09ca2d820d9c0070142021a0c8c007010e0284003801d0476000c4ed80870106052c0e1819112561eec38786f70e260b74357813b00f20b9c5b081d904ae2f2c069830d04ea09bc462858112a2245423c83d103f226bc00b88e1110220b403581b28323001c00e823b0006276c16e84dd0d0201e42b28087010614542f885e90f76252c4a8871308fe09d440a82ad047e137c0c841c3800e007411d800313b60b7426e80790aca021c0418ba680f3021c03c81c3015a03720e1c01d0476070c10486a512aa01e44a582d30c5217c413a877f12550b4e0e1801d04121a9411d8947010e04c47b489551496159c054894e8413021c0998079041203720e1c079010e001c0e182090c0a13a435182870141082604381330159070e2f0801d0476251c03c80870106000c0a580070382255430285ff015a0ba40678581038611d43e280a9105a231401a894f002e159c6c68d7b02e22a820e1c01d0476021c0e0895500f2252c4a384d30106001c47e809d14960b6c87388130f0601644a18415091208fa0e0c01d000e1aa45748cbc834f121c53f41598d6608c41178a6881bf052c90740ad800e0284173828680f3007411d807909ca255427380df11fa0a1c18384f9128e02b42b3859b129d02b600e823b01be23f403c84e7050e0b9c495830509ca2554003800313b60b7426f84c9010e020c30f819080f3007411d80df11fa021c2888ae912aa056411f8947015a105c20a80b9129e01e42b388c50a8e027a056c01d0476251c06f88fd15d2255404380830006001c04d882d026202b406880a90a6e23142c0894f002e159c5508523013d056600e823b01be23f457489550006001c240858102b224ac16b820a82b3007411d80df11fa0b9c06a828681bf021c00381bf01be035405040df837e021c00e823b01be216406881c281bf007411d892b05a606fc04380df027e097c06b8c2f02622ebc4aa86af041608fc1a08397096609240ac894d118a133c1bd84590c023c9c0e581c121ce205c39a829d034e0824470437b83963da2105c01d0476052c232844b089a11ec23f847d0a4225444a185e904163d447a1825f06de0db41bd420b84163f241b78fd2872f007411d81bf02962b2479a4341800e145435e841101390a862d58a8e8537113412b4247803a052c5cb405382962b6c0294087810e0a3400e8eb282d314cc2b6852c824716240018b9b072e00e2043c29b003a08ec0038515128e048c1dc83bd010e23f41508341048e0f540b485348683007411d89470246001c28a83bd010e23f4001849909c2138c2c18a4b13b6022c7434247803a12c43d4823e82d3067c1b380070a2a0ee41ea8411081a05a412342a186820f5420881b7105a23840b4c08902a1021e28a800702460ef41dc801d0476251c14d814b03ca2b6c60588e1010e15ec0b4840f0681021e003801d0476000c5fc89db09c20bbc25881390f5220b42e6808702a105a6003851502460ef45fc82a0824700742c881230966156427081690543158c06e41698246007425984e10ab20d9c003823b000616444ed89470a2a23f42c184bc8247001c00e823b000616444ed894705362534150848102461394280823f098623f4045855b0d4a1aa42fb8305060e12bc1d2894514f6103c208840d02d201f2257c14b095e3a022adc481047e000c288814b0a2a15fc6118685081e104c462842b0ffe0d3c1b289431676350a261c4e5000e000c4ed8947003a052c0f2903b0af233741778565129e17dc09c889112a216cc2cb882c8247007411d8947000e000c2c889db09b6052c4aa855b05ba079481d85630aca24ac0c888150e26048a0c8c01d047625340a5869321ce18e42f082490bd2254c79989510322107a091c2dd02450a86003801d0476000c2c889db01ba0a842b1855a8543167c00e823b128e252c21083671e920d5c4a1829b0b22037413980070006276c288814b0bf2254426181e515b61ab45bb872b02c2159441682a1129e165e46280870ffe149c55044c38b3e0a6c00e823b128e252c21083671e920d5c4a1848b0aaa145447e81cb0b2e15fc34f84c28b3f0a6c2c880dd04e6001c00e823b0006276c0a58b6104ae0bac2ad4591803a08ec2bb829b24fa1a2c4aa894701a2033c1b3894b0c0a24ac7a485f11c820fb47ab429b803a08ec0a585150b2201342c1829b128e23f45258f350b2f072471f4577803a138c259404d829614540f2804d17f90a6e2c8829b0a2a15dc2c1856a8b230074345858d81b2140406b4577803a052c1468f591e72390c0e583f3120515ae00e828d1ed5158e0a5851503ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee287805882b3016400e828d1ec9055e02c801d180904de04b80a7010e01e40ec814b031a09c413e80db026e08fc0a580a7010e01e40ec8097031a09c4230847d107e192c11141378296029c043807903b2025c0c6827d04e211840b581bf0322016400e8003109e02e4233803702b6036c1b492250e51025e053808700f2077c0df819100b2007404b816b026e08fc31191a50d4e119c0ad87290ece055c2fc85410c3617dc29c821717b5055e2c7801d0a2207a42a1827106d249bc19d4137812e05ac053808700f2077c02c801d026e0d9423381570af216240ac8bcb02f614e410b8c2b034e036a0bdc01d014e06fc0c8815b208a11248168c8482b311342ff4157803a144428a857b0a8618843534137803a1454244853f072a11f42bd828f0675025e02c8511012e09d42d981fb0a91025e053808700f2077c0ec81bf00b200740018007047a04dc04b8157047e163c6398c83081a0da41618af1079e28220abc0a7010e077c288814b02ae152423f8621091a095c06d415789120ecc23e831f0efe15e42ff4137814e021c03c81df0a22052c003809b02ae08fc09b8257089a188406c848b0a91055e20a8c72826f029c09b847f0c422d8209bc51102ad01e605380870a22001c09b82070152042c18282e70136105c63e823f00f205640abc549037a037209bc0a7026e0a1c1838305010e070402c856b032200740a5828d146a055c0c68f6502e204c20abc0a7026e0a1c1828007010e026c056815702b32b1c06b4157810e1444003854502b2151a09bc087038201642b580a7003a0bb450b84c1051a2802098c8d311b2159c46540a780b2021c0038515014e02842bf81c30ad6070461240a7810e00740038515014e04dc0ab823f014204c40cb817b0b060cec06781ff091e082c1db82088417016400e836708ce10bc0158c2b051a288451a420980b2065c0438007014215dc210855683ff021c02c8157014e07ee11f8b690aad05ee0c88059003a065c0038087013a084c05180a1014e055c11f81370a2215ac0e08c7d0bfe07ac2a483690766120c1ca82410efe09bc2ee81b302f626f20f5c0f701b603b456341c7857e0bf20d9c20d1251065e02c8087014e055c11f84490aad0646123805882f7051451a4157810e001c0e180a0826f021c0d9813300b2021c053823f090a11fc20e8556814f001c24f407988fe13ba02cc087003a01e40c880a7032e1a7c350805912da08fc22685d5067501660c88079032e1a8434f801d0476029c4958565010e020c00385150af207644a786b5026e0cec13a823d053a071c2ea8157012e08fc416814100b207ac462825d0e9a09140bd8529128610341dc8577084215520bdc01d0476029c4958079010e07640c881970d421a7c09b833b04ea08f414e8579129e1ad40e38157012e20b40a080830aca07ac462873b0fae1f64377817b145e012c0d4853483d7052c0c691130a4625fa02cc01d0476021c0e38097105a064403c81970d3e029c35081370676175411f8157128e252c2698579129e10042b280830f060fdc02c8b2a838f007411d8079032e251c09b894b09a6064434f80a70d420cec4958565010e020c001800713b60b5409287110f0601644a181598912341c11f4137803a08ec03c8197128e15e44a781910d3e029c49585e1010e020c00180070bee2544130815913b6026c26d82d5037a250c56081370fcd056600e823b014e24ac0c881970bee25441308079128e15e44a78401037e178404380830006001c51f8157012e0344416856f0b021c2c2aa84791e4e09140ac8c7e832f007411d80a7125606442f080790aca021c00180070a2a255430286010d5e082416b827511fa07640ef823d053a065c04b80d1105a16044a3857b21d21624462856f04be205c0fd8734832f007411d8955014e064449582d70bc201e42b280870106000c00389db09ba439c4a388150e26338a053c1910bc201e42b280870106007411d8003000e029c17c81c712a2065c28080d512aa276c26e8ba6838f064400e823b0bf2082c4aa4197803a08ec4a3819100f2181c2ff869f129611ac05385e10aca021c0418007049e09644a1819702ae0364683848b047d065e0f5814b0a2a23f42bf81ef118a14fc0c6415780f2021c00e823b0af2025c4a781ff1059029e0c885e100f2159400e823b0006001c15689550a0217e44a5895102ae033c2c0824f014e15e44a3894f0802065c291852704fe2312053c26d027e1acc235819100f21a8434f85e10aca021c041801d047623f44b6823f128e029c269823d053a09644a18b690aaa11040e387350f250966269835700b21e3c2224157803a08ec0c882ad12aa17e44a88501129611ac043800704b2036405081910bc201e42b28087003a08ec0038579128e026c4a78ac7080223144e8852702ad0966003801d0476000c4ed8191055a25542fc89510a02252c2f080790aca021c041825904e609c42c088c505a60b6447e8579128e253c200846c85a7135c092870f0dee1e6a156c1910bc201e42b280870106007411d8003000e1a0410585ff01aa276c26e82ac841701e4043801d047609040c885e10aca020c00180070bf6252c26a820b0266276c156c2dd174d082e3408079003a001c28a820b08421074259848507720f8c207857a841701e41b3801d0476) (ReplayFast.packedGroup 6 0x3944de86f9123623e441486cb037107a609a81d901aa0d9c01885110bb204f4051824f0bc20164095823f08ca049c1748003029604cc677821102f2005401b85230192012c08b80f715ba099462380e50e02315a07bcc2b1236249448b826d07fe1db2051c05903b204ac11f813501aa049c018801d0006144428a8a2901ee1dfc026831500f209bc2c185d90146120c2a4803b03861674612809e826b07640188059003a04ac09380db047e10fc23d844d08961484514804d0269077e00e814b1daa3c7471783851e3504d628885d7005602a450a8ef31d863b9478d821b026901ae160806b178d076602c801d000e0764081810902870adc0a141d98062144406c84df0d7208fc2eb802b0152112478441c380560d9c40241c189be336a0cbc01d0296347c69b8d471a72350c0d4817102e70a348d840c780b2031c7e5832082870a5416f80d681db01640038c1c81c734bc6bc8d9703524512043c481019e180a018c01d0382077c02c8007006243f40834031838203b402c8127032e0afc187801d0a2a13ec0e0803101c61aa40a1823f0d4e03b42f0846503be14440a581e1089a15fc30180cf0cf241342d685dd052615240998015010d03b60ef8059000e040400e90fc81c713a427081d8806307040ef814300b2007428a817301c6180407681e9087e139c290823f08fa12041b28127009a160c01881c31ce23fac7f98ff1051a0e620e1c14301c6180428a81e902e6139c11f848100b20704076847d024e01342c1844903be00c4813814301c618040f4843f02e6139c076823f08fa0d9402c81c10902049c28a804d0b060074224902d03be00c40e18c2503f6072c19641fb8a2a07a40b984e7047e120402c814308fa049c0268583055237aa0e1c14b1fa6399c54f8fe4806314542c1801d0296070c01881ff04920a347f381d11cd100c600e893110ae24ec49f8933125a0ffc01886b309b2092c87e887e83d3038c0b9805902560b22076c0e302e60164102812b0561038e0b981c103be050c02c801d000607ec186827104e609bc0f4867b040a04ac093804d047e10cc2328483085e00ec07684f301c50816273874283f7052c12b80d50bfd07a600e8511061a09bc2ee867a82e707040ef814300b20074288814b000e0404162867b03f608fc0f487430bba05cc137829a82e705cc0f441ff92a217a44aa41fb838207640a184df03d317fc06f80dc83bf007452641d980b20074003810302120b1414a41c785be30ba0e1c911121a17a447d41c1803a0c0c33e41a780b204ac00e814b000e0a5412b8ce90211065e00e867c828700740a1867c832b38b40c8c14b01c23eac62a81c91da505ee02c80070a2a2fea0acc3491cdd055e05680d6828b0164003812f0135050e29580590296001c16282b90202041c2718c58803f14542be837506de401c00f929e826f14542be85110a8e231c2b4809e80a320a446e80511231046e0db8bc28153046c054891c826b052c42d8e2f03923b52099c2710df904c648a819511f1038e28885491b4e052c0f880e31a6e07246b740e38a2215241b1801d0296038c59d817118ca250a071c8cf11aa212c46088d90462179c0714125813e36ac7f6897d200d03b627f831501da294208cc5110a86000c0a5821500723ecc7f08fef201636bc0b7897c81fb0c1c187829481cf071c11a40a7803a0acc14a40a38146029c054c11b15ae16e44c740a78a22177405385ff0a2217744a586291e35029e00e828d1e39028e48f8915123a23e45848929124e046c16684bf01f9025e14682a0803323fc4288019104d021e42480e7180223ca03cc01d060a0c3414a4059814e016400e80030a22052c03c809706ca119c05182e70152021c22f80d31796095c01d827502ae15241b98158810f029c003808700f204cc04d8205014602b41738059003a025c1b2846702f6064411d80d916c209cc34f8ac7047a30ec0b8816f02b2055c5cf80b10cf2046416340a9810e028c03c8133015a15941208059003a025c1b284670992029c0df81910106229c4ad8143059e049421f871316c220542f0869f21d214ca051c05900f2021c09980dd08a6155a04bc07902f6064402c8087003a001c1b4809702e205bc0ac815707220b0c0518241026630bc017809a8147064405381bf00b2057c394875b0666108c5ad8556812f01e40538087000e025c051828f02662a2a051c097014e080c0518c2f00f1028e13e89f2812f01e40c88059010e020c4658135015215940e18895059e025c120824919c61c4c06e881509ca43a446c4097800e021c03c81c30136028c09a809706d213dc0bd80a7037e064402c801d080e119c0a18145087e141c0ab40a980f2029c02c856b050e02a42748130826b232c03c80a703220164043808306060c1418381df05ce04d4177856b1186225409882170492090c671864711821c3c291853b046e1fac46a85ad0c25025e46480070a2a0ee446580790992029c02c808701060074145828d1eb20e9446885590aee1384143889511b215946658ba31e2101e60bd819100b200740038515012e04dc0ac8171119601e414681a7077223242598f59074a234203cc191012e05640bd8171026e029c043807903be016400e80030a220d94463846706da0dcc61d82c3032e055a0d3c059081a07ea0cbc1a30ea5)) (q (ReplayFast.packedGroup 6 0x20c223806e8107016c01a851500fa2d8406e858305d6037a03ec059003a052c28a812b02520ff2037c5110a92016c1b38035000a00740a581e50b3a01f408c8a29019e043202dc0350a2a0014240823f09ca137c273801d00b2001c08481830b06016c060806d0b3614f202dc005090208fc01a84df09ce007402c80070212060c28a84e50b06016c03c8103056e08d40368511019603240358ac7045a117c229859b166a30940c8806f1ca1016e0028481047e137c273801d00b2001c084818300da00d402d87ed0181016e0028481047e137c2738059000e042403c80ef006a0014240823f08ba145427284df09ce007402c80070212060c2c1817b01ca114c02d807902060adc11a80310a2201bc21c84370bb20e44140406f80b20014240823f09ce001c26f810900f2040c15b82350a2a139400e81830b0600d401885110bbe32e457580a903663a5202dc0050902341201ac00500b200740038035090208fc27384df0642014e0c18108806b001402c8035091608fc0978145005e0cfa01ac00500620164003806f006a09d4246823f099203b4097814502120c8456384e116c20164190806b0106178430280ad0eca159414e82bd00b61ac405180b700a6229c4b489430c7607f201ac06f000a016400380350c0617fc1399135024e461c19c84e102021d9411f811701d6031a01ac059000e021c01a812d014100d604382e70069021e002803504e61dfc06f406f80de035406c406f80de001402c801d000e0284097823f01c6021c51440e380f201642ff86571695036603682e102160a1a06ac06f00da01e4002803100b200742888b4b024e461c5b083390cba060c2ff8ac70bb213842bc8547047e03ac05dc4a3038501be0368079010600140188059003a123411f84c9027204bc2c4832105c20a1c2bc8ca7052a159414e82b5006a195c2f0805b0d62028c05b8053122e229c4b488c700de238a05bc9871156246c465806f11d1028e457899d123e23b4467806f8276048416e826303ea48b202dc98512ce266c029c46904b100d65a58058800b016400280f7006a16240298139047e11fc4e24053800a09d407b806d00b2001c029847f00de08fc2738103052e30ba029c035000a052c13a80f700da06342a0805301ee0b8c06c405381ee01b4001814b000a09d401a818b006e032428a8059003a144400382950a060adc03f80d901fe0ef41ed805b00a604ac219406d803a03f201ac0f701460014018803500da08fc23f848501b2000c01d8059003a03cc07f8a0b020d01b607b800504ea04cc07b800500b20074071806d0642039c0c1406d81c603540018035007603dc05b806d073a13cc0608d40816f001413a80e301aa05ec27b8003006a00ec07b8031003a14440038547190218cc05b8295014e0c3c15b82b50bbe032c03b8bb301f502de0018035007603dc18382df019602ec22d4035800a122411f8035016e04d430d80d501463c2209cc059003a1454097832105c2060c5708286826b0014244823f01ee09d4099c657185d02de244823f04ea18c4378839e806b0014244823f01ee09d40188003006a04cc31886330de2360c05b81c7003a14440038295014e0c3c15b82b50bbe314419b84ba816f0014244823f0266038c07b8059003a052c28a8321016e0b840c181e309c219c2099c005091208fc07b8059003a052c28a853b072204cc0978321016e0b840c18ae103c504ce0028489047e05ec07b801d0266071c14a41338006001c18782b7056a2c2c62840f78266016400380f70212001413a8003025608fc244847f006e1a6401d862103d504ce02c800701ee0424051800504ea052c0999113031e080c107809d025608fc312862103bd04ce02c800701ee042439780f7000a11fc210848906ca13dc02c8007021209d400e8515226a036c339877f0ac6187431085830056070c49781b3013d03de051800504ea00c403780f709c608fc244848510221dfc30e862100561a6423081078a22052c2ef810703863b540b78ec2820f14442ef8d5a81ef0014073c0d900df137c03740e59ca202147258e4907d6240a051c005014616b402940e38256016206ac45100b1028e2d680050062007406a802b01c6249c42a891d08e612fc786866d051a2454072887d02221bfc3c580e70146097c0fb40e7923609d42ae8657123e1784269844081cb016400e80f30285038e00280d50b5a277206ac059083e1274037841c8147244c49e85bd1265014e13a848500a608fc655843880a70164242823f093a10e2002c13503b200c428880d50146093c00285d7083a039c0548f08800b00740ec813505d2016409580d5014617fc354824f0bc208fc232812700620a7c00385150846120c072802b0e8a19740298c97148616b4219842f0afe041c25683b9077e038c00a80050d32148c099861110ce218c42e886f01ee210a099c29f1306223c4cc8965136203de26984c7176d038e32e822b003a000c003813305ea0e7459084f3032e038c0f881c906fa319447040e5826a028c12785e100b20764095823f08ca03541b3812705d200c400185110296176409e80e515b604e43958161006e13cc10a89bd01ed039609a81d901aa0d9c01885110bb204f400e82e900b204ac05185ff0d5208fc2328127000614542bf81e90076070c1ce826907de) (q (ReplayFast.packedGroup 6 0x1c28a83b9000a052c0298d07005e01f40f280c1010714f401a800509f2016400e80070d4a1aa417282530212037422c84ac80fb016400e80030296001c28a857b0afe2b6c1778295157e0404890811e80a7001c28a83b9000a106405c802d00a615ec2bf82ef0345014e2888547029601ec14880531302256c4658529101605f2029c07b0a22151c1b2805300fa231c44a836d011601ba03ec14b03ca0d9403e88a70466022c731817101c901f61b6852900de022c459407b82960794288854706ca240c48588ff117a14a4029cab900a6404c1f6900680a70fd41f98ff6807f001c28a83b9000a016400185110296104c2158417069e05e404d858f03ca043c0609121010d007e01a800509fe13e402c801d000e145403e801f081e0ee401f8459095a028a01fc0070a2a001420783b9007e105c04d85110006104c1a7836501a613e402c801d0296014c2c7859318460ff43b7912101560d940594053800e14541dc809b0a22000c1a78365087e00740a581e5179e030407280a9000e14541dc8365029607942888003069e24840298903065a17441248e7080a70d940a584af00de075403d8290807f001427c801d219a001427f8059000e028a00fc035000a016400380ad003e0f4c1ec803f1089007e029814b0106079401a8005015a104406084ff080e103427c8059000e007c084803f0b9a06dc0a888db11c62094478828300de0454148401f8296079400284f9003a144403682e519ce30942a381371a8a007c73740ad806a001427f8059000e14541dc803f0147042403c80ee807f014c0a5808303ca001403e80d3087e00d427c801d00061444256912d0836116401f8bcf184a028c06080e50153398c6a28e7b02b23a5a051c0050a2210540bf827505022b1c2a34083806a001402c918706720a1c06c80b506061d1a029c07d006a001427c8059003a001c28a857b0afe0bbc353845901060ce420883b9095a014a041c5150afe001427f903b01dd01f601a800509fe0cfa03dc3eb06de256a037c27b1cf5016e10a8367023a30ec73c4035800a13fc01a80f5006a03440678cfb00b204a4093814b03c200d467380d106ce033c002801d145201f402d806f1cce398c7348e5b0d0630944c3841302d101be02c8127019e034401a814b19ce04a40f0801d145201f402d806f00ed016e02d806f00f607244888c9d11f501ee6da8a131f6d01be1b38005000e1454612892103a2104c20789111206241c29683b907e617c47fe405b86ce001402d8c251242104c1248e7d039614b202dcd451d2e39440b78249118500d6068836700b204a40678127000a052c07480350c0a016c0f0807d047a01bc08682810f1a0e4c612807700f639ec124853880f70d9c77881c90a5901de0a58ed280df0d9c00280030296001c78b8c250b0a104c2158417081e05ac0bc8af1177601dc0e8806f0a5a3f4a03bc1b7000e14541dc83671cfa02bc296406f836e07442b98cad11b5016e3028005029614542cc857b03ca309402d8281021a3c5a02dc0050186000c0c38b0c806b001427c8059003a000c0a5851506761aa43c682cb0afe2b6c0f08abf0406068c2068031a24219f408d400580b2001402d806f00620374075872e8063145404180350ac6160c018830700ee166c6124077800e0014067805900620b7c080827300de0c0c11a80350106158c02d80eb047e13ac24e85150b0602dc060806b158e0642018c0350106158c02d836700de0014075823f00b2033c275849d0a2a160c13980310a22052c00382570bfe01dc080807b0146325c2ef84ed015204c40568add018214b456381d1032102de01a85150106158c2c18e2c814701ec0038005019e016403b810100b6020c0a5827304ae17fc01a856306ce01bc075823f02f614542c18031003a000c2888a4f148632841a985df0182048c0728c25014501ee0038005019e016403b810100b6020c0a5827304ae17fc01a856300de03ac11f84eb093a14542c184970c3601ec6508ded0a9501ee037800500b203ac11f805b0106033c275849d086e001c03b8101006a158c28a8583000602dc187811f017a01ec060833716ea14f205bc05b0106052c002827304ae17fc02c806f01d608fc06784eb093a125c2e7861b006a158c28a8583000602da03bc05b0106052c002827304ae17fc01a856300de03ac11f8059019e13ac24e85150b060074001806d052e197414a82b500ee125c30d80b7831a1aec612819480ef016c04185ff006a158c1b3806f000a03ac11f8059019e13ac24e85150b0609cc01885110bbe13b40e280a900ee2b1c05680e103222b740e8852c815b01bc00280eb047e05ec28a8083006a158c2c1805b06ce03945758c2b036639ea03bc06f000a03ac11f817b0062000c0038b9b00ee0f7408d40a9806a020c2b1806f000a033c28a8583003a14ec0178c2501823944051ce9916923a52041c00504e601bc02c800701d6033c11f84e10212040c036829680df01bc02d80050c16020c077408782a202bc46d408380b6021c00280310a2212342458082810f016c037860b14c60012037c05b000a01640378487010d01be02d800500b201bc2458087847e04ac19f406f80b60014018851100de0c1c1878315034e08fc246808394e615242eb80ba80df000c2889115006a00140a58ce70196) (ReplayFast.packedGroup 6 0x420a02dc05b1d4501de14691a880eb06ac6528aa880b700fc02d8f6f1e5a014e0d5805280df0f1c344406d84623aba02dc03f00b5019e2d085a71ed9016e753806700b62e347b083c70356468c5548641228d01ae0a6822880cf3c9c79785a724f1017e00185131e560fac2c581cb20a21dd201fc03f1d61016e2d48b5506c10166001832924ee08e48758f2a80a306ac429404f8b522c0201cc171007101365a98092807f29bc753403984922a2201bc16f1511008606d816b004100c6001832904aa0fa421086050062146201ac3df0063138432c84b2805f000c19482a5196a19645cf401f87622eb412d401d8ec241141af89e702b9006691983eb0ae9005e1b689f6801b000c006400b878e0c22003c4cb142100160058003800a016400185110296007c00c8413082e103c1b2834f006e0ce400b858f031e13cc017801d0062001c46388231196022469e836d1a75001e01880050032105c00f8003082600dc02c8339000e145420783b90296005c2c7818f09e600bc00e80cd0a220d3c1b2840916760f1c4ab4031805e00740028019082e007c209814b000600dc00b858f031e13cc02c833904d6362a017c01700b2001400c84170672007c2bc804c803b001400c8417003e104c0a58003006e005c2c7818f09e6001c28a840f077214441a78851117a240447f8b8b078e229200bc0070a2a001400c840f0772016420b8339003e000c20980370a220d3c1b2814b03ca005c00e84f3005e240c45e89ef0b2a06d402f402f83a2075200ec01700b2001400c84170672104c0a581e5005e007c00180370422444c138827700f224840d982171662251a00bc059000a006420b8339081e104c0a581e5005e007c00180370a220d3c00e80312242005c2c48211222609c413b830d00f2052433e8a0300a217647ec8a81014a2af200bc059000a006420b8339029607940038515081e0ee400f8003082600dc1b284f31a8a36846d2801707da20ca018c0050032105c003840f00062ab45118019803e001427f83fb00b2145c00185110296001c28a8031005e006420a841106ca0d3c1dc8035007e461c6128039033e01ac0db80bf031e027c092813700f6019c43b88c911a6232c46c821508ee04fc26286b509b20b6c13a86310bc2447a01cc031005e00fc6128019006a001c0028411003a000c0a5803900fe02fc87e818f013e14ba01fc0190062007c0a581e50caa055a01cc0050032007c018802f006a104401c8c7b013e13c201cc005003200c40178035082200740a5820f031a0c3401f4035800e1454002841107721054288814b0a8e150c0b5820f04ea062c05c80bf03ca30940a480351ca206b47404035829607940a4807709ea3b0200cc031005e007c00283fb00b200740a580070a2a15bc19c81e5184a00640cf80350a4600e4206838307260ee4027805b0182005c09488331046209c4208819107607cc0f784d905b609a43e690e322060a743498295051220b202dc01d1d32014e2d5828d228d005e00b8903117a30cc6d083ed1b49005e0a5808910c6232c00b81c91b19013e01880590672001400f814b03ca00bc6128019006a00e4003840d0006043a01cc0030a2200dc14c8546806b052c0f28003000e00d401b818f013e13cc41188cb065602246a24035833e052c0f2801d0006001c01a818f013e208c465832b011202140b98e98806b001c002840d0006043c63d40198062052c02c833903ca00bc612801f000a00740018035003200e42308037081a44840a4804f21fa2f0a01cc14b03ca00740018511007200dc2a18d451b1a36dc13a81c9051a062c03688fc80730014003851506d210341c1838b07260ee46d08d991a8a27dc6d2402f800a13e400e86a905e200ba00cc14b0062016419c81e5184a38b4018814b00b20ce40f28c25006a00540c7816b003e001427f80190072101c02983d5029d014e00c8075029607940a481b1014a209201cc07502960794002805900061064890838b02920c04148401982960794002805900060064413840d014a44840a440358062052c02c833903ca007c00284f9003a000c01a84f3007210348908151018204a43548c25132606c40528075104d00d600f800518f600c40a580590672079401a8129005e141201ac14b03ca001427c801d0d5230946a28d8d1af636dc14681c911fa315405388f88063001402c801d0006052c28a857b0afe0bbc0178035024e0b2c56d8abf006100fe33e8bc2807321344128017117500d600e800509f214542bd857f003e01640018511029610342088339006e1f942a384f3006a036c1208673042a016c6c583811b6100d60028411003e103402c83390a2a15fc0a58003006e1f9427985110a8e15ec00e84f919ba17dc22c82151b4d00be00f801d0b19007e00280030a2a00d400f80e9005e10342078411007200fc2bd857f05de224201fc03f000e00d4002802f0822026c27f8407081e103427c814b03ca030402985cd036e0544474889711b6238c4788ee905220db40374053800a00bc2088035000e026c0a581e50182103c041403f800a00bc2068003003e104401c8007006a026c27f8407081e13e402c801d0a22145488a83d307b206dc42284ad0836316c06e802b02c215fc06080e502a22bac46e402f803e00140018511071a00d400f80e9007e)))) (q (q (ReplayFast.packedGroup 6 0x4d2024c105026603f4896808b08c60122099c10501fa022c1fc912d1bb503f68968b451dbd00ce1d1803301f904161d1800a81fb44b46aa408987922a0a019c9b70065015e1138225020900ce8968133006604dc07e81390112015c0dd8fa880af44b402b902d168e2d441c4877102d60bea044d12d02763ebc2d58088827705c417d4139a25a37bc70981390376383209cc5ab0c6d03f689680fc826f0c94051800a806700cc09ad12d1d9d04c60d4819a806700cc09981310266002c192912d014602246ed4133a25a3b7a019c7b915da09540198642826344b4816912d173a44b400e8b451769046e0e5811a81d3049c0218087138a2d2c074802304ae0b9c04c412f896604b6093831a8143416c0df80a0825708e40c241298922313a092c1af14c1020e2d28082824706c486d4121821e376208fc1d106e10476146875e8237412496641198b5216ac74e411583a21342088c1bf06e1043e146878481130f248e8405590060f3460c808900a904362d485a51d35042e7c58aab1f1903fe2d487b481fb007475e40fb895202ea068c04d0175007600e80d101ea03ae25483290086049c04380b50176019404d40e38d6e171200ec0d101ea010c00e805f1aaa05bc0268ddb03522f8c1129286803b03ec76f80d301d6355477c816f01c63c1c1f3801d208a3ddc78540eb9aaa034c77c80eb0356051a07dc0f501f603f406880ff1bb5041e642822120b503fe05180b10f5d03f676f80f100ad03ee0698ef881ef4af43b387b681c70fac071929681eb034c00540f38b4a4072068c0d101a6002c0798e291b12116471840f381a216a406980811c4d03c60d48049844e087c02440578f6a142c36e871f0eb6421c02b40ed88b23bd2075cb7f1dd9039e22c8fea80af06a41e48c4f02aa015c19a8331096a08c4117811108de1c2421440e5a1621eca071d0b90f6d0386194835108b2142427e85b081bf10fc3b9841d20ee49ca06ec3c90eb9036e191820106a1036628e834a81ab003c05640d183560342030c1b1062e0182069c551064e031a068c9c9044a4822038c08700e202d2031c36f00c5033e2528a96819b183c18e842d08a61152065c343076903261f5908c817f16a42d58f6e80f310c403c403f8b52092417f403786de00da005c03f001600c4754403f807e02fa018c4590061031e11c803a817f3a7c00580938126014c7b740bd8e3a1cfc0a992010451024e75983130e3e1b1487c407b8c9a0eb2028c3eb0a1642343b3849a806f0d748dd876308461ddc915841e8017002c75040358a3e00ea00ed0450d2e15340fc815a80173aa400e800b006e014403d850908b210b421080350965020e89c82a280f7014401b801d00163a7c75581710646142422c842d084213b432c803b09fa2b9c12080c3151101d6000805f8646003c0024051806e272c005403589c213b200ec00b006e3a9c00e8e9f006a3d8405f8050806b3a7c00e809300be3abc2d2803480bf10c4041838b249e070420f4051a38e1ed484f86c5035601d439183bf1776359a00ec51d06463a9c1a8805100f6017c05e851d06460d4400e80c38b4a3aba00ecc851d4a007475640bd8c3610c40b68bd302ee08d405e826f0c01017e7ae805f1e9101ee0dd837f1ace3d740b7807a80a3147419183511e4e3cac1bf81cb1e4a00741f587330eea200c1d490ab1bc20efc3bc8011069e124c3e4400b801601447a280531e4501de829905900ed01460288ea8818316ac2d28f6c806b142422c8231084600d421040bf8b563d82001c003054902f6001864e8177000c3fa40b7800648fa05ac003145902ce00181a4815f000c18840ad800603c2055c003152102a60019068814f000c28940a3800646da04fc0031911024e00192108117000c87b4087800644aa03ec0032279019e0018cb480b3000c897404d80061ce201dc0030a3100e60d58038803b072c1f5803a80173aa400e80371d4e002c8968239009901467538ad5006d0136001832921d6013479d8f3f00fa3d02026c3c7009a05c40d58ab30ac20db42c38f4c809b3d8c0288f4a80173c8c79483c700163c941b68058803b0074754402f878e024c3ad908720ca0cc42c583ab084a109c1ff84cd0e2d007600e80371d4e00bc896823900060ca48758067078e06ac043804d1ecd021e42992610b4a3d3a017cf230472000c1e3832921d63cac0e5800b1e4a0fac7e1803b0ee9007601b8ea7005e3cf400e8f2680730f1c1f2842307364514334822b101d007601c8f49078e146c30d81ab10a60f947ae84230d2e16c48328601087e1d5c120801c8073000c19285131eba06ec0e58d670356273a017c0030a3600dc753832921d644b401c802f03563a940428d63086a35aa042c1ab02de2a54943402f88b200bc21040679e823cec02fc1cb07d61ecc02dc73300771f0c5e040398c363c8c7958f25078e017c1208b11088500de7508eb11d3e00fc02d80370072019c6429045049205740b88eaa8073016c01f8e9f006e16a401d80391eb500ee01f807f00b500de042803b072200da01dceb30626430c28e8037001e09240ae816b0a9232e401d40859d5210c40e2803681070d1467b924e806f16a46a48249006d01d6285908700ea0eaa03fd24f19ee2a5a03ec58707d6072c562407b83964a5c82387b280f3107c20e8491087e) (q (ReplayFast.packedGroup 6 0x4c055c43124d6002a014c0930132004c8968f911f4a00042d48185016e2d9c7c280fd001600a450240999a1e004a049c0190046024c8ec801900463aea00cc01900260ca42a980c6812716a42d590208033004c04c80190125028628f8431152e493c1d78b93069619f415f847d061a18c4684409d875e12e41f14099802644b4034c00100c900ce0198ef880cb03a47cb402f805e400a009c013162e3af2026c3f101b900b65f78bf10e9d004e75e8013001600b40d59187037e2c0a022ca6f1de900a60ee8b3f03b62daa009c029002500b62d48f0a80532d3c7544027a27200a2012c0e91f71008e0128bcc80273aa401180331df20d940558339004e0d941b380d70025008e77680230016011402681dd0c1a008c01640458046010c0938065205a3be4022849101420a340344045824e010c0224069819240a2032c043024e03ec12a8aed0446026a026c1270086008c0858045a26a04140818117024900b60ee8b3f23a6191401e880d0086049c08e8099009a00b44e2403da3a607740218193041e47da011cea9179a00940118f06804b01140ee80690615008e1938023015203ec0128022805335448f38eee804b0c9c5e6803d0922049c022833900ca04041428f0d0ff23c2a011c0e90046009405780450672274c1dc4025808a049c08484a101f6046c126809c8047049c2b28bcd0a1a2bfc8c3833903ae0c6404e80af017200940118bd10a8e00a40b389c5205a3214120843f0fc23b7c78685f51c221e8c811409d80e613fc0774069813a01a40b241098212040c15b812595fa0a5208ec109052e040a085c04d095a13dc1a64105824e010c3fe913481d3159407440fb824e095413c8aff19bd03a60008ebd225a3ae206bd07106ce112c6464013864e010c09380131a0e0702039c073230d02ee194813280f716942d58fbc80e316ac7d3404f865202a422c812d0a11013626f84ac8093072403d90c080030004760401980e2035a001c45904aa2bb48cf802a80030134001804907d60e8c75e80010176013c00c80e908b2362400540198746006400540e99caa391403d8134809f013402483a31d7a013c6458030809f000475e80490006013405d804f00023af4024804d000602ec74f801983a218d41f58d89087e0e6484184432466006416883c501d1013e0278e54817718d41f58e4703a202ec210843f0732420c221923300320b4425b80e98ec61c545a040bb874602d6254800a809b01240018ebd00020fac02683eb016a04fc284408788b22b0c576827905da0472026cf8f1c8e0a34085804d05ed01ee6fc800a80073af419481050152000c07d8e9e800701241d1800b1d7a041409280490002021c19483eb00f63b1c1468ec508b2142455289c50846121c24891bd2566327c0018f7880f702a41f585e101d210fc09a8f8100f6124405d413583964302043cebd0652021c08280a9009200a409a84911d8a16a40644105824a012475e8001027604141f5926b027f108c1c3413b8746002c1f583290276004c24883ad21061dd421f8761208a2d2c3db8241207e35ba009c087007a004a09dcec707d600ac09d8491075a1dd43b087b7027d04ee1948087007a04d619480ba8093012475d40fb865203ea024c0491d7a04d474f413988b22b0c5528bf904f104d62538aa5008e2b6405ac1431d8d0126024800d1d7a035c74f404980923aea02dc43f074100f6093803d226a02d415b8065052a0b8404c4049824a3af40008135027204ec0a38145051a08e47908d611c6a072c02483f5177a016c7944147812a129c5528148827704ec0a3814581a63cba09dc139008e129c56c8aa5027616ac14681450ebe395209dcf811cae015c09d413982720ca402280130009051e14685ab20823c8209ac1470056025409a81498292050e1468ec50286387a0a4cd811cae3efc1b785a90875051e74f8013015905160a18f831b79050e1fa8aaa8277360472b836f087504d609a81399d3e01c619484a700e104d60098bcc824b000475b40d78652129c05d407180e22ca2014c25515862bb406b881b0052094409381e681af0954576802901ad04766708180804309540108aec8237049c3d68b4a80f3104419c400180023b02026c491154900ae12a845919f9000608e800b023a3af409c800100f201340f2802b07d6387c75a81d115ea086408d840a809b000402681351d6a12442548a3d193d000609d800b0286017c000805d011637447618ebf0b4a04920a1c08b07d6352c70f8dd103a2029404786e10dbe1d8c3999233259a10fc6c48ec6827704ec005413f9afe01ee2d5828d0d0601ea09dc127009a0fac09a84910952420c763843f0b560a3403d82790d063b1209cc11d1d7504d619180ba823b3b0408e8ebd026e3a7a08ecebd023a147421e8135031242cc1c5847113f504d67618a3d0b4a1ed4362870d0335047609c813b00820f5c2d7813f0286169464287c3026a047470f41359f6a395c2c3813482873ef408f8e52827f00445e6413b9d7e3b0c386858702763a7c1dd8ec6827b147c27f838f0c4a0a9a077c0ef024e0d340f689bb01ad04ee1d3866b0abd04e67608eb501a63b1c0e58370826f129c54b413587ea2952099c045000903f628587670eb6099a039cfcb067101261fa81d300e500ce019912d1d7900ce0248033010a) (ReplayFast.packedGroup 6 0x147c015924f0862011421f926b1a6a007c01e85ab023200b4749403da0a641646dc8cf11c6500ae714801b800e00e4013801b007a0dac5f68239008e06140158b8e808f011c6c4843f249616a411383990105011e0158b8f00a235645358ee2807b001c00d8039004e00f402380650113014c78140659aa6016c76e4047808e2b642538031084210fc0298064810700ac78b40659e3200ac5c78a9e807b04dc218804524d63c0c2d58120805b186c2eb816d0cf9006e00d80531e19006e0138007007a006c31a8acf07da2c6c3da850b249642343728767099612dc55d8495011a11a42028795028200b43a787b7197d006e05b8f070036355201ec0271df208e46aa801b0129001e01e8007010600e40138e271c5e169411c80650111022e0158e9c8113169411891c70f62427c39e815302d638cc1468371045206fc0b140659b12061421f8379011100f6013803d000e01942d28bec811300ac0408f1680cb009c01c80070112019401581a080cb009c01c8007007a02240458d5b00ca3b92045c0391e3a022c0878dde8113362421f80890472089c0c283991e2902266c4843f153e08e40c28f1480ab16ac78e403d804e00e4003808304723bfc04985a51b120614010c43f153e3bf2003ce29004e00f402a83ed1e1208c476f8d5506de03dc84583c50782001c38e815302d62bb4785400786de1d9c36b875b210e0d6c1a38ae3075a10fc265800700421e2c6808d030e9d01560418ef8807b009c041803906463c2477c926307da08c402a8089007a1c7495e815502a606a40b58aed1c2100f6371908707520eb425b8ddb014a00f404640558b4a08c402a408d811e02340e6871480ab06ac04080e502aa06fc38e871b0db6421c82c80551586384204fc3f507da406204ac0b31e0d0226696803d1b51020e01c808306ee0224049c23103562d240aa802b213e0d8478f408986ee014c78e4083810602245a48f0c8113020c81589dd15a5020e193855104722992032c3ed06de449a00dc1ab039e044c032873100364152032c3f503a20aec0e740399c3a002c0138ea9007208e40598065010602242d5828d0ebe29ac6b540899ada04e405f8a6a810702cc1aa8beb012a1824756870d022501960328eb3051a3ab41cc843f249e3a8a032c0cd1d4500e67548027007208e475782310b4a10f4032854f1d660a3401e8d491b9e010403180bc80cb3acc146875f1d5900e67518eaf019a2d2475940338a9e00ea014c5a91d11009e01380291d7100c6253804713f1009e0148e25007200cc014803100162d740138eeb1dee375c67881a90e6e1cc43ad9087213e484c7798075192a3b6a019c029004e00cc77b8b8f00ed00f667881a9215d00e60148eec806300a4013803100823bb477b8ea50b56129c1de854f035603e4778403380563bb2018c029004e3bdc6eb802f8b56043a014c0930066009c014912d03323c1a014c11f225a3c32013c029004e3e4c0958064804f00a471280d30052009c018802f01ea00f402e8b5d1fd23fd45378039200900f6775803d14de0d6412a9004808b004444e402f8062009c06980290c6a3bac005804500ba2d740174045804e034c0148eeb001618d401e9269005d00f601580448063009c0698029006200f40058083013e022405b812b1b3a029c7f440838016020c04fcb5d1dd9020e041808982563ffa041c12b1b3a020c801403d8062009c0698029007a03d45ae809f1ffd00f601e80891db63bbc053c17506ea15c2044cda11b3e0fcc157403da4d2002a018c02701a600a47fa8ff7025600c46cd8b5d001500c608a8ff8804f00a46eb8029004e034c11c800b00623bac0db83e1007a0614053403d835202246c4926b0846013453780e6806308e40058eeb07c200c40c280a8806306a401e8030814f06a431a8fe9005e0f2447380a681133fa40449000815306dc0d48fe904720f24473835080633ffc1559000805f335c66a802f1fd1009e0148dd701a600a4013800b1dd6017428e8d5106460d44018803d9b1229bc076403180621b62013c029007a03c47768075004d027e8008031055d00f60698029013e08e40d4832306a24ad401e409f8b4a3bca04cc185094a032c18e4093a25a38a2014c029006500f601e8e07079a3fea01ece07201a048c8044033a25a00ca018cb851ced00a611c833c804701341f884230ef604a420f40038026006400180bb0062000c04f40198032008c1d1800b01d6004a00cc0990032474c0b580290b52024c01e8c070795024e0148093034100a60118019074602a401183a3001600a404c80af051a2a7404c40af94423c7c1b0909f20c5026658980230746004c896809900d202a6005803da3a607740098043013e00f409391c08133008c1d1800b002644b4049914100023e5c7cd8f9d01523e62049c0230746002c014c0230746004c194851b007645042a940238126004c09580130052008c89680990b4a14c2011c0131a1e008c009912d015e08c42d681a108ad02be2d681a100023e5c7ce8f9b01531a0c146866b0f621fec324402980523bfc0098d0f0046068489680a90026343c03b8f1c815300047cc409980023e42014c0990051016e1b78d8900b649aa04cc093013202a42d48f008153024c04c80af002644b4775801314d61ed419483f11aa602a46ec40af9dba))) (q (ReplayFast.packedGroup 6 0x270c10e8130800f38846a6800f000e3b22004c003000200540df8eb5230e38847668009003200bc76c80111d9100661e480248013002400080031ba5000600a81bf230e00540e4800101c605bc69a8029000200540e48e33001200bc6dc4015802a041c113822520ad005600a80031d6a35340048dd303521f743989059213e055410f9052802b005400180270022016c764401186ee3b342548019002100560428001002a049c075801b003e3b141249056804f0dc400f819d0e6641140018ed902be089482d401f851a007c0018ed8803f089c083400da25a017c76d400b801a00240054007800e3b547108011003e3b62012c68901be4202010c5a7004d006619180d08023001c7108ed500223b5c22c8aa501b612442d280c91da5001e03a8045005a00941df8007249e008431a828d08a62a5c24884b30032000438687bd1d9a389c6a980611bb100962188025249e10c428f834b152e00ac1c581c08057493c54b84df0862147c1a58007004218d403f81bd067200ac8968001000e00842d586371df63bbc1b58e2a805710c454b80210c6a001c03f924f0a3e0d2c26f912d037a0ce47668e2106d63b2a003c0210c6a10c4003854f152e00ac28480a0805704f40154021804200b621880258a12004a010c02500423b62015c51f086202740034025819e02aa010c431004249ac00e8e9e804344b477b802100ea357a010c0850862147c0108769083e12443bd8323004a107421f920506be3ed41b4803301b22a6c7d3402180ea272c6af8ec7218605bc7bb8f1e801f0fb401b400981460024194800f1d9d002601080b1065200240938ea88013002404d40218096005401483290042015c59b402186520c941938ef91dda00847144029803a0002013c7b504920a34362874100d62b42011c50908b22a94255812e8043414c3bb8c85208a1b7c3b081c92412488c85e924b07da1a2455d8871048a132c0478091080a07d4591401f8b462fb200dc4591a15006603c8072802f16ac786400380060012009c0190009003e00980048003387c75e912d00023ae2003c32900690006000800700623a7a003c001001e001400b800708b2036a003c0071eea025c7d340179d6a3aec00d83ed00923b12007d12d00d20ca4007823906a1003e896800f1f3a44b40078005012e3dca007c005003e0084007832906a2005c0e4802320b60a1405a89588047001400f8021001e0ca41a88057002f3dc400b8f74801f0ca41a8854d094a0c74007807d15ed005e5f680170b4a2e1a010c0050652008401181c906e23e9c2a7803b0bda3cba011c02106523dd42a780c68043007c1f680210392009c1b88f8f13ee0f1c0119218804f0dc47c780171f69008e03d83690eb20312010cf811ee216ac90c401fa25a007c7b9803f1f35007e011801f01a600842a68329004e019c5368bec804f00fc7c680171f65007e7bf8a6f003d008e00d8b131f023dc414690530a1641643bb8b6500de379c7ba80410a9e00340318d6e804300fc7d2401f9eea0ddc790401b839200fc1b88fbe802316845f6400786d601ec5f64005800a001c70f4005800e007c008801b000a009c0058ec71d6e008400d8b5d000e004401380230b564adc014802b02221832015cbbf1f4100a62d58b1b06e2113c7d040218042008e1f68eba80433aec01b8d4a8023009c00380010a9e006c3e080071d3d003e34b82f2800b006c002801f004e001c0078007000a006c0138bed1d75003e03d836b00e1001600f8027000e0004014807b000a003c056800d004100160118011000a0c8c02c800a8047001401380071d760fb46e886d91a9500161918023002201040024023804e001c000801b0062001c00f80219e5e37841468f82803f006c01380070256000200dcebd000f00ac010801f0036001c01c802d00162d7401e85ab1d0a008c6e6403da0a6471c3bb9077192a0fe46e2402d9ce616ac0058b5d005900e658b80070056007c00681190f6a0fc46dc402d821e3702015c021025600840038087003e001c00d802101ea00ac935842306ee2d74016804d14de372a016ce831b8a0fc407f402b8056021c738402b86ee29bc73540219c52007e567801f004e006c00380210056002c5ae8aa707f23762015c02b16ba3a8a015cedd1baa0fb48f84021847202cc003800d0e1a03e41fc8ddc803f2b3c00f801b004e3b7c5538ef8803f001c754832701460fe46ed401b803e006c00380210b4a38745ae80751b9204340d48b588043007c003801b00562d7403a8151238e427c010402b803e3872010caeb02a9007e013801f0746006c00380210b521694005807500aa362422c8f1a8043003c11c87ca803f008400d800700ba007c0058b5d00ea00ac2d485a50b5603cc070901e80573bfc118919d0352346a00fc00f015a00a404c80c1003d00a628f80b2803f44e400f4021804e006c003805d001e00842d2802916ba02b403a8e0b202a027c80c81b1078500a6013800700360084007889d018500860078029015a02240108d888053471c84f8075003f06ac03681548037006c00f81ab239a09540148e8900ee0204745401f804e001c00d800f04722b3c3e5401b9d52001c06a8ef8800f006c01c8027000e38a400f8d35005629ac2d485ab011500ae0298e72803f34d402d8e22800f006c0038039004e) (q (ReplayFast.packedGroup 2 0x3d40298eb2800344b40008eb9000a004c77a8ecb003a008477b4005a25a000475c8aa509523bdc1468007000a389476581c9004d001e8968aa5094e3bac25484910086013c0118dd717720032000c003002a06fc00091871c42074400380311da5001e00a8003000206fc8c38ecd0012001a007c71f0d8a) (ReplayFast.packedGroup 1 0x38003010a00046aa800b0002001400480170f6900260038001001e376a002c003003a001a001c0030009001e0008ebc800b3b3c000c0011d3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39741 : (runProg 6 (evenMask 217) (s39741,get4 s39741 0) p39741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h25 h50 h51 h54 h67 h74 h75 h82 h85 h89 h103 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s39741 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7778 u41 41),(R u65 Z20 65)⟩,⟨(R u96 Z1229 96),Z4906,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R (R Z6034 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3047 u115 115) u121 121),Z6969,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z299,Z4146,Z299,Z299⟩,⟨(R u96 Z1458 96),Z5380,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R (R Z6324 u13 13) u41 41),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,Z7148,Z3211,Z3211⟩⟩,⟨⟨(R Z665 u73 73),Z4386,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1642 32),Z5541,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R Z6645 u41 41),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,(R (R Z7270 u10 10) u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1021,(R Z4634 u103 103),Z1021,Z1021⟩,⟨Z1848,Z5787,Z1848,Z1848⟩,⟨(R (R Z2838 u103 103) u115 115),(R Z6805 u82 82),(R (R Z2838 u103 103) u115 115),(R (R Z2838 u103 103) u115 115)⟩,⟨Z3682,(R Z7500 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3984,Z7817,(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 (R u9 Z1266 9) 25),Z4957,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6096,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3086,(R (R Z7040 u10 10) u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z4206,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u32 Z1521 32),Z5417,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2336,(R Z6396 u82 82),Z2336,Z2336⟩,⟨Z3255,(R (R (R Z7189 u10 10) u13 13) u74 74),Z3255,Z3255⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4450,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1658 96),Z5621,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z6714 u10 10) u74 74),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3498,(R (R Z7398 u13 13) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u21 Z1096 21),Z4698,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1870,(R Z5827 u103 103),Z1870,Z1870⟩,⟨(R u49 Z2895 49),Z6852,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3760,(R Z7540 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5137,Z1360,Z1360⟩,⟨(R (R Z2212 u11 11) u41 41),Z6156,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3115,(R Z7080 u13 13),Z3115,Z3115⟩⟩,⟨⟨Z395,Z4262,Z395,Z395⟩,⟨(R u96 Z1559 96),Z5462,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R Z6544 u41 41),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R (R (R Z7211 u10 10) u74 74) u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4512,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1754,Z5716,Z1754,Z1754⟩,⟨Z2674,(R Z6741 u41 41),Z2674,Z2674⟩,⟨Z3561,(R Z7449 u13 13),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1149 21),Z4740,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1925,Z5869,Z1925,Z1925⟩,⟨(R Z2968 u50 50),Z6891,(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3813,Z7588,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z282,Z4088,Z282,Z282⟩,⟨(R u32 Z1420 32),(R Z5269 u103 103),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2235 75),(R (R Z6209 u10 10) u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3153 u121 121),Z7101,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4326,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1600 96),(R Z5486 u103 103),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z6592,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,(R (R Z7251 u10 10) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z967,Z4570,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5753 u103 103),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z6779 u13 13) u82 82),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,⟨Z3644,(R (R Z7473 u13 13) u41 41),Z3644,Z3644⟩⟩,⟨⟨(R Z1195 u85 85),Z4780,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5976 u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2999,(R (R Z6932 u13 13) u82 82),Z2999,Z2999⟩,⟨Z3852,Z7621,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,Z7784,(R u65 Z30 65)⟩,⟨(R u96 Z1238 96),Z4912,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6046 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3054,Z7007,Z3054,Z3054⟩⟩,⟨⟨Z310,Z4162,Z310,Z310⟩,⟨(R u25 Z1473 25),(R Z5393 u103 103),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2285 112),(R Z6362 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3228,(R Z7156 u41 41),Z3228,Z3228⟩⟩,⟨⟨(R Z670 u73 73),Z4402,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1646 96),(R Z5563 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6660,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3458,(R (R (R Z7275 u10 10) u41 41) u74 74),Z3458,Z3458⟩⟩,⟨⟨Z1035,Z4650,Z1035,Z1035⟩,⟨Z1854,Z5798,Z1854,Z1854⟩,⟨(R u54 Z2843 54),(R Z6811 u41 41),(R u54 Z2843 54),(R u54 Z2843 54)⟩,⟨Z3715,(R Z7525 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z181,Z3998,(R Z7829 u41 41),Z181⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5001,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z6115 u82 82),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3094,(R (R (R Z7046 u10 10) u41 41) u74 74),Z3094,Z3094⟩⟩,⟨⟨Z375,Z4218,Z375,Z375⟩,⟨(R u32 Z1531 32),Z5427,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z6416,Z2340,Z2340⟩,⟨Z3261,(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),Z3261,Z3261⟩⟩,⟨⟨(R u75 Z762 75),Z4466,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5652,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6722,Z2647,Z2647⟩,⟨Z3505,(R (R Z7405 u13 13) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u21 Z1101 21),Z4714,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5835 u103 103),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z6868 u41 41),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,⟨Z3764,(R (R Z7546 u41 41) u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4056,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u25 Z1375 25),Z5176,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u75 Z2219 75),Z6164,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3127 u53 53),(R Z7086 u82 82),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z403,Z4278,Z403,Z403⟩,⟨Z1572,Z5470,Z1572,Z1572⟩,⟨Z2401,Z6560,Z2401,Z2401⟩,⟨Z3333,(R (R Z7217 u10 10) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4526,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1758,(R Z5730 u103 103),Z1758,Z1758⟩,⟨(R Z2678 u115 115),(R (R (R Z6749 u10 10) u13 13) u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3614,(R (R Z7454 u13 13) u41 41),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1160 21),Z4747,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1931,Z5914,Z1931,Z1931⟩,⟨Z2984,Z6898,Z2984,Z2984⟩,⟨Z3824,Z7595,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z286,Z4102,Z286,Z286⟩,⟨(R u32 Z1430 32),Z5309,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),(R (R Z6224 u10 10) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7106,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z599 75),(R Z4338 u103 103),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1604 96),Z5502,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z6608,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z7256 u10 10) u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4586,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1818,(R Z5764 u103 103),Z1818,Z1818⟩,⟨Z2796,(R Z6787 u13 13),Z2796,Z2796⟩,⟨Z3651,(R Z7484 u13 13),Z3651,Z3651⟩⟩,⟨⟨(R Z1200 u85 85),(R Z4805 u103 103),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1988,Z5994,Z1988,Z1988⟩,⟨Z3006,(R Z6949 u82 82),Z3006,Z3006⟩,⟨Z3859,(R Z7734 u41 41),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3883,(R Z7797 u41 41),(R u65 Z68 65)⟩,⟨(R u96 Z1245 96),Z4921,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),Z6066,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3073,(R Z7020 u41 41),Z3073,Z3073⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4182,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1508,Z5409,Z1508,Z1508⟩,⟨Z2295,(R Z6372 u82 82),Z2295,Z2295⟩,⟨Z3234,Z7161,Z3234,Z3234⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4418,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1650 96),Z5576,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2510 113),Z6672,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R (R Z7280 u10 10) u74 74),Z3464,Z3464⟩⟩,⟨⟨(R Z1039 u82 82),Z4666,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1860,Z5809,Z1860,Z1860⟩,⟨Z2873,Z6817,Z2873,Z2873⟩,⟨Z3722,(R Z7531 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z186,Z4014,Z7838,Z186⟩,⟨(R u25 Z1316 25),Z5058,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2170,Z6132,Z2170,Z2170⟩,⟨Z3103,(R (R Z7051 u10 10) u74 74),Z3103,Z3103⟩⟩,⟨⟨Z380,Z4234,Z380,Z380⟩,⟨(R u32 Z1535 32),Z5441,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u110 110),Z6428,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7200 u10 10) u13 13) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z767 75),(R Z4482 u103 103),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5684 u103 103),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6727,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3517,(R Z7413 u13 13),Z3517,Z3517⟩⟩,⟨⟨(R u54 Z1114 54),Z4722,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1906,Z5850,Z1906,Z1906⟩,⟨Z2949,Z6873,Z2949,Z2949⟩,⟨Z3771,(R Z7553 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z263,Z4066,Z263,Z263⟩,⟨(R u75 Z1403 75),Z5188,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2227,(R (R (R Z6180 u10 10) u74 74) u82 82),Z2227,Z2227⟩,⟨Z3134,(R Z7091 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z545 75),Z4294,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1576 32),Z5475,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z6570,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,(R (R Z7221 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4542,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1762,Z5743,Z1762,Z1762⟩,⟨(R u113 Z2724 113),(R (R Z6755 u10 10) u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3619,(R Z7459 u13 13),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4760 u103 103),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1946,Z5942,Z1946,Z1946⟩,⟨Z2989,(R (R (R Z6903 u10 10) u74 74) u82 82),Z2989,Z2989⟩,⟨Z3828,Z7602,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z291,Z4116,Z291,Z291⟩,⟨(R u96 Z1444 96),Z5368,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R (R Z6232 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u54 Z3167 54),Z7135,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z646,Z4354,Z646,Z646⟩,⟨(R u96 Z1608 96),Z5506,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2459 48),Z6620,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3399,(R (R Z7261 u10 10) u74 74),Z3399,Z3399⟩⟩,⟨⟨Z993,Z4602,Z993,Z993⟩,⟨Z1824,Z5779,Z1824,Z1824⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6796 u82 82),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3660,(R Z7491 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1209 32),Z4848,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,(R Z6003 u41 41),Z1992,Z1992⟩,⟨Z3018,(R Z6953 u82 82),Z3018,Z3018⟩,⟨Z3863,Z7764,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3974,Z7812,Z159⟩,⟨(R u25 (R u9 Z1257 9) 25),Z4926,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R Z2079 u103 103),(R Z6076 u41 41),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3078,Z7032,Z3078,Z3078⟩⟩,⟨⟨(R Z347 u67 67),Z4196,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5413,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2332,(R Z6380 u82 82),Z2332,Z2332⟩,⟨Z3249,Z7169,Z3249,Z3249⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4434,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1654 96),Z5586,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6704,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3489,(R (R Z7289 u10 10) u74 74),Z3489,Z3489⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4682,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1866,Z5814,Z1866,Z1866⟩,⟨(R Z2888 u118 118),Z6844,(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3741,(R Z7536 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4030,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5092,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6146,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3108,(R Z7073 u13 13),Z3108,Z3108⟩⟩,⟨⟨Z386,Z4250,Z386,Z386⟩,⟨(R u96 Z1549 96),(R Z5456 u103 103),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z6534,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7206 u10 10) u74 74) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z4498,Z777,Z777⟩,⟨Z1750,Z5707,Z1750,Z1750⟩,⟨Z2670,Z6735,Z2670,Z2670⟩,⟨Z3525,(R Z7422 u13 13),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4733,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1920 u103 103),Z5864,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2959,(R (R Z6884 u10 10) u74 74),Z2959,Z2959⟩,⟨Z3794,(R Z7563 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z275,Z4078,Z275,Z275⟩,⟨Z1413,Z5218,Z1413,Z1413⟩,⟨(R u75 Z2231 75),(R (R Z6204 u10 10) u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3145,Z7097,Z3145,Z3145⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4310,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z5479,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z6578,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,(R (R Z7226 u10 10) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z941,Z4556,Z941,Z941⟩,⟨(R (R Z1786 u33 33) u51 51),Z5748,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u54 Z2750 54),(R (R Z6760 u10 10) u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3635,(R Z7467 u13 13),Z3635,Z3635⟩⟩,⟨⟨Z1184,Z4771,Z1184,Z1184⟩,⟨Z1963,Z5956,Z1963,Z1963⟩,⟨(R Z2994 u121 121),(R (R Z6909 u10 10) u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩,⟨Z3832,(R Z7614 u41 41),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z295,Z4130,Z295,Z295⟩,⟨(R u96 Z1451 96),Z5372,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R Z6315 u13 13),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7139,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z654,Z4370,Z654,Z654⟩,⟨(R u32 Z1629 32),Z5529,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),(R Z6640 u41 41),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,(R (R (R Z7265 u10 10) u41 41) u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1010,Z4618,Z1010,Z1010⟩,⟨Z1840,Z5783,Z1840,Z1840⟩,⟨Z2822,(R Z6800 u82 82),Z2822,Z2822⟩,⟨Z3668,(R Z7495 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1216 32),(R Z4868 u103 103),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2002,Z6024,Z2002,Z2002⟩,⟨Z3032,Z6962,Z3032,Z3032⟩,⟨Z3869,Z7772,Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7779 u41 41),(R u65 Z22 65)⟩,⟨(R u96 Z1232 96),Z4907,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z6035 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6999,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z300,Z4150,Z300,Z300⟩,⟨Z1463,Z5381,Z1463,Z1463⟩,⟨(R u112 Z2279 112),(R Z6336 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3222,Z7150,Z3222,Z3222⟩⟩,⟨⟨(R Z666 u73 73),(R Z4390 u103 103),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1643 96),(R Z5543 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R Z6647 u41 41),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R (R Z7271 u10 10) u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1023,(R Z4638 u103 103),Z1023,Z1023⟩,⟨Z1850,Z5788,Z1850,Z1850⟩,⟨(R (R Z2839 u103 103) u115 115),Z6808,(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩,⟨Z3684,(R Z7522 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z178,Z3986,(R Z7821 u41 41),Z178⟩,⟨(R u25 Z1267 25),(R Z4958 u103 103),(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨Z2136,Z6100,Z2136,Z2136⟩,⟨Z3088,(R (R Z7043 u10 10) u74 74),Z3088,Z3088⟩⟩,⟨⟨Z353,Z4210,Z353,Z353⟩,⟨(R u32 Z1522 32),Z5421,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2337,(R Z6398 u82 82),Z2337,Z2337⟩,⟨Z3256,(R (R (R Z7192 u10 10) u13 13) u74 74),Z3256,Z3256⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4454,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5640,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,(R Z6717 u82 82),Z2628,Z2628⟩,⟨Z3500,(R (R Z7401 u13 13) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u21 Z1098 21),Z4702,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1871,(R Z5828 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2898 49),Z6857,(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3761,(R Z7543 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u25 Z1362 25),Z5154,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R Z2213 u11 11) u41 41),Z6159,(R (R Z2213 u11 11) u41 41),(R (R Z2213 u11 11) u41 41)⟩,⟨Z3117,(R Z7081 u13 13),Z3117,Z3117⟩⟩,⟨⟨Z398,Z4266,Z398,Z398⟩,⟨(R u96 Z1560 96),Z5463,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6546,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R (R (R Z7212 u10 10) u74 74) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4514,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1755,Z5722,Z1755,Z1755⟩,⟨(R Z2675 u115 115),Z6742,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3564,(R Z7451 u13 13),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1151 21),Z4742,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u54 Z1927 54),Z5870,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2970 u50 50),Z6892,(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3820,(R Z7590 u41 41),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z283,(R Z4090 u103 103),Z283,Z283⟩,⟨(R u32 Z1424 32),Z5303,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,(R (R Z6212 u10 10) u74 74),Z2236,Z2236⟩,⟨(R Z3154 u121 121),Z7103,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4330,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1601 96),(R Z5487 u103 103),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z6596,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,(R (R Z7253 u10 10) u74 74),Z3388,Z3388⟩⟩,⟨⟨(R Z984 u115 115),Z4574,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5757,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z6783 u13 13),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,⟨Z3645,(R Z7475 u13 13),Z3645,Z3645⟩⟩,⟨⟨(R Z1196 u85 85),Z4799,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5980,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3000,(R Z6937 u13 13),Z3000,Z3000⟩,⟨Z3854,Z7627,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3879,Z7785,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1241 96),(R Z4913 u103 103),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R Z6048 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3060,Z7013,Z3060,Z3060⟩⟩,⟨⟨Z320,Z4166,Z320,Z320⟩,⟨(R u25 (R u21 Z1477 21) 25),(R Z5394 u103 103),(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R u112 Z2286 112),(R Z6364 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3229,(R Z7157 u41 41),Z3229,Z3229⟩⟩,⟨⟨Z671,Z4406,Z671,Z671⟩,⟨(R u96 Z1647 96),(R Z5564 u103 103),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6664,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3460,(R (R (R Z7276 u10 10) u41 41) u74 74),Z3460,Z3460⟩⟩,⟨⟨(R Z1036 u82 82),Z4654,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1856,Z5800,Z1856,Z1856⟩,⟨(R u54 Z2853 54),Z6812,(R u54 Z2853 54),(R u54 Z2853 54)⟩,⟨Z3716,(R Z7527 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z183,Z4002,(R Z7831 u41 41),Z183⟩,⟨Z1307,Z5012,Z1307,Z1307⟩,⟨(R Z2162 u10 10),(R Z6116 u82 82),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3099,(R (R Z7047 u10 10) u74 74),Z3099,Z3099⟩⟩,⟨⟨Z377,(R Z4222 u103 103),Z377,Z377⟩,⟨(R u32 Z1532 32),Z5429,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z6420,Z2341,Z2341⟩,⟨Z3262,(R (R (R Z7196 u10 10) u13 13) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R u75 Z763 75),Z4470,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨Z2648,Z6723,Z2648,Z2648⟩,⟨Z3506,(R (R Z7407 u13 13) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4716,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5836 u103 103),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u49 (R u25 Z2911 25) 49),Z6870,(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,⟨Z3765,(R (R Z7548 u41 41) u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,⟨(R Z1385 u11 11),Z5179,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2224 75),Z6168,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3130 u53 53),(R Z7087 u82 82),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z404,(R Z4282 u103 103),Z404,Z404⟩,⟨(R u32 Z1573 32),Z5471,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z6564,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,(R (R Z7218 u10 10) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4530,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R Z5731 u103 103),Z1759,Z1759⟩,⟨(R Z2679 u115 115),(R (R (R Z6750 u10 10) u74 74) u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3616,(R Z7455 u13 13),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1161 21),Z4751,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u54 Z1932 54),Z5922,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2985,Z6899,Z2985,Z2985⟩,⟨Z3825,(R Z7598 u41 41),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,⟨(R u32 Z1431 32),Z5318,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R (R Z6226 u10 10) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u54 Z3163 54),Z7129,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u75 Z600 75),Z4342,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1605 96),Z5503,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2453 u103 103),Z6613,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3394,(R (R Z7257 u10 10) u74 74),Z3394,Z3394⟩⟩,⟨⟨Z989,(R Z4590 u103 103),Z989,Z989⟩,⟨Z1820,(R Z5765 u103 103),Z1820,Z1820⟩,⟨Z2797,(R Z6789 u13 13),Z2797,Z2797⟩,⟨Z3654,(R Z7485 u13 13),Z3654,Z3654⟩⟩,⟨⟨Z1201,Z4809,Z1201,Z1201⟩,⟨Z1989,Z5996,Z1989,Z1989⟩,⟨Z3009,(R Z6950 u82 82),Z3009,Z3009⟩,⟨Z3860,Z7739,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3884,Z7804,(R (R Z87 u74 74) u82 82)⟩,⟨(R u96 Z1247 96),Z4922,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z6068,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3074,(R Z7021 u41 41),Z3074,Z3074⟩⟩,⟨⟨Z328,Z4186,Z328,Z328⟩,⟨(R (R Z1513 u85 85) u89 89),Z5410,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2303,(R (R Z6373 u41 41) u82 82),Z2303,Z2303⟩,⟨Z3235,Z7162,Z3235,Z3235⟩⟩,⟨⟨(R Z695 u13 13),Z4422,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1651 96),Z5581,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2516 113),Z6692,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R Z7281 u10 10) u74 74),Z3465,Z3465⟩⟩,⟨⟨(R Z1041 u82 82),Z4670,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1863,Z5811,Z1863,Z1863⟩,⟨Z2876,Z6839,Z2876,Z2876⟩,⟨Z3724,(R (R Z7532 u41 41) u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z187,(R Z4018 u103 103),Z7842,Z187⟩,⟨(R Z1333 u10 10),Z5063,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2176,Z6134,Z2176,Z2176⟩,⟨Z3104,(R (R Z7052 u10 10) u74 74),Z3104,Z3104⟩⟩,⟨⟨Z382,Z4238,Z382,Z382⟩,⟨(R u96 Z1546 96),Z5453,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u110 110),Z6433,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7201 u10 10) u13 13) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z768 75),Z4486,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5703,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6729,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3519,(R (R Z7416 u13 13) u41 41),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4726,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1907,Z5852,Z1907,Z1907⟩,⟨Z2952,Z6878,Z2952,Z2952⟩,⟨Z3773,(R Z7555 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,⟨(R u75 Z1405 75),Z5189,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2228 75),(R (R Z6197 u10 10) u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3135,(R Z7092 u82 82),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z548 75),Z4298,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1577 32),Z5476,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z6572,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,(R (R Z7223 u10 10) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4546,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1763,Z5744,Z1763,Z1763⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z6756 u10 10) u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3620,(R Z7460 u13 13),Z3620,Z3620⟩⟩,⟨⟨Z1167,Z4768,Z1167,Z1167⟩,⟨Z1951,Z5946,Z1951,Z1951⟩,⟨Z2991,(R (R Z6904 u10 10) u74 74),Z2991,Z2991⟩,⟨Z3829,Z7603,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z292,Z4118,Z292,Z292⟩,⟨(R u96 Z1445 96),Z5369,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),(R (R Z6293 u13 13) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u54 Z3175 54),Z7136,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z647,Z4358,Z647,Z647⟩,⟨Z1624,Z5508,Z1624,Z1624⟩,⟨(R u48 Z2460 48),Z6624,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3432,(R (R Z7262 u10 10) u74 74),Z3432,Z3432⟩⟩,⟨⟨Z999,Z4606,Z999,Z999⟩,⟨Z1828,Z5780,Z1828,Z1828⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6797 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3661,(R Z7492 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u32 Z1210 32),Z4859,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,Z6006,Z1993,Z1993⟩,⟨(R Z3023 u51 51),(R Z6955 u82 82),(R Z3023 u51 51),(R Z3023 u51 51)⟩,⟨Z3864,Z7768,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3976,Z7813,Z160⟩,⟨(R u25 Z1258 25),Z4937,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨Z2110,Z6080,Z2110,Z2110⟩,⟨Z3080,Z7034,Z3080,Z3080⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z4198,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5414,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2333,(R Z6388 u82 82),Z2333,Z2333⟩,⟨Z3251,Z7170,Z3251,Z3251⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4438 u103 103),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1655 96),Z5597,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2550 113),Z6708,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,(R (R Z7290 u10 10) u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4686,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1867,Z5816,Z1867,Z1867⟩,⟨(R Z2890 u118 118),Z6848,(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3756,(R Z7537 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4034,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5098,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6148,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3109,(R Z7074 u13 13),Z3109,Z3109⟩⟩,⟨⟨Z389,Z4254,Z389,Z389⟩,⟨(R u96 Z1556 96),Z5459,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6536,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7207 u10 10) u74 74) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4502,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z5712,Z1751,Z1751⟩,⟨Z2671,Z6738,Z2671,Z2671⟩,⟨Z3540,(R Z7444 u13 13),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4734,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1922,Z5865,Z1922,Z1922⟩,⟨Z2962,(R Z6886 u13 13),Z2962,Z2962⟩,⟨Z3795,(R Z7564 u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z276,Z4080,Z276,Z276⟩,⟨(R u32 Z1414 32),Z5220,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,(R (R (R Z6205 u10 10) u41 41) u74 74),Z2232,Z2232⟩,⟨Z3147,Z7098,Z3147,Z3147⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4314,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5480,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z6580,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,(R (R Z7248 u10 10) u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4558 u103 103),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5749,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u54 Z2754 54),(R (R Z6761 u10 10) u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3639,(R (R Z7468 u13 13) u41 41),Z3639,Z3639⟩⟩,⟨⟨Z1192,Z4773,Z1192,Z1192⟩,⟨(R (R Z1971 u110 110) u118 118),Z5958,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2995 u121 121),(R (R (R Z6910 u10 10) u41 41) u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z3842,(R Z7616 u41 41),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z296,Z4134,Z296,Z296⟩,⟨(R u96 Z1452 96),Z5373,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R Z6317 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3206 u118 118),Z7141,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z658,Z4374,Z658,Z658⟩,⟨(R u32 Z1631 32),(R Z5534 u103 103),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2475 112),(R Z6641 u41 41),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R (R Z7266 u10 10) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1011,(R Z4622 u103 103),Z1011,Z1011⟩,⟨Z1843,Z5784,Z1843,Z1843⟩,⟨(R (R Z2834 u103 103) u115 115),(R Z6802 u82 82),(R (R Z2834 u103 103) u115 115),(R (R Z2834 u103 103) u115 115)⟩,⟨Z3670,(R Z7497 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1218 32),Z4899,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z6028,Z2030,Z2030⟩,⟨Z3035,(R Z6964 u41 41),Z3035,Z3035⟩,⟨Z3870,Z7773,Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R Z7780 u41 41),(R u65 Z23 65)⟩,⟨(R u96 Z1235 96),Z4910,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6044 u13 13),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7005,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z308,Z4154,Z308,Z308⟩,⟨Z1466,Z5386,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6348 u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3223,Z7151,Z3223,Z3223⟩⟩,⟨⟨(R Z667 u73 73),Z4394,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1644 96),Z5555,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R Z6648 u41 41),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R (R Z7272 u10 10) u41 41) u74 74),Z3455,Z3455⟩⟩,⟨⟨Z1025,(R Z4642 u103 103),Z1025,Z1025⟩,⟨Z1851,(R Z5792 u103 103),Z1851,Z1851⟩,⟨Z2840,Z6809,Z2840,Z2840⟩,⟨Z3708,(R Z7523 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z179,Z3990,(R Z7822 u41 41),Z179⟩,⟨(R u25 (R u9 Z1270 9) 25),Z4960,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨Z2150,(R (R Z6102 u10 10) u74 74),Z2150,Z2150⟩,⟨Z3092,(R (R Z7044 u10 10) u74 74),Z3092,Z3092⟩⟩,⟨⟨Z354,Z4212,Z354,Z354⟩,⟨(R u32 Z1523 32),Z5422,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,(R Z6400 u82 82),Z2338,Z2338⟩,⟨Z3258,(R (R (R Z7193 u10 10) u13 13) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R Z749 u11 11),Z4458,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6718,Z2645,Z2645⟩,⟨Z3501,(R (R Z7402 u13 13) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4706,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1873,(R Z5832 u103 103),Z1873,Z1873⟩,⟨(R u49 (R u25 Z2902 25) 49),Z6859,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,⟨Z3762,(R Z7544 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4052,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u25 Z1371 25),Z5158,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2214 u11 11),Z6160,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3118,(R Z7082 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z400,Z4270,Z400,Z400⟩,⟨(R u96 Z1561 96),Z5464,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6548,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R (R (R Z7213 u10 10) u74 74) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4518,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨(R Z2676 u115 115),Z6744,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3572,(R Z7452 u13 13),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1152 21),(R Z4743 u103 103),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1929,Z5871,Z1929,Z1929⟩,⟨(R Z2971 u50 50),Z6893,(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3821,Z7591,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,⟨(R u32 Z1425 32),Z5307,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R (R Z6220 u10 10) u74 74),Z2242,Z2242⟩,⟨(R Z3156 u121 121),Z7104,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z4334,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1602 96),Z5490,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),Z6600,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3390,(R (R Z7254 u10 10) u74 74),Z3390,Z3390⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4578,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z5758,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨Z2787,(R Z6784 u13 13),Z2787,Z2787⟩,⟨Z3647,(R Z7478 u13 13),Z3647,Z3647⟩⟩,⟨⟨(R Z1197 u85 85),Z4803,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨Z3002,(R Z6945 u13 13),Z3002,Z3002⟩,⟨Z3856,Z7628,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3880,Z7791,(R u65 Z62 65)⟩,⟨(R u96 Z1242 96),Z4915,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z6062,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3061,(R Z7016 u41 41),Z3061,Z3061⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4174,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5399,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u112 Z2287 112),(R Z6368 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3232,Z7159,Z3232,Z3232⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4410,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1648 96),(R Z5565 u103 103),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2507 113),Z6665,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R (R (R Z7277 u10 10) u41 41) u74 74),Z3462,Z3462⟩⟩,⟨⟨(R Z1037 u82 82),Z4658,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1857,Z5803,Z1857,Z1857⟩,⟨Z2865,Z6814,Z2865,Z2865⟩,⟨Z3719,(R Z7529 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z184,Z4006,(R Z7832 u41 41),Z184⟩,⟨(R u25 Z1309 25),Z5053,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2164,Z6120,Z2164,Z2164⟩,⟨Z3100,(R (R Z7049 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z378,Z4226,Z378,Z378⟩,⟨(R u32 Z1533 32),Z5430,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2342 u110 110),(R Z6424 u41 41),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3264,(R (R (R Z7198 u10 10) u13 13) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z764,Z4474,Z764,Z764⟩,⟨Z1723,Z5679,Z1723,Z1723⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6724 u41 41),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3510,(R (R Z7409 u13 13) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4718,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5837 u103 103),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2946,Z6871,Z2946,Z2946⟩,⟨Z3767,(R (R Z7550 u41 41) u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z261,Z4062,Z261,Z261⟩,⟨(R u75 Z1394 75),Z5183,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2225 75),(R (R (R Z6174 u10 10) u13 13) u74 74),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3131 u53 53),(R (R Z7088 u41 41) u82 82),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z405,Z4286,Z405,Z405⟩,⟨(R u32 Z1574 32),Z5472,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),Z6568,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R (R Z7219 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z894,Z4534,Z894,Z894⟩,⟨Z1760,Z5734,Z1760,Z1760⟩,⟨(R u113 Z2718 113),(R (R Z6751 u10 10) u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3617,(R Z7457 u13 13),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1162 21),Z4754,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u54 Z1934 54),Z5930,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2986,Z6900,Z2986,Z2986⟩,⟨Z3826,Z7599,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,⟨(R u32 Z1432 32),Z5323,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R (R Z6228 u10 10) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,Z7131,Z3165,Z3165⟩⟩,⟨⟨(R u75 Z601 75),Z4346,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1606 96),Z5504,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z6614,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R (R (R Z7258 u10 10) u41 41) u74 74),Z3395,Z3395⟩⟩,⟨⟨Z990,Z4594,Z990,Z990⟩,⟨Z1821,(R Z5766 u103 103),Z1821,Z1821⟩,⟨Z2807,(R Z6792 u13 13),Z2807,Z2807⟩,⟨Z3656,(R Z7487 u13 13),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1203 32),Z4816,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1990,Z6000,Z1990,Z1990⟩,⟨Z3011,(R Z6951 u82 82),Z3011,Z3011⟩,⟨Z3861,Z7755,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3885,Z7805,Z141⟩,⟨Z1250,Z4923,Z1250,Z1250⟩,⟨(R u112 Z2074 112),Z6070,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3075,Z7023,Z3075,Z3075⟩⟩,⟨⟨Z329,Z4190,Z329,Z329⟩,⟨(R (R Z1514 u85 85) u89 89),Z5411,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z6375 u41 41) u82 82),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3236,Z7167,Z3236,Z3236⟩⟩,⟨⟨(R Z697 u10 10),Z4426,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),Z5582,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2517 113),Z6696,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7287 u10 10) u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u21 Z1044 21),Z4674,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1864,Z5812,Z1864,Z1864⟩,⟨Z2885,Z6840,Z2885,Z2885⟩,⟨Z3733,(R Z7533 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4022,Z7852,(R Z188 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z5065 u103 103),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2183 u110 110),Z6136,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3105,(R (R Z7068 u13 13) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z383,Z4242,Z383,Z383⟩,⟨(R u96 Z1547 96),Z5454,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6436,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7202 u10 10) u74 74) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z770,Z4490,Z770,Z770⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5704,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2665,(R (R Z6731 u10 10) u74 74),Z2665,Z2665⟩,⟨Z3521,(R Z7419 u13 13),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4730,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z1918 u103 103),Z5859,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨Z2953,Z6879,Z2953,Z2953⟩,⟨Z3774,(R Z7556 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4070,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u75 Z1406 75),Z5192,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2229,(R (R Z6198 u10 10) u74 74),Z2229,Z2229⟩,⟨Z3140,(R Z7093 u82 82),Z3140,Z3140⟩⟩,⟨⟨(R u75 Z557 75),Z4302,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1578 32),Z5477,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z6573 u41 41),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,(R (R Z7224 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4550,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u54 Z2748 54),(R (R (R Z6757 u10 10) u41 41) u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3632,(R Z7464 u13 13),Z3632,Z3632⟩⟩,⟨⟨Z1173,Z4769,Z1173,Z1173⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨Z2992,(R (R Z6907 u10 10) u74 74),Z2992,Z2992⟩,⟨Z3830,Z7608,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5370,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R (R Z6296 u13 13) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,Z7137,Z3181,Z3181⟩⟩,⟨⟨Z648,Z4362,Z648,Z648⟩,⟨(R u32 Z1627 32),(R Z5513 u103 103),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),Z6628,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,(R (R Z7263 u10 10) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1005,Z4610,Z1005,Z1005⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6798 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3663,(R Z7493 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u32 Z1212 32),(R Z4860 u103 103),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨(R Z3025 u51 51),(R Z6957 u82 82),(R Z3025 u51 51),(R Z3025 u51 51)⟩,⟨Z3866,(R Z7769 u41 41),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3978,Z7815,Z161⟩,⟨(R u25 (R u9 Z1260 9) 25),Z4945,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6088,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3081,(R (R (R Z7038 u10 10) u13 13) u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z4200,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨Z1519,Z5415,Z1519,Z1519⟩,⟨Z2334,(R Z6392 u82 82),Z2334,Z2334⟩,⟨Z3252,Z7172,Z3252,Z3252⟩⟩,⟨⟨(R Z721 u110 110),Z4442,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1656 96),Z5606,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2551 113),Z6712,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R (R Z7291 u10 10) u74 74),Z3495,Z3495⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4690,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1868,(R Z5819 u103 103),Z1868,Z1868⟩,⟨Z2891,(R Z6849 u41 41),Z2891,Z2891⟩,⟨Z3758,(R Z7538 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5101,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6153,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3111,(R Z7076 u13 13),Z3111,Z3111⟩⟩,⟨⟨Z391,Z4258,Z391,Z391⟩,⟨(R u96 Z1557 96),Z5460,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6540,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7208 u10 10) u41 41) u74 74) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4506,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1752,Z5713,Z1752,Z1752⟩,⟨Z2672,Z6739,Z2672,Z2672⟩,⟨Z3559,(R (R Z7446 u13 13) u41 41),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4736,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1923 u103 103),Z5866,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2965,(R Z6887 u82 82),Z2965,Z2965⟩,⟨Z3799,(R Z7565 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z277,Z4082,Z277,Z277⟩,⟨(R u32 Z1418 32),Z5225,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2233 75),(R (R (R Z6206 u10 10) u41 41) u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3151,Z7099,Z3151,Z3151⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4318,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1582 32),(R Z5484 u103 103),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z6586,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,(R (R Z7249 u10 10) u74 74),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4562,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5750,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z6762 u10 10) u74 74),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,⟨Z3641,(R (R Z7470 u13 13) u41 41),Z3641,Z3641⟩⟩,⟨⟨Z1193,Z4774,Z1193,Z1193⟩,⟨(R Z1972 u110 110),Z5960,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2996 u121 121),(R (R Z6913 u10 10) u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩,⟨Z3843,Z7619,Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z297,Z4138,Z297,Z297⟩,⟨(R u96 Z1456 96),(R Z5374 u103 103),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R Z6320 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7143,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z659,Z4378,Z659,Z659⟩,⟨(R u32 Z1633 32),Z5537,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2476 112),(R Z6643 u41 41),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,(R (R Z7268 u10 10) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1014,(R Z4626 u103 103),Z1014,Z1014⟩,⟨Z1845,Z5785,Z1845,Z1845⟩,⟨(R Z2835 u115 115),(R Z6803 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3671,(R Z7498 u82 82),Z3671,Z3671⟩⟩,⟨⟨(R u32 Z1219 32),Z4903,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6030,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,Z6965,Z3044,Z3044⟩,⟨Z3871,Z7774,Z3871,Z3871⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3877,Z7783,(R u65 Z29 65)⟩,⟨(R u96 Z1236 96),Z4911,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6045 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,Z7006,Z3052,Z3052⟩⟩,⟨⟨Z309,(R Z4158 u103 103),Z309,Z309⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5388,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u112 Z2281 112),(R Z6352 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3225,(R Z7154 u41 41),Z3225,Z3225⟩⟩,⟨⟨(R Z669 u73 73),Z4398,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1645 96),(R Z5562 u103 103),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R Z6652 u41 41),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R (R (R Z7274 u10 10) u41 41) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1034,(R Z4646 u103 103),Z1034,Z1034⟩,⟨Z1852,(R Z5794 u103 103),Z1852,Z1852⟩,⟨(R u54 Z2841 54),Z6810,(R u54 Z2841 54),(R u54 Z2841 54)⟩,⟨Z3710,(R (R Z7524 u41 41) u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z180,Z3994,(R Z7828 u41 41),Z180⟩,⟨(R u25 (R u9 Z1273 9) 25),Z4961,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨Z2153,(R Z6111 u13 13),Z2153,Z2153⟩,⟨Z3093,(R (R Z7045 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨Z374,Z4214,Z374,Z374⟩,⟨(R u32 Z1530 32),(R Z5423 u103 103),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,Z6412,Z2339,Z2339⟩,⟨Z3260,(R (R (R Z7194 u10 10) u13 13) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z761 75),Z4462,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5649,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2646,Z6721,Z2646,Z2646⟩,⟨Z3503,(R (R (R Z7404 u13 13) u41 41) u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u21 Z1100 21),Z4710,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5833 u103 103),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u49 Z2904 49),(R Z6863 u41 41),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3763,(R Z7545 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4054,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u25 Z1373 25),Z5163,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨Z3121,(R Z7085 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z401,Z4274,Z401,Z401⟩,⟨Z1570,Z5469,Z1570,Z1570⟩,⟨(R u48 Z2364 48),Z6556,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R (R (R Z7214 u10 10) u74 74) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4522 u103 103),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1757,(R Z5728 u103 103),Z1757,Z1757⟩,⟨(R Z2677 u115 115),Z6747,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3613,(R Z7453 u13 13),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1159 21),Z4746,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u54 Z1930 54),Z5872,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2983,Z6897,Z2983,Z2983⟩,⟨Z3823,Z7593,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z285,Z4098,Z285,Z285⟩,⟨(R u32 Z1426 32),Z5308,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z6222 u10 10) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u121 121),Z7105,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4336,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1603 96),Z5501,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z6604 u41 41),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R (R Z7255 u10 10) u74 74),Z3392,Z3392⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4582,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5759,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨Z2795,(R (R Z6786 u13 13) u41 41),Z2795,Z2795⟩,⟨Z3649,(R Z7483 u13 13),Z3649,Z3649⟩⟩,⟨⟨(R Z1198 u85 85),Z4804,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1980,Z5992,Z1980,Z1980⟩,⟨Z3005,(R Z6946 u82 82),Z3005,Z3005⟩,⟨Z3858,Z7629,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3881,Z7792,(R u65 Z65 65)⟩,⟨(R u96 Z1244 96),Z4916,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z6064,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3066,(R Z7018 u41 41),Z3066,Z3066⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4178,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1502,Z5408,Z1502,Z1502⟩,⟨Z2292,(R Z6370 u82 82),Z2292,Z2292⟩,⟨Z3233,Z7160,Z3233,Z3233⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4414,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1649 96),Z5574,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2509 113),Z6668,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R (R Z7279 u10 10) u74 74),Z3463,Z3463⟩⟩,⟨⟨(R Z1038 u82 82),Z4662,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1858,Z5807,Z1858,Z1858⟩,⟨Z2872,Z6816,Z2872,Z2872⟩,⟨Z3721,(R Z7530 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z185,Z4010,Z7837,Z185⟩,⟨(R u25 Z1312 25),Z5056,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2165,Z6130,Z2165,Z2165⟩,⟨Z3101,(R (R Z7050 u10 10) u74 74),Z3101,Z3101⟩⟩,⟨⟨Z379,Z4230,Z379,Z379⟩,⟨(R u32 Z1534 32),Z5432,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u110 110),Z6426,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7199 u10 10) u13 13) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z765,Z4478,Z765,Z765⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5681 u103 103),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6725,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3515,(R (R Z7410 u13 13) u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4720,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1905,Z5848,Z1905,Z1905⟩,⟨Z2947,Z6872,Z2947,Z2947⟩,⟨Z3769,(R (R Z7551 u41 41) u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,⟨(R u75 Z1396 75),Z5187,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2226,(R (R (R Z6176 u10 10) u13 13) u74 74),Z2226,Z2226⟩,⟨Z3133,(R Z7089 u82 82),Z3133,Z3133⟩⟩,⟨⟨(R u75 Z544 75),Z4290,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1575 32),(R Z5473 u103 103),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z6569,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,(R (R (R Z7220 u10 10) u41 41) u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4538,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1761,Z5739,Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R (R Z6754 u10 10) u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,(R Z7458 u13 13),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1163 21),Z4758,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u54 Z1943 54),Z5938,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2988,(R (R (R Z6902 u10 10) u13 13) u74 74),Z2988,Z2988⟩,⟨Z3827,Z7601,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,⟨(R u96 Z1440 96),Z5363,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R (R Z6230 u10 10) u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u54 Z3166 54),Z7133,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R Z617 u74 74),Z4350,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1607 96),Z5505,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),Z6616,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R (R Z7259 u10 10) u74 74),Z3397,Z3397⟩⟩,⟨⟨Z992,Z4598,Z992,Z992⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6793 u82 82),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3658,(R Z7488 u13 13),Z3658,Z3658⟩⟩,⟨⟨(R u32 Z1206 32),Z4817,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1991,(R Z6001 u41 41),Z1991,Z1991⟩,⟨Z3015,(R (R Z6952 u41 41) u82 82),Z3015,Z3015⟩,⟨Z3862,Z7757,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3886,Z7806,Z158⟩,⟨(R u25 Z1255 25),Z4924,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2076 112),(R Z6074 u41 41),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3077,Z7025,Z3077,Z3077⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨(R Z1516 u85 85),Z5412,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2319 u13 13),(R (R Z6376 u41 41) u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3248,Z7168,Z3248,Z3248⟩⟩,⟨⟨Z705,Z4430,Z705,Z705⟩,⟨(R u96 Z1653 96),Z5585,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2520 113),Z6700,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,(R (R Z7288 u10 10) u74 74),Z3488,Z3488⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4678,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1865,Z5813,Z1865,Z1865⟩,⟨(R Z2887 u118 118),Z6842,(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3735,(R Z7535 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4026,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5067,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6138,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3106,(R Z7069 u13 13),Z3106,Z3106⟩⟩,⟨⟨Z385,Z4246,Z385,Z385⟩,⟨(R u96 Z1548 96),Z5455,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6448,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7205 u10 10) u74 74) u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z774,Z4494,Z774,Z774⟩,⟨Z1749,Z5706,Z1749,Z1749⟩,⟨Z2669,(R Z6734 u82 82),Z2669,Z2669⟩,⟨Z3524,(R Z7421 u13 13),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4732,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R Z1919 u103 103),Z5863,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2958,Z6880,Z2958,Z2958⟩,⟨Z3793,(R Z7562 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4074,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1408 u89 89),Z5213,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2230 75),(R (R Z6202 u10 10) u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3141,(R Z7094 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4306,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5478,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R Z6575 u41 41),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,(R (R Z7225 u10 10) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z936,Z4554,Z936,Z936⟩,⟨Z1770,Z5747,Z1770,Z1770⟩,⟨(R u54 Z2749 54),(R (R Z6758 u10 10) u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3633,(R Z7466 u13 13),Z3633,Z3633⟩⟩,⟨⟨Z1180,Z4770,Z1180,Z1180⟩,⟨Z1957,Z5955,Z1957,Z1957⟩,⟨(R Z2993 u121 121),(R (R Z6908 u10 10) u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩,⟨Z3831,(R Z7612 u41 41),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z294,Z4126,Z294,Z294⟩,⟨(R u96 Z1450 96),Z5371,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z6312 u13 13),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3191,(R Z7138 u41 41),Z3191,Z3191⟩⟩,⟨⟨Z652,Z4366,Z652,Z652⟩,⟨(R u32 Z1628 32),Z5526,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),(R Z6632 u41 41),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R (R Z7264 u10 10) u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1009,Z4614,Z1009,Z1009⟩,⟨Z1839,Z5782,Z1839,Z1839⟩,⟨Z2815,(R (R Z6799 u41 41) u82 82),Z2815,Z2815⟩,⟨Z3665,(R (R Z7494 u41 41) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1215 32),Z4865,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2001,Z6016,Z2001,Z2001⟩,⟨Z3031,(R Z6958 u82 82),Z3031,Z3031⟩,⟨Z3868,Z7770,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3982,Z7816,(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z4956,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6092,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3082,(R (R (R Z7039 u10 10) u74 74) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z4202,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R u32 Z1520 32),Z5416,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,(R Z6394 u82 82),Z2335,Z2335⟩,⟨Z3254,(R (R (R (R Z7188 u10 10) u13 13) u74 74) u82 82),Z3254,Z3254⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4446,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),Z5614,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2556 113),Z6713,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R (R Z7292 u10 10) u74 74),Z3496,Z3496⟩⟩,⟨⟨Z1095,Z4694,Z1095,Z1095⟩,⟨Z1869,(R Z5825 u103 103),Z1869,Z1869⟩,⟨(R Z2892 u118 118),Z6850,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3759,(R (R Z7539 u41 41) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z5107 u103 103),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2189,Z6155,Z2189,Z2189⟩,⟨Z3112,(R Z7078 u13 13),Z3112,Z3112⟩⟩,⟨⟨Z392,Z4260,Z392,Z392⟩,⟨(R u96 Z1558 96),Z5461,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z6543 u41 41),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,(R (R (R Z7209 u10 10) u74 74) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4510,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1753,Z5715,Z1753,Z1753⟩,⟨Z2673,Z6740,Z2673,Z2673⟩,⟨Z3560,(R Z7447 u13 13),Z3560,Z3560⟩⟩,⟨⟨Z1148,Z4737,Z1148,Z1148⟩,⟨Z1924,Z5867,Z1924,Z1924⟩,⟨(R Z2967 u50 50),Z6888,(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3810,(R Z7566 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z281,Z4086,Z281,Z281⟩,⟨(R u32 Z1419 32),Z5268,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2234 75),(R (R (R Z6208 u10 10) u41 41) u74 74),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3152 u121 121),(R Z7100 u41 41),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z565,Z4322,Z565,Z565⟩,⟨(R u96 Z1599 96),(R Z5485 u103 103),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z6588,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3384,(R (R (R Z7250 u10 10) u41 41) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4566,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5751,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6763 u10 10) u74 74),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,⟨Z3642,(R (R Z7472 u13 13) u41 41),Z3642,Z3642⟩⟩,⟨⟨Z1194,Z4775,Z1194,Z1194⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5962 u10 10) u74 74),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2997 u121 121),(R (R Z6914 u10 10) u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩,⟨Z3847,Z7620,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z298,Z4142,Z298,Z298⟩,⟨(R u96 Z1457 96),Z5377,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R (R Z6322 u13 13) u41 41),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7146,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z660,Z4382,Z660,Z660⟩,⟨(R u32 Z1634 32),Z5538,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2481 112),(R Z6644 u41 41),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,(R (R Z7269 u10 10) u74 74),Z3451,Z3451⟩⟩,⟨⟨Z1015,(R Z4630 u103 103),Z1015,Z1015⟩,⟨Z1847,Z5786,Z1847,Z1847⟩,⟨(R (R Z2836 u103 103) u115 115),(R Z6804 u82 82),(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩,⟨Z3680,(R Z7499 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1221 32),Z4904,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6032,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6967,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3873,(R Z7776 u41 41),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39741 ok39741)
