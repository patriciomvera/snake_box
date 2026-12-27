import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37503 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3506545) (lf 9224480013630762303526) (lf 1335435)) (node (lf 16174686383) (lf 6862963500321660567580) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 9372063014101892137072) (lf 14027432137) (lf 14027432137)) (node (lf 1135041811574325428) (lf 78070291742732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 936845490254913678) (lf 1116982327987077144) (lf 137447141605450) (lf 936845490254913678)) (node (lf 9150418326558640242840) (lf 7600842277067709333544) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 1157554856136638478) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663447738) (lf 1108015258624950284) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7600896323561772761134) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 10805133362) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 9224480000436622770190) (lf 3211535) (lf 3211535))) (node (node (lf 97318121824421) (lf 1080981569252753494) (lf 97318121824421) (lf 97318121824421)) (node (lf 936859236700815496) (lf 9371927876426256826426) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639378441399271468) (lf 8707502788712033533960) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3178821) (lf 90164919943204) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109962438312073) (lf 3187075) (lf 134148203823154) (lf 109962438312073)) (node (lf 7717969971) (lf 9371864809538799108124) (lf 7717969971) (lf 7717969971)) (node (lf 1531274456747122756) (lf 882794046778015752) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 136905775440087) (lf 747687700647411724) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12215107736) (lf 1116982328255512604) (lf 12215107736) (lf 12215107736)) (node (lf 137451571470490) (lf 9150548923247225389096) (lf 137451571470490) (lf 137451571470490)) (node (lf 104576584825608357357895706) (lf 1157533966220705818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 8707601871202370748430) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1318945) (lf 927840490224205876) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 1157560357318737988) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 8707610884998695272474) (lf 3440925) (lf 3440925))) (node (node (lf 19998916654) (lf 7379409277394614468624) (lf 19998916654) (lf 19998916654)) (node (lf 59928551710733) (lf 9298122893429356281928) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523472943) (lf 7305649318299359805448) (lf 8523472943) (lf 8523472943)) (node (lf 3195211) (lf 9076689887159191650340) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1215997190170869775) (lf 3539327) (lf 9076689904751377694788) (lf 1215997190170869775)) (node (lf 31339772796967) (lf 7379481342685233922078) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 141298250317836) (lf 16443416773) (lf 16443416773)) (node (lf 66528306077753) (lf 1125991174495322124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 32437673631771) (lf 1134996726899245086) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9297969755648862617644) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 882795691481792545) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889951) (lf 78072305303566) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 8855355988668131672116) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892515) (lf 141303619682378) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 9002893898167406329882) (lf 3162407) (lf 3162407))) (node (node (lf 129754989985965) (lf 7527172381168909221904) (lf 129754989985965) (lf 129754989985965)) (node (lf 52232104534087) (lf 8855419052257054507084) (lf 52232104534087) (lf 52232104534087)) (node (lf 140753663525040) (lf 74773770420232) (lf 140753663525040) (lf 140753663525040)) (node (lf 3375457) (lf 882796790993535014) (lf 3375457) (lf 3375457)))) (node (node (node (lf 927837191354318991) (lf 1080953530431176720) (lf 108858631077958) (lf 927837191354318991)) (node (lf 3825639465) (lf 8043708244528061857822) (lf 3825639465) (lf 3825639465)) (node (lf 16577650887) (lf 693632416597884942) (lf 16577650887) (lf 16577650887)) (node (lf 68727732068411) (lf 108856617779212) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 120407194820747) (lf 1144006675268616232) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 9371873825534146887724) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 1157532867514368038) (lf 6376087631) (lf 6376087631)) (node (lf 3187075) (lf 9076689875064563744782) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 1135017068199903304) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7600959380553625829434) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 74770146230280) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 1107970178648178714) (lf 3309875) (lf 3309875))) (node (node (lf 855780697969049742) (lf 9371765728147973521432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122059683840142) (lf 9298122900026426048596) (lf 122059683840142) (lf 122059683840142)) (node (lf 66528305913909) (lf 1062924286098489352) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309929) (lf 891803992664358950) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 40133852274697) (lf 3309941) (lf 1062957271447273522) (lf 40133852274697)) (node (lf 11879653521) (lf 9371720694350722990108) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 141300398063649) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 1107963581577674764) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147990681) (lf 756694358065217564) (lf 1108019656671526986) (lf 12147990681)) (node (lf 8254906427) (lf 9371765736944066543656) (lf 8254906427) (lf 8254906427)) (node (lf 14564384921) (lf 1107974028549603342) (lf 14564384921) (lf 14564384921)) (node (lf 1144052309766652090) (lf 6051225688587089690638) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10551960982613844549658) (lf 927837191689322542) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105535) (lf 9371783754641110941742) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 17247830066) (lf 778329) (lf 778329)) (node (lf 3375377) (lf 7305649328194964455450) (lf 3375377) (lf 3375377))) (node (node (lf 101716168335497) (lf 1135026963804553306) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081294923) (lf 9298276008120105762874) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 6051225685288554807304) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 1125990074983792676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 134148204068914) (lf 24740957921293)) (node (lf 33538661834789) (lf 8855419025868775440412) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368581) (lf 141296371580936) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371723990) (lf 90164919828492) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14362787998) (lf 774708756708950046) (lf 14362787998) (lf 14362787998)) (node (lf 4094124077) (lf 9372026945722454507560) (lf 4094124077) (lf 4094124077)) (node (lf 16846151899) (lf 141297579786266) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527069) (lf 747675606824828942) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270353) (lf 1116991674574110772) (lf 270353) (lf 270353)) (node (lf 178126521434181) (lf 8855419035764380090414) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810593) (lf 108862456528966) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 882790193923768346) (lf 3359007) (lf 3359007))) (node (node (lf 4094009381) (lf 7527046280379342618640) (lf 4094009381) (lf 4094009381)) (node (lf 59928551661581) (lf 9298276015816687157320) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740366983214) (lf 9076536749378697986056) (lf 1648386740366983214) (lf 1648386740366983214)) (node (lf 3391829) (lf 1098968476817113124) (lf 3391829) (lf 3391829)))) (node (node (node (lf 96216999387275) (lf 756694357259911184) (lf 1098986069003157572) (lf 96216999387275)) (node (lf 135802102669479) (lf 7379508364282998194206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1540282755513507910) (lf 8657453068) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 136905775554777) (lf 6979731468) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738724379) (lf 810740302842593320) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 8043618180232095678508) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 891802896977936420) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 1125977980355887118) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 810742502202319010) (lf 954865386523361338) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 179226167328839) (lf 9298239976024551850036) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906676933) (lf 141303619682408) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 891797395594592282) (lf 3326247) (lf 3326247))) (node (node (lf 401455) (lf 9298077826646756917264) (lf 401455) (lf 401455)) (node (lf 5302214671) (lf 9298239989218691383372) (lf 5302214671) (lf 5302214671)) (node (lf 8255348851) (lf 1125974681821003784) (lf 8255348851) (lf 8255348851)) (node (lf 3490145) (lf 1062940778772709414) (lf 3490145) (lf 3490145)))) (node (node (node (lf 26939175854093) (lf 734172511369134104) (lf 1126008766681661510) (lf 26939175854093)) (node (lf 8120639529) (lf 8043735266125826129950) (lf 8120639529) (lf 8120639529)) (node (lf 16577716439) (lf 1157516373229092878) (lf 16577716439) (lf 16577716439)) (node (lf 69827243499579) (lf 1107994367903711244) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981871590655615114) (lf 837764099630121004) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 9298140892434703007788) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 141298385092646) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1098956382189207566) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652258) (lf 1117004868713644108) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485877828) (lf 9298077849736501100602) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 74773770108936) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506485) (lf 9224434971037418749978) (lf 3506485) (lf 3506485))) (node (node (lf 3288719401) (lf 9371873814539030609944) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9298276022413756923988) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272185396) (lf 1062924286098735112) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3309933) (lf 9224263840848648126502) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1188989886728962057) (lf 3309943) (lf 108856617779250) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 7379508363183486566428) (lf 32439284441139) (lf 32439284441139)) (node (lf 14631485652) (lf 141303753916449) (lf 14631485652) (lf 14631485652)) (node (lf 69826975031351) (lf 882790193923571724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12080873624) (lf 819744752848519196) (lf 1108015258624950376) (lf 12080873624)) (node (lf 8254873627) (lf 9371846801737359360040) (lf 8254873627) (lf 8254873627)) (node (lf 16711885001) (lf 747686059164614682) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 693632412906897422) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12819095707) (lf 1080959579020197934) (lf 12819095707) (lf 12819095707)) (node (lf 2105533) (lf 9298059828740921819182) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 141304022384690) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 9002749782979330211866) (lf 3490065) (lf 3490065))) (node (node (lf 792726454291169416) (lf 1135043456478969976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 181425459019851) (lf 9150503904843137646664) (lf 181425459019851) (lf 181425459019851)) (node (lf 9298240007368016167084) (lf 7305604282303086018568) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227975) (lf 8707745998485074772004) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1206988891270283277) (lf 3473789) (lf 1108015258624950322) (lf 1206988891270283277)) (node (lf 11363716799950966136868) (lf 9372026939125384740892) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 1157559253780561928) (lf 16443482325) (lf 16443482325)) (node (lf 1144050110474928310) (lf 91262820859916) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10330573028833030774792) (lf 837759151492251678) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 7527055302971760164908) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051418) (lf 1157559254988521498) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 9445872510601273245884) (lf 747675610448707598) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319057) (lf 900819991971561526) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 9372026949020989390894) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 1157559257941311558) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 1062934181702942746) (lf 3490079) (lf 3490079))) (node (node (lf 7315234829) (lf 9371720687753653223440) (lf 7315234829) (lf 7315234829)) (node (lf 120960239378628) (lf 8855365009061525962828) (lf 120960239378628) (lf 120960239378628)) (node (lf 7584194641) (lf 7305658325498614562824) (lf 7584194641) (lf 7584194641)) (node (lf 3539285) (lf 1098968476817358884) (lf 3539285) (lf 3539285)))) (node (node (node (lf 113811198713999) (lf 819744752043212816) (lf 1107993268392362052) (lf 113811198713999)) (node (lf 16577454263) (lf 8855274911780210950174) (lf 16577454263) (lf 16577454263)) (node (lf 16577667287) (lf 141300532297740) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 137447141163020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 918826693899681832) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 7600977387255553949740) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1157554857613033508) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 8707745986390446866446) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 1116994973108994106) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 9371783759039157452854) (lf 117661570236615) (lf 117661570236615)) (node (lf 15369543845) (lf 1157560360003092588) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 9224263834251578359834) (lf 3162411) (lf 3162411))) (node (node (lf 385039) (lf 9298122862643030704144) (lf 385039) (lf 385039)) (node (lf 6375989263) (lf 9372081008709192351820) (lf 6375989263) (lf 6375989263)) (node (lf 8255332403) (lf 9002893888271801679880) (lf 8255332403) (lf 8255332403)) (node (lf 3195235) (lf 7305793449980110340134) (lf 3195235) (lf 3195235)))) (node (node (node (lf 82209907429036952849072140) (lf 810737553325326360) (lf 9003074066341757288518) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 9298140884738121613342) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 141296774037518) (lf 5973401673) (lf 5973401673)) (node (lf 13946306040905085960250) (lf 134148203823116) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 1286173) (lf 954857689941966892) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9298276000423524368428) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1157560355305472038) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1098956382189453326) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 981897979403911246) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9298086856935755857978) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 5682236760618164142088) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 747687701452734500) (lf 3350935) (lf 3350935))) (node (node (lf 3288702993) (lf 9372062965723380514840) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 9372062999808240975958) (lf 5436448785) (lf 5436448785)) (node (lf 136905641205973) (lf 9224470989938833129480) (lf 136905641205973) (lf 136905641205973)) (node (lf 3244399) (lf 1107976775717699622) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 110512261243017) (lf 3449251) (lf 1107994367903711282) (lf 110512261243017)) (node (lf 63225878454323) (lf 9371783744745506291740) (lf 63225878454323) (lf 63225878454323)) (node (lf 1786070) (lf 639585922534457352) (lf 1786070) (lf 1786070)) (node (lf 13798732086116386258998) (lf 1062934181702746124) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12282224793) (lf 927831143905607708) (lf 1126035154961088616) (lf 12282224793)) (node (lf 104466222637210) (lf 8855364989270316662824) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978123) (lf 141297579343898) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 7231862345302922264590) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365592731) (lf 819754099167117364) (lf 122608365592731) (lf 122608365592731)) (node (lf 1450145) (lf 9371864819434403758126) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 107762944901188) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 7231871359099246788634) (lf 3473689) (lf 3473689))) (node (node (lf 3959808045) (lf 6420169578360718196752) (lf 3959808045) (lf 3959808045)) (node (lf 51132458688581) (lf 9150512912042392404040) (lf 51132458688581) (lf 51132458688581)) (node (lf 9298240007367613317292) (lf 9076491713382424199176) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457353) (lf 891802891139465252) (lf 3457353) (lf 3457353)))) (node (node (node (lf 25840603766799) (lf 3383707) (lf 891820483325509700) (lf 25840603766799)) (node (lf 16443220149) (lf 6862963501421172195358) (lf 16443220149) (lf 16443220149)) (node (lf 2007253) (lf 88521021014028) (lf 2007253) (lf 2007253)) (node (lf 66528440393785) (lf 91266444738572) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14563877001) (lf 954852741804097566) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 9371729710346070769708) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 1125988427864424474) (lf 8389369947) (lf 8389369947)) (node (lf 8523833407) (lf 9224119712466432475150) (lf 8523833407) (lf 8523833407))) (node (node (lf 29140078370853) (lf 981884785264377910) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 9371765743541136310324) (lf 125358554284229) (lf 125358554284229)) (node (lf 1892581) (lf 1157562556476244038) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 7305793443383040573466) (lf 3227941) (lf 3227941))) (node (node (lf 130304812884133) (lf 9371765723749927010320) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815684) (lf 8855392030659290234956) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722695729) (lf 9076545756577952743432) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359067) (lf 9076861023945032040484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 113811198828687) (lf 927831143100301328) (lf 9224434994127162933316) (lf 113811198828687)) (node (lf 3825655861) (lf 8043681222930297585694) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 141303619682316) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979507) (lf 1062957271447273484) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 102814874558603) (lf 981877088682983464) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341883) (lf 9298077842039919706156) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 1157560355171254308) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 891790796511559694) (lf 2105599) (lf 2105599))) (node (node (lf 161631833489447) (lf 927851485340483656) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1157562559697469558) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 1107970178647932954) (lf 3326251) (lf 3326251))) (node (node (lf 855780697969049742) (lf 9372080975723843518480) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 9298239990318203011150) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727329415253) (lf 891787499989942280) (lf 68727329415253) (lf 68727329415253)) (node (lf 3342691) (lf 9002893904764476096550) (lf 3342691) (lf 3342691)))) (node (node (node (lf 114910844559503) (lf 918823944382414872) (lf 9224480031222948347974) (lf 114910844559503)) (node (lf 16711622837) (lf 9372062969021915398174) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 88520216100878) (lf 8120901717) (lf 8120901717)) (node (lf 140204578791643) (lf 134148204068876) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 85837127663781805736280076) (lf 1116987276527599660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 8855256906177794457646) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 108856349179937) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 9076861011850404134926) (lf 3178765) (lf 3178765))) (node (node (lf 57727112224777) (lf 1144027565989544014) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 8855401027962940342330) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 7231763262812585050120) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473729) (lf 747687705076613156) (lf 3473729) (lf 3473729))) (node (node (lf 7583703057) (lf 7600770212876601507868) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9298276025712291807322) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982748884) (lf 747675606019325964) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3375473) (lf 1107976775717945382) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1327242) (lf 3539313) (lf 891820483057057842) (lf 1327242)) (node (lf 11879686313) (lf 7527046286976412385308) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 9372081028500401651824) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040562678857908) (lf 78072305008652) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7674638256168252850312) (lf 1134996726496591896) (lf 1099008059235991626) (lf 7674638256168252850312)) (node (lf 1531963) (lf 8855220874082240544808) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1098956382188871694) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 1126029657402867724) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 837765199141748782) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 8043618181331607306286) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 17247584306) (lf 14966972575) (lf 14966972575)) (node (lf 3244303) (lf 6125057707475405668378) (lf 3244303) (lf 3244303))) (node (node (lf 101716168335525) (lf 1117010366271782998) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 9150666026733141884986) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873069) (lf 9002650693891923230728) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 90166933209124) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900812294652559497) (lf 3219847) (lf 135247849668658) (lf 900812294652559497)) (node (lf 7718002739) (lf 8855364982673246896156) (lf 7718002739) (lf 7718002739)) (node (lf 1531287651155116117) (lf 1157532865501102088) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905775308983) (lf 90163309215756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14362591384) (lf 1134996726765027356) (lf 14362591384) (lf 14362591384)) (node (lf 137451705688218) (lf 9298140890235679752232) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846135515) (lf 88521021407258) (lf 16846135515) (lf 16846135515)) (node (lf 139105067245789) (lf 9002749776382260445198) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270367) (lf 954862087988478004) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 9371873826633658515502) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810649) (lf 1157562556342026308) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 9002758790178584969242) (lf 3473693) (lf 3473693))) (node (node (lf 1417261) (lf 8043492064049366286352) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 9150666034429723279432) (lf 59928820162629) (lf 59928820162629)) (node (lf 201219084517454) (lf 738665110645800968) (lf 201219084517454) (lf 201219084517454)) (node (lf 3244363) (lf 9224263839749136498724) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1216014783430656015) (lf 734170311808974864) (lf 9224263857341322543172) (lf 1216014783430656015)) (node (lf 34638307680295) (lf 7600842271570151194654) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 141298384551948) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 107756703334412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859676187) (lf 1144003926154002462) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 882795697723179044) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889919) (lf 1062927584633176078) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 125905692598437) (lf 900822190994817082) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468220762757857351) (lf 9371864822732938641460) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925283) (lf 141303753916490) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 9076680874462378754074) (lf 3211559) (lf 3211559))) (node (node (lf 129754989961380) (lf 7600959357463881646096) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302214727) (lf 9298140910026889052236) (lf 5302214727) (lf 5302214727)) (node (lf 140753663295664) (lf 1062924286098292744) (lf 140753663295664) (lf 140753663295664)) (node (lf 3408225) (lf 891803990382493734) (lf 3408225) (lf 3408225)))) (node (node (node (lf 927837191354310794) (lf 1116982327450206224) (lf 1062958370958950470) (lf 927837191354310794)) (node (lf 3825639449) (lf 8855364983772758523934) (lf 3825639449) (lf 3825639449)) (node (lf 1761479) (lf 738678859104550926) (lf 1761479) (lf 1761479)) (node (lf 68727731871803) (lf 108858631045132) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073901723) (lf 783720904101576748) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 9150539918246993887276) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 1157533967026012198) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 9224263827654508593166) (lf 3219847) (lf 3219847))) (node (node (lf 819750800968704162) (lf 1144024267454660680) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 57729796874311) (lf 9371846811632964010042) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 882780298318807048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 1125984577426096154) (lf 3326259) (lf 3326259))) (node (node (lf 104465350049934) (lf 8043618169236979400728) (lf 104465350049934) (lf 104465350049934)) (node (lf 1712209) (lf 9371909876321398472788) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1098953083654324232) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342697) (lf 8707755006783841157158) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 40134926016521) (lf 3211639) (lf 1098986069003108402) (lf 40134926016521)) (node (lf 16174686377) (lf 7600842270470639566876) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 17247584289) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 738675003700232204) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295474329) (lf 774708756574732316) (lf 1126034055449444426) (lf 14295474329)) (node (lf 3959840795) (lf 8043618178033072422952) (lf 3959840795) (lf 3959840795)) (node (lf 14564368585) (lf 1157560353694859278) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 6125012664882062114830) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 954858789453594670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 7600959373956556062766) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 141303082745906) (lf 778321) (lf 778321)) (node (lf 3408145) (lf 738675006250450970) (lf 3408145) (lf 3408145))) (node (node (lf 101716168319113) (lf 1117024659922944112) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290627659) (lf 9372062984415078187066) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057627309) (lf 6125012661583527231496) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342661) (lf 7305793448880598712356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 135247849914418) (lf 42333143965709)) (node (lf 64324987412517) (lf 9150566931048665137180) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 88519813693448) (lf 16443449557) (lf 16443449557)) (node (lf 1144050661371723958) (lf 90166933094412) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1253401) (lf 783715955963707422) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9298275998224501112872) (lf 4094124061) (lf 4094124061)) (node (lf 14967070875) (lf 1062938033081122842) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131228) (lf 7231871352502177021966) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319071) (lf 1135006073083625524) (lf 1319071) (lf 1319071)) (node (lf 178126521466949) (lf 9371927869829187059758) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777873) (lf 141300532576326) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 891797393312727066) (lf 3408159) (lf 3408159))) (node (node (lf 3020201997) (lf 7600833256674315042832) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 9372062992111659581512) (lf 130306155323589) (lf 130306155323589)) (node (lf 201219084238894) (lf 9224110701968642834440) (lf 201219084238894) (lf 201219084238894)) (node (lf 3424597) (lf 1107975676206071844) (lf 3424597) (lf 3424597)))) (node (node (node (lf 113809185431691) (lf 774708755769425936) (lf 1107993268392116292) (lf 113809185431691)) (node (lf 16577405111) (lf 8043591150937750011934) (lf 16577405111) (lf 16577405111)) (node (lf 1540295950055702615) (lf 107762944606220) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 136905641107641) (lf 129749620244492) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959676955) (lf 819747502097350696) (lf 3959676955) (lf 3959676955)) (node (lf 16980091053) (lf 7527172396562072010796) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1157533966891794468) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118423230) (lf 7305793436785970806798) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1026915284316102818) (lf 963872585778118714) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118211393167559) (lf 9372026952319524274228) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 141303753916520) (lf 15906676901) (lf 15906676901)) (node (lf 3424553) (lf 8707755000186771390490) (lf 3424553) (lf 3424553))) (node (node (lf 3154436111) (lf 9371864802941729341456) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9372026965513663807564) (lf 6375989319) (lf 6375989319)) (node (lf 7852679219) (lf 7305793433487435923464) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 1098969576328544294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 44531361898509) (lf 756694357796782104) (lf 1062958370959196230) (lf 44531361898509)) (node (lf 8120639513) (lf 8043744273325080887326) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 78068681285646) (lf 16577650887) (lf 16577650887)) (node (lf 67627683373115) (lf 1126008766681628684) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 981886983952629915) (lf 900814494413422636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 9150666019036560490540) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1157554857747251238) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 1107963581578166286) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 1135019267223158860) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 9371864826031473524794) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598065704) (lf 1062924286097981448) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359035) (lf 9076897047244492931098) (lf 3359035) (lf 3359035))) (node (node (lf 3288719377) (lf 9298122867041077215256) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 9372081013107238862932) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781667380) (lf 1098953083654569992) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3342701) (lf 91266445033510) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 92919001391241) (lf 3375481) (lf 108858631045170) (lf 92919001391241)) (node (lf 3691421747) (lf 7527109337371195686940) (lf 3691421747) (lf 3691421747)) (node (lf 14631485652) (lf 74775447830536) (lf 14631485652) (lf 14631485652)) (node (lf 13798732086666477846614) (lf 891797393312530444) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14228357272) (lf 837759151358033948) (lf 1126029657402867816) (lf 14228357272)) (node (lf 94905178124558541550665754) (lf 8855355982071061905448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 1157516374034399258) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019293) (lf 9224065669270903930894) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966579355) (lf 1116988376039227438) (lf 14966579355) (lf 14966579355)) (node (lf 1515697) (lf 9371846805035894243374) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 891820489163980868) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 9076536759274302636058) (lf 3522833) (lf 3522833))) (node (node (lf 828755251310133384) (lf 1144050655733727352) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 9298077857433082495048) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 693629114372014088) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260743) (lf 9002893903664964468772) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1207006484530069517) (lf 3506557) (lf 1108019656671526962) (lf 1207006484530069517)) (node (lf 12416622757) (lf 9372062967922403770396) (lf 12416622757) (lf 12416622757)) (node (lf 1810645) (lf 1157560353292206088) (lf 1810645) (lf 1810645)) (node (lf 2039929) (lf 882796790993436684) (lf 2039929) (lf 2039929))) (node (node (lf 1253513) (lf 900809546275553310) (lf 1253513) (lf 1253513)) (node (lf 8389107765) (lf 7600842279266732589100) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1107974029354909722) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 8707610878401625505806) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 918834390481076278) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9298276001523035996206) (lf 125908377247941) (lf 125908377247941)) (node (lf 1712289) (lf 1107994370789785670) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 1098962979258777626) (lf 3522847) (lf 3522847))) (node (node (lf 59927477723173) (lf 7379481334988652527632) (lf 59927477723173) (lf 59927477723173)) (node (lf 129756332400836) (lf 9150512914241415659596) (lf 129756332400836) (lf 129756332400836)) (node (lf 7584194609) (lf 747672309900558344) (lf 7584194609) (lf 7584194609)) (node (lf 3359063) (lf 1107975676206317604) (lf 3359063) (lf 3359063)))) (node (node (node (lf 96217938911371) (lf 837759150552727568) (lf 1126007667170279492) (lf 96217938911371)) (node (lf 16577388711) (lf 9297996769550045495326) (lf 16577388711) (lf 16577388711)) (node (lf 1777879) (lf 17247584268) (lf 1777879) (lf 1777879)) (node (lf 1153058410315055288) (lf 891820483057057804) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87421711769739) (lf 927833893154439208) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341815) (lf 8043699245025388494892) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 1098968476816801825) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 9002893891570336563214) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 126457663258823) (lf 9371846809433940754486) (lf 126457663258823) (lf 126457663258823)) (node (lf 1099008066820014244) (lf 1157562559026380908) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195179) (lf 84669375266842) (lf 3195179) (lf 3195179))) (node (node (lf 3154436111) (lf 9372026932528314974224) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 9298140911126400680014) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 9076680864566774104072) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 882796791396335654) (lf 3228003) (lf 3228003)))) (node (node (node (lf 82209907429036952849072136) (lf 819744752580083736) (lf 9224434995226674561094) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 9371927861033094037534) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 882794047180668942) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140443) (lf 135247849668620) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 33537051025421) (lf 963864889196724268) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 1157562554328760358) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 1107963581578412046) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 1080977171206242382) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 9371873833230728282170) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 6051171642093026263048) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 7231871364596804927524) (lf 3375425) (lf 3375425))) (node (node (lf 7583703085) (lf 9372080980121890029592) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 9372081014206750490710) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 9224479997138087886856) (lf 136905641074869) (lf 136905641074869)) (node (lf 3285391) (lf 1125991174495617062) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 92369178460297) (lf 3473785) (lf 1126008766681628722) (lf 92369178460297)) (node (lf 7717953587) (lf 8043699236229295472668) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 747686057956655112) (lf 1744981) (lf 1744981)) (node (lf 140204444672231) (lf 1098962979258581004) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14429708441) (lf 963859940924637212) (lf 9224480056511715786868) (lf 14429708441)) (node (lf 137451705696443) (lf 9150512894450206359592) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195851) (lf 882794047985975322) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658288700) (lf 7305649321597894688782) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095695) (lf 837768497676632116) (lf 12819095695) (lf 12819095695)) (node (lf 2105521) (lf 8043708253324154880046) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 141300398358596) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 7305658335394219212826) (lf 3490073) (lf 3490073))) (node (node (lf 163831125229612) (lf 7600761199080276983824) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928551710789) (lf 9298086864632337252424) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523751503) (lf 9224065665972369047560) (lf 8523751503) (lf 8523751503)) (node (lf 3490121) (lf 891802893152731172) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43432789811215) (lf 3408255) (lf 891820485338775620) (lf 43432789811215)) (node (lf 16443154597) (lf 7527046288075924013086) (lf 16443154597) (lf 16443154597)) (node (lf 14564368581) (lf 141297579147276) (lf 14564368581) (lf 14564368581)) (node (lf 66528440295513) (lf 1062940778772611084) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416393353) (lf 963859941058854942) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 7527082324569524437036) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 1125984577896005658) (lf 6241869853) (lf 6241869853)) (node (lf 8523800671) (lf 882783596854001678) (lf 8523800671) (lf 8523800671))) (node (node (lf 160531650773029) (lf 1080963977066709046) (lf 160531650773029) (lf 160531650773029)) (node (lf 125358554316997) (lf 8043618184630142189620) (lf 125358554316997) (lf 125358554316997)) (node (lf 1925349) (lf 8657895498) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 882790194326568986) (lf 3260709) (lf 3260709))) (node (node (lf 103365905588388) (lf 7527109330774125920272) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 9371900864724097204300) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 882780298319118344) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3391835) (lf 9224434976534976888868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 783713206245908618) (lf 954852740864573456) (lf 9076897070334237114436) (lf 783713206245908618)) (node (lf 3825655849) (lf 8043699237328807100446) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 141303753916428) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 1098986069003108364) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407060603019) (lf 1080956280485314600) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309023) (lf 9371864818334892130348) (lf 4228309023) (lf 4228309023)) (node (lf 9298154428528259072156) (lf 1125990077601628196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2105597) (lf 891790798524825614) (lf 2105597) (lf 2105597))) (node (node (lf 161631833538599) (lf 963880282359513160) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 9372026953419035902006) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255433986214) (lf 639585914816921608) (lf 135255433986214) (lf 135255433986214)) (node (lf 3162419) (lf 1125984577425850394) (lf 3162419) (lf 3162419))) (node (node (lf 104465417232550) (lf 8043483061248158040088) (lf 104465417232550) (lf 104465417232550)) (node (lf 114363102445710) (lf 9298276019115222040654) (lf 114363102445710) (lf 114363102445710)) (node (lf 68727329415221) (lf 8707754990291166740488) (lf 68727329415221) (lf 68727329415221)) (node (lf 3178857) (lf 9076680881059448520742) (lf 3178857) (lf 3178857)))) (node (node (node (lf 114910844559497) (lf 927831143637172248) (lf 129749620686922) (lf 114910844559497)) (node (lf 12416524441) (lf 9372080983420424912926) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 141296774234126) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 135247849914380) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10478164998020239958028) (lf 1135001675037114412) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 9150404811357684154414) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 108862456250418) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 9224434964440348983310) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999369) (lf 963886879429279828) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 8855419042361449857082) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441600868428) (lf 7305550239107557474312) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3506497) (lf 9224119724561060380708) (lf 3506497) (lf 3506497))) (node (node (lf 11879702701) (lf 8043492070646436053020) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 9372063002007264231514) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982748852) (lf 78068681129996) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3441009) (lf 9076861025044543668262) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 1122313) (lf 3178869) (lf 107757106135090) (lf 1122313)) (node (lf 11879686289) (lf 8855211860285916020764) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 9372081032898448162936) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1062927584632881164) (lf 2023543) (lf 2023543))) (node (node (lf 936845490254913672) (lf 1144003925751349272) (lf 1108015258624950346) (lf 936845490254913672)) (node (lf 4094124059) (lf 9150368779262130241576) (lf 4094124059) (lf 4094124059)) (node (lf 14564384969) (lf 1098956383061966862) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034554964132026) (lf 1108019656671526924) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 900815593925050414) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 8855274920576303972398) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 6979731489) (lf 17114587295) (lf 17114587295)) (node (lf 3293455) (lf 738675004639838234) (lf 3293455) (lf 3293455))) (node (node (lf 92919941079177) (lf 1135024764781297750) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211819656) (lf 9298239979323086733370) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130307900154029) (lf 9076437670186895654920) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227973) (lf 1062939679261081636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10403045515) (lf 3244411) (lf 137447141359666) (lf 10403045515)) (node (lf 11289920815357227335731) (lf 8855401011470265925660) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1531287651155091524) (lf 891801246032773128) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 140204310323415) (lf 882795691481792524) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117659959279768) (lf 1144003926019784732) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548349) (lf 9150666016837537234984) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 141297579540506) (lf 14832853147) (lf 14832853147)) (node (lf 139105067245757) (lf 9076536752677232869390) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 981883685752750132) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 9150548926545760272430) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 108862456283206) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 9076545766473557393434) (lf 3490077) (lf 3490077))) (node (node (lf 3288703013) (lf 8855148803294062952464) (lf 3288703013) (lf 3288703013)) (node (lf 44535388872717) (lf 9298239987019668127816) (lf 44535388872717) (lf 44535388872717)) (node (lf 201219084517422) (lf 738665112659066888) (lf 201219084517422) (lf 201219084517422)) (node (lf 3293515) (lf 90166933405732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1216014783430770703) (lf 734172510832263184) (lf 107759119450180) (lf 1216014783430770703)) (node (lf 65424633258023) (lf 8043564129339985739806) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 3355713548) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445145505848) (lf 108856349179916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 774711505823563816) (lf 3959660571) (lf 3959660571)) (node (lf 12685058205) (lf 7527109346167288709164) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 882795695575695396) (lf 6241755165) (lf 6241755165)) (node (lf 140204310257855) (lf 1098956382189010958) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125906229469349) (lf 918836589504331834) (lf 125906229469349) (lf 125906229469349)) (node (lf 179225630408775) (lf 8855419039062914973748) (lf 179225630408775) (lf 179225630408775)) (node (lf 128658297356450) (lf 141304022384714) (lf 128658297356450) (lf 128658297356450)) (node (lf 3227943) (lf 9224254827052323602458) (lf 3227943) (lf 3227943))) (node (node (lf 1062952877965025444) (lf 9371846788543219826704) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 43435743043599) (lf 9371927886321861476428) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011597390000) (lf 1098953083654127624) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3440993) (lf 91264431570982) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187857) (lf 1134996725959720976) (lf 1098987168514785350) (lf 1187857)) (node (lf 8120639541) (lf 9371873817837565493278) (lf 8120639541) (lf 8120639541)) (node (lf 2023639) (lf 738668412871671822) (lf 2023639) (lf 2023639)) (node (lf 69827243696219) (lf 1062958370958917644) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 120409073868939) (lf 810742501865848876) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 9298113870836938735660) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 141298384846886) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 78072305500174) (lf 3252619) (lf 3252619))) (node (node (lf 1035923583082487970) (lf 927853684363739212) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729259986953) (lf 8043699252721969889338) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 891787497707765768) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391797) (lf 9003074042152501477402) (lf 3391797) (lf 3391797))) (node (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 9298239993616737894484) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681428) (lf 1107960283043282952) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3178861) (lf 9002902911963730853926) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 40134926082057) (lf 3252619) (lf 1107993268392067122) (lf 40134926082057)) (node (lf 16174686353) (lf 8855220867485170778140) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 17247830049) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440148023) (lf 747682203089190924) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295670937) (lf 783715955829489692) (lf 1126035154961088586) (lf 14295670937)) (node (lf 8254873651) (lf 9297996775047603634216) (lf 8254873651) (lf 8254873651)) (node (lf 16711885013) (lf 1157562552718147598) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 693632411296284686) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960982613844549646) (lf 963865988708352046) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548465) (lf 8855337970971087274030) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 141303619682354) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 738675008263716890) (lf 3440913) (lf 3440913))) (node (node (lf 6789194545579406164104) (lf 1135039058432458864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 9372080998813587701818) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104127393965) (lf 693629112761401352) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162439) (lf 882795691884707876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217707533) (lf 3416479) (lf 137447141605426) (lf 42334217707533)) (node (lf 64325524299813) (lf 9298140883638609985564) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777877) (lf 141296371826696) (lf 1777877) (lf 1777877)) (node (lf 1144050661371592886) (lf 1062939679260966924) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1261056277933719577) (lf 810737553727979550) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107771) (lf 9372062974519473537064) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 1157554856941944858) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513900345000124) (lf 7305658328797149446158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319069) (lf 1144013272338382900) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 9150666020136072118318) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 1062958374515998790) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 84667361804314) (lf 3440927) (lf 3440927))) (node (node (lf 7315234853) (lf 8043555114444149587984) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629957) (lf 9372081006510169096264) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 747672308289945608) (lf 1974385) (lf 1974385)) (node (lf 3473749) (lf 1125990074983989284) (lf 3473749) (lf 3473749)))) (node (node (node (lf 96217938927759) (lf 783715955024183312) (lf 1126007667170033732) (lf 96217938927759)) (node (lf 12819292327) (lf 8043600158137004769310) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822150) (lf 141300398063628) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1153058410315284696) (lf 134148203626508) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107160603) (lf 837761900606865448) (lf 6107160603) (lf 6107160603)) (node (lf 16980091037) (lf 8855337969871575646252) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 141298250629156) (lf 16980353243) (lf 16980353243)) (node (lf 1153061708849987774) (lf 882783597256802318) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1026919682362613922) (lf 981886984287633466) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127007486189767) (lf 9372080995515052818484) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 141304022384744) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 9002902905366661087258) (lf 3457321) (lf 3457321))) (node (node (lf 385063) (lf 8043708236831480463376) (lf 385063) (lf 385063)) (node (lf 52232104501263) (lf 9298276018015710412876) (lf 52232104501263) (lf 52232104501263)) (node (lf 8255365235) (lf 882780298721918984) (lf 8255365235) (lf 8255365235)) (node (lf 3539297) (lf 1107976775717503014) (lf 3539297) (lf 3539297)))) (node (node (node (lf 26939175854089) (lf 774708756306296856) (lf 1107994367903989830) (lf 26939175854089)) (node (lf 12416639157) (lf 8855419026968287068190) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 88520215904270) (lf 1777753) (lf 1777753)) (node (lf 13946306041455445950554) (lf 6979928076) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 981886983818403978) (lf 918828892922937388) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 9298239971626505338924) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1098969576328445985) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 1125977980356083726) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663461) (lf 1144026466477916236) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 8043708259921224646714) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 1098953083653816328) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 9224470999834437779482) (lf 3391803) (lf 3391803))) (node (node (lf 7583703087) (lf 8855419023669752184856) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 9298239994716249522262) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 1107960283043528712) (lf 139104933028053) (lf 139104933028053)) (node (lf 3162479) (lf 1062940778772906022) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 110511187435657) (lf 3408249) (lf 1062958370958917682) (lf 110511187435657)) (node (lf 63225610018867) (lf 8043618171436002656284) (lf 63225610018867) (lf 63225610018867)) (node (lf 1753300) (lf 141296371073032) (lf 1753300) (lf 1753300)) (node (lf 13798732086666477846582) (lf 84667361607692) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 14228553880) (lf 900809546141335580) (lf 1108019656671527016) (lf 14228553880)) (node (lf 138001394393243) (lf 9298077839840896450600) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 88521021210650) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019261) (lf 6125057700878335901710) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 105014032031887) (lf 1135002774548742190) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515681) (lf 8855355985369596788782) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 1157533969039278148) (lf 663585) (lf 663585)) (node (lf 3408153) (lf 9224110711864247484442) (lf 3408153) (lf 3408153))) (node (node (lf 828759099802173576) (lf 1144052854756982908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535388921925) (lf 9371864833728054919240) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368015970476) (lf 693629116385280008) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293511) (lf 9076680879959936892964) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1207006484530167821) (lf 3539325) (lf 1126034055449444402) (lf 1207006484530167821)) (node (lf 12685058213) (lf 9372080982320913285148) (lf 12685058213) (lf 12685058213)) (node (lf 16443416773) (lf 1157562552315494408) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393833) (lf 891803990382395404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1515673) (lf 918823944785068062) (lf 1515673) (lf 1515673)) (node (lf 4094009373) (lf 8855220876281263800364) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 1157560354500165658) (lf 6241869909) (lf 6241869909)) (node (lf 8523833463) (lf 9002758783581515202574) (lf 8523833463) (lf 8523833463))) (node (node (lf 1368227) (lf 927841589735833654) (lf 1368227) (lf 1368227)) (node (lf 116561924391109) (lf 9372062977818008420398) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445732885817342951584) (lf 1157560357452955718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 1107970178647736346) (lf 3178789) (lf 3178789))) (node (node (lf 59926403915789) (lf 7600842263873569800208) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137731789) (lf 9298086866831360507980) (lf 129757137731789) (lf 129757137731789)) (node (lf 7584161873) (lf 747672311913824264) (lf 7584161873) (lf 7584161873)) (node (lf 3424599) (lf 1125990074984235044) (lf 3424599) (lf 3424599)))) (node (node (node (lf 113810124955787) (lf 900809545336029200) (lf 9003074065242245660740) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 9371783745845017919518) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 17247830028) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 107757106135052) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 102815008792731) (lf 954855490918711336) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 8855355984270085161004) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1098968477689872420) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 9076680867865308987406) (lf 1056889) (lf 1056889))) (node (node (lf 1324087980348211239) (lf 1144016570873266234) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 126458200129735) (lf 9371864823832450269238) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 1157560360539963508) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 1062934181703139354) (lf 3244331) (lf 3244331))) (node (node (lf 97318524477583) (lf 9298275985030361579536) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 9371927887421373104206) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867123) (lf 9224254817156718952456) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260771) (lf 882796793409601574) (lf 3260771) (lf 3260771)))) (node (node (node (lf 82209907429036952849055752) (lf 837759151089598488) (lf 9076897071433748742214) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 9298239963929923944478) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 891801246435426318) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 137447141359628) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 51129237069837) (lf 981879287706239020) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 7600878309163263246382) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 107762944606258) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1125977980356329486) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241161) (lf 1117005968225271886) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 8043735281518988918842) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 6124958618387998687240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 7305658340891777351716) (lf 3408193) (lf 3408193))) (node (node (lf 3288670225) (lf 6346391615862070296604) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 9298239996915272777818) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 693632409685573644) (lf 139104664330421) (lf 139104664330421)) (node (lf 3309935) (lf 1062940778773151782) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 109961364504713) (lf 3506553) (lf 6979928114) (lf 109961364504713)) (node (lf 3959873587) (lf 8855355975473992138780) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610181) (lf 1157516372826439688) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672215) (lf 1107970178647539724) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429905049) (lf 981874339434151964) (lf 14429905049) (lf 14429905049)) (node (lf 1126004373065261210) (lf 9371873823335123632168) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1157532866709061658) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 738668409180684302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14966579343) (lf 900818892459933748) (lf 14966579343) (lf 14966579343)) (node (lf 2105505) (lf 8855364992568851546158) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 1157554859760517188) (lf 1827025) (lf 1827025)) (node (lf 3375389) (lf 747682205505208346) (lf 3375389) (lf 3375389))) (node (node (lf 19998818348) (lf 9371648630159615164432) (lf 19998818348) (lf 19998818348)) (node (lf 42336231399437) (lf 9371873840927309676616) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751471) (lf 738665109035188232) (lf 8523751471) (lf 8523751471)) (node (lf 3539273) (lf 8707755005684329529380) (lf 3539273) (lf 3539273)))) (node (node (node (lf 43433863553039) (lf 3441023) (lf 8707755023276515573828) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8043555122140730982430) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 90162369667084) (lf 16443449557) (lf 16443449557)) (node (lf 66528440295481) (lf 1098969576328445964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 1080953531370700830) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 7822230229749414133804) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 1157562553523453978) (lf 6241820749) (lf 6241820749)) (node (lf 8523800639) (lf 891790796242960398) (lf 8523800639) (lf 8523800639))) (node (node (lf 160532187643941) (lf 1116992774085738550) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 9150485879449511854132) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 17247830090) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 882790196339834906) (lf 3309861) (lf 3309861))) (node (node (lf 1062952877965025444) (lf 8043618164838932889616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139655) (lf 8855401037858544992332) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057660081) (lf 891787497708077064) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539291) (lf 9076897052742051069988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 927828394321764490) (lf 963859940119330832) (lf 9224471022924181962820) (lf 927828394321764490)) (node (lf 3825655833) (lf 8855355976573503766558) (lf 3825655833) (lf 3825655833)) (node (lf 16577716439) (lf 141304022384652) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979451) (lf 1107993268392067084) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073885339) (lf 1116985077504344104) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 8855364991469339918380) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1157562554194542628) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 8707754993589701623822) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 1080973872671359048) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 9372062982216054931510) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 738665108095467528) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 1062934181703385114) (lf 3227955) (lf 3227955))) (node (node (lf 96768768655502) (lf 8043492068447412797464) (lf 96768768655502) (lf 96768768655502)) (node (lf 122059751022734) (lf 9372062995410194464846) (lf 122059751022734) (lf 122059751022734)) (node (lf 68727597867093) (lf 9224263824355973709832) (lf 68727597867093) (lf 68727597867093)) (node (lf 3211625) (lf 9224254833649393369126) (lf 3211625) (lf 3211625)))) (node (node (node (lf 792721505079378056) (lf 963859940656201752) (lf 134148204068938) (lf 792721505079378056)) (node (lf 16711622825) (lf 8855211866882985787432) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 88520216346638) (lf 8120901705) (lf 8120901705)) (node (lf 138004481663163) (lf 137447141605388) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12684861595) (lf 1144008874291871788) (lf 12684861595) (lf 12684861595)) (node (lf 499745) (lf 9371765740242601426990) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 108860308766770) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 9076897040647423164430) (lf 3293453) (lf 3293453))) (node (node (lf 89464347826477860678582280) (lf 1117009266760155220) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972891882211819716) (lf 9150566947541339553850) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1639378441600868396) (lf 639585918843469832) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3522881) (lf 882795691481907236) (lf 3522881) (lf 3522881))) (node (node (lf 11879702697) (lf 8855148809891132719132) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 9372081016405773746266) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 882783596853706764) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3457393) (lf 9076897053841562697766) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 22541666230281) (lf 3277173) (lf 107759119401010) (lf 22541666230281)) (node (lf 16174686381) (lf 9297933718055750565916) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 10805583884) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511283) (lf 1098956382188716044) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 417819) (lf 734173611149213724) (lf 1126029657402867786) (lf 417819)) (node (lf 4228341787) (lf 9371729708147047514152) (lf 4228341787) (lf 4228341787)) (node (lf 16711885015) (lf 1157559254183215118) (lf 16711885015) (lf 16711885015)) (node (lf 1135045110511911098) (lf 1126034055449444364) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10551960966121102983182) (lf 918829992434565166) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1564833) (lf 9297996778346138517550) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 10805379122) (lf 778333) (lf 778333)) (node (lf 3326223) (lf 7231862351899992031258) (lf 3326223) (lf 3326223))) (node (node (lf 97318121824393) (lf 1144031964036055126) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211803272) (lf 9372026955618059157562) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091597) (lf 9224011622776840503304) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260741) (lf 1107975676205875236) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10335928459) (lf 3277179) (lf 129749620686898) (lf 10335928459)) (node (lf 1482805) (lf 9298122869240100470812) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 1157533965012746248) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 891802890870751244) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14362787992) (lf 756694358199435294) (lf 14362787992) (lf 14362787992)) (node (lf 4094124085) (lf 9298239969427482083368) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 88521021653018) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180221) (lf 9224110705267177717774) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 1080962877555081268) (lf 270361) (lf 270361)) (node (lf 178125984563269) (lf 9371909855430677545006) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105565) (lf 141300532330566) (lf 2105565) (lf 2105565)) (node (lf 3522845) (lf 9224119719063502241818) (lf 3522845) (lf 3522845))) (node (node (lf 7315267629) (lf 6420241635954756255760) (lf 7315267629) (lf 7315267629)) (node (lf 59929625468997) (lf 9372026963314640552008) (lf 59929625468997) (lf 59929625468997)) (node (lf 201218144714798) (lf 8707601867903835865096) (lf 201218144714798) (lf 201218144714798)) (node (lf 3342667) (lf 1062939679261278244) (lf 3342667) (lf 3342667)))) (node (node (node (lf 87420906365067) (lf 734173610343907344) (lf 1062957271447322692) (lf 87420906365067)) (node (lf 12416639143) (lf 8855220868584682405918) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856315822150) (lf 10804936716) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955257345633878072) (lf 4966465548) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 783718705078321192) (lf 6107144219) (lf 6107144219)) (node (lf 16980091061) (lf 7600896322462261133356) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1157532867380150308) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118619870) (lf 1107963581577969678) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 125906229502117) (lf 927843788759089210) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167279687) (lf 9150666023434607001652) (lf 179226167279687) (lf 179226167279687)) (node (lf 16443613413) (lf 141303082745960) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 891797393581326362) (lf 3309863) (lf 3309863))) (node (node (lf 1433647) (lf 8043699229632225706000) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 7986913395) (lf 1107960283043086344) (lf 7986913395) (lf 7986913395)) (node (lf 3473761) (lf 91266444836902) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9346855575561) (lf 1144003925214478352) (lf 1107994367903744070) (lf 9346855575561)) (node (lf 3825541145) (lf 7896161313535881281566) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 1157515273717448718) (lf 14967038151) (lf 14967038151)) (node (lf 69827243696187) (lf 1098987168514752524) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 837756402579759242) (lf 819749701120606252) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 9298122878036193493036) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 91270270484518) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 1062927584633372686) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981128999074) (lf 1080976071694614604) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 8855355991966666555450) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098088) (lf 74771756843016) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424565) (lf 9076861018447473901594) (lf 3424565) (lf 3424565))) (node (node (lf 3288719405) (lf 9371864807339775852568) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 9372026969911710318676) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681396) (lf 1125974681821200392) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3244397) (lf 9076689888258703278118) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1188989886728896521) (lf 3277175) (lf 1126007667169984562) (lf 1188989886728896521)) (node (lf 8855234388183685070992) (lf 9371729701549977747484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602709) (lf 141303619682337) (lf 14698602709) (lf 14698602709)) (node (lf 69826975260759) (lf 84665750994956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14295670941) (lf 810737553593761820) (lf 1099008059235991656) (lf 14295670941)) (node (lf 67623924949019) (lf 7600959370658021179432) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 738678859909857306) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084829) (lf 7305604285601620901902) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10671579279) (lf 981880387217866798) (lf 10671579279) (lf 10671579279)) (node (lf 1548449) (lf 9150485876150976970798) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 141303753916466) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 8707601877799440515098) (lf 3457297) (lf 3457297))) (node (node (lf 828759099802173604) (lf 1144046257687216240) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 181425459003467) (lf 8855355999663247949896) (lf 181425459003467) (lf 181425459003467)) (node (lf 9298240007368016167116) (lf 7231817306008113594376) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3211591) (lf 882795693897973796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 1099008059235991602) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 9371927859933582409756) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 1157554855733985288) (lf 14832804037) (lf 14832804037)) (node (lf 1117028512710705334) (lf 1125990074983677964) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10330573028833030774792) (lf 819744752982736926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 9372080988917983051816) (lf 4094074925) (lf 4094074925)) (node (lf 16846119067) (lf 1098966830100152346) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513899808129212) (lf 747675608435441678) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319065) (lf 837769597188259894) (lf 1319065) (lf 1319065)) (node (lf 125907840344261) (lf 9298239972726016966702) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777825) (lf 1157554859894734918) (lf 1777825) (lf 1777825)) (node (lf 3473695) (lf 84669375070234) (lf 3473695) (lf 3473695))) (node (node (lf 7315365933) (lf 8855211853688846254096) (lf 7315365933) (lf 7315365933)) (node (lf 1062970472298815684) (lf 8043708269816829296716) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584194665) (lf 7231871349203642138632) (lf 7584194665) (lf 7584194665)) (node (lf 3490133) (lf 1062939679261524004) (lf 3490133) (lf 3490133)))) (node (node (node (lf 113810124972175) (lf 810737552788455440) (lf 1062957271447568452) (lf 113810124972175)) (node (lf 135802505322663) (lf 8043618172535514284062) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384967) (lf 108862456250380) (lf 14564384967) (lf 14564384967)) (node (lf 1153058410315284664) (lf 135247849472012) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738740763) (lf 900812295390167080) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298010295745849426076) (lf 9371846803936382615596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853149) (lf 141298250874916) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 882783599270068238) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631049378) (lf 1080966176089964602) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023060679) (lf 8043618185729653817398) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1157559260491448428) (lf 16443547813) (lf 16443547813)) (node (lf 3522857) (lf 9076689881661633511450) (lf 3522857) (lf 3522857))) (node (node (lf 516143) (lf 9371873810140984098832) (lf 516143) (lf 516143)) (node (lf 5302181903) (lf 9372062994310682837068) (lf 5302181903) (lf 5302181903)) (node (lf 7986896947) (lf 882780300735184904) (lf 7986896947) (lf 7986896947)) (node (lf 3162467) (lf 1125991174495420454) (lf 3162467) (lf 3162467)))) (node (node (node (lf 44531361898505) (lf 783715955561054232) (lf 1126008766681907270) (lf 44531361898505)) (node (lf 12416639145) (lf 9150566932148176764958) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 78073983025166) (lf 5973401685) (lf 5973401685)) (node (lf 13946297033705831219258) (lf 129749620441100) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 981886983952621706) (lf 927836092177694764) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 9372026947921477763116) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1157559255793827878) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 1062927584633618446) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174565) (lf 963883580894396494) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 8855364999165921312826) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16779149547) (lf 1107960283042775048) (lf 16779149547) (lf 16779149547)) (node (lf 3506491) (lf 9224480007033692536858) (lf 3506491) (lf 3506491))) (node (node (lf 3288703017) (lf 9372026936926361485336) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 9372026971011221946454) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 1125974681821446152) (lf 139104933028021) (lf 139104933028021)) (node (lf 3211631) (lf 1098969576328740902) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 110512261177481) (lf 3424633) (lf 1098987168514752562) (lf 110512261177481)) (node (lf 3959857203) (lf 9297996768450533867548) (lf 3959857203) (lf 3959857203)) (node (lf 1786068) (lf 639585916092006408) (lf 1786068) (lf 1786068)) (node (lf 13798705064518622036022) (lf 84669374873612) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14228553884) (lf 918823944650850332) (lf 1126034055449444456) (lf 14228553884)) (node (lf 138001528610971) (lf 9371864816135868874792) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 84671052791834) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 738668407570071566) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218076303) (lf 1144009973803499566) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105529) (lf 9298077843139431333934) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 141300398112836) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 747682203894595610) (lf 3424537) (lf 3424537))) (node (node (lf 828759099802157192) (lf 5829873768000938803216) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59928820162635) (lf 8855365006862502707272) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298226494919463764140) (lf 9002704737087451774984) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342663) (lf 9224254832549881741348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171471) (lf 3359103) (lf 1126035154961088562) (lf 1171471)) (node (lf 134702859460773) (lf 8043537107742221467678) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745093) (lf 141296773742604) (lf 1745093) (lf 1745093)) (node (lf 66528440393817) (lf 91264431472652) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1777817) (lf 927831144039825438) (lf 1777817) (lf 1777817)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 1125984577425514522) (lf 6241869901) (lf 6241869901)) (node (lf 8523833439) (lf 9076545759876487626766) (lf 8523833439) (lf 8523833439))) (node (node (lf 1351717) (lf 963870386754863158) (lf 1351717) (lf 1351717)) (node (lf 125358017413317) (lf 9372080992216517935150) (lf 125358017413317) (lf 125358017413317)) (node (lf 2900082) (lf 1126008769299300422) (lf 2900082) (lf 2900082)) (node (lf 3195173) (lf 1125984577425653786) (lf 3195173) (lf 3195173))) (node (node (lf 130304007577765) (lf 8043564121643404345360) (lf 130304007577765) (lf 130304007577765)) (node (lf 129757137707204) (lf 9371873843126332932172) (lf 129757137707204) (lf 129757137707204)) (node (lf 7584161841) (lf 8707610875103090622472) (lf 7584161841) (lf 7584161841)) (node (lf 3539287) (lf 9003074047650059616292) (lf 3539287) (lf 3539287)))) (node (node (node (lf 113811198697611) (lf 918823943845543952) (lf 9076861041537218084932) (lf 113811198697611)) (node (lf 1515577) (lf 7600959365160463040542) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 141303082745868) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 107759119400972) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 963862690173468712) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 9150503889449974857772) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1157559255659610148) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 9224254820455253835790) (lf 1056881) (lf 1056881))) (node (node (lf 161631296618535) (lf 918844286085726280) (lf 161631296618535) (lf 161631296618535)) (node (lf 126458200178887) (lf 9371900852629469298742) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781927) (lf 1157562559563251828) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 1098962979258974234) (lf 3309867) (lf 3309867))) (node (node (lf 105015105872015) (lf 9372062961325334003728) (lf 105015105872015) (lf 105015105872015)) (node (lf 122059751022790) (lf 9150666037728258162766) (lf 122059751022790) (lf 122059751022790)) (node (lf 66528306159669) (lf 891787497976676360) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309923) (lf 8707745999584586399782) (lf 3309923) (lf 3309923)))) (node (node (node (lf 114908697059465) (lf 900809545872900120) (lf 9224471024023693590598) (lf 114908697059465)) (node (lf 12416622745) (lf 9372026940224896368670) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 1157533965415399438) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 129749620686860) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958042) (lf 1080958479508570156) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9371806279240076607646) (lf 7896026214343152943150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 141300398063666) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 9003074035555431710734) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128485) (lf 1135020366734786638) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 8855392020763685584954) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 639585917232857096) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440961) (lf 747687703063347236) (lf 3440961) (lf 3440961))) (node (node (lf 7583703081) (lf 6862900449926877265948) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 9372026973210245202010) (lf 7583965201) (lf 7583965201)) (node (lf 134705544077493) (lf 738668406630367244) (lf 134705544077493) (lf 134705544077493)) (node (lf 3342703) (lf 1098969576328986662) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 109962438246537) (lf 3539321) (lf 129749620441138) (lf 109962438246537)) (node (lf 63225878470707) (lf 9298077833243826683932) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045637) (lf 88519813251080) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204444672183) (lf 1125984577425457164) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429905055) (lf 1080953531236483100) (lf 14429905055) (lf 14429905055)) (node (lf 1126004373065261210) (lf 8855392010868080934952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765696389844770185242) (lf 891801247240732698) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114852675792886373586534460) (lf 738668411193950222) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843104910) (lf 918833290969448500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 9150512897748741242926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 1157559257807093828) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 747682207518474266) (lf 3391773) (lf 3391773))) (node (node (lf 19998916652) (lf 6346391609265000529936) (lf 19998916652) (lf 19998916652)) (node (lf 59929625469003) (lf 9371900862525073948744) (lf 59929625469003) (lf 59929625469003)) (node (lf 7583948847) (lf 7231862342004387381256) (lf 7583948847) (lf 7583948847)) (node (lf 3162443) (lf 9002902910864219226148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 43433863667727) (lf 3506559) (lf 9002902928456405270596) (lf 43433863667727)) (node (lf 1499191) (lf 8855211861385427648542) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 90170758299660) (lf 14832804037) (lf 14832804037)) (node (lf 66528306077785) (lf 1107976775717404684) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2080612379) (lf 1116982328389730334) (lf 2080612379) (lf 2080612379)) (node (lf 12685107357) (lf 9150395803058917769260) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 90170758414372) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 78070292037646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160532187676709) (lf 1135007172595253302) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 9371846808334429126708) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 141303082745930) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 8707745992987516633114) (lf 3326245) (lf 3326245))) (node (node (lf 129754184655012) (lf 9297996761853464100880) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436465227) (lf 9298122895628379537484) (lf 5436465227) (lf 5436465227)) (node (lf 140753663525072) (lf 74771757154312) (lf 140753663525072) (lf 140753663525072)) (node (lf 3318163) (lf 9224480012531250675748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 927837190414786698) (lf 981874338628845584) (lf 9224480030123436720196) (lf 927837190414786698)) (node (lf 8120639543) (lf 9298077834343338311710) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 725164211931660302) (lf 1827031) (lf 1827031)) (node (lf 68727732068443) (lf 1126007667169984524) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 102815008776331) (lf 1134999476013858856) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 9298086849239174463532) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 91270270042150) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 9002902898769591320590) (lf 2105585) (lf 2105585))) (node (node (lf 127005875314855) (lf 1117002669690388552) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 9372080996614564446262) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 747672307484426248) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1098962979259219994) (lf 3277107) (lf 3277107))) (node (node (lf 104465417232526) (lf 7600842268271616311320) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378695822) (lf 9372081009808703979598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867061) (lf 74773770616840) (lf 68727597867061) (lf 68727597867061)) (node (lf 3228009) (lf 891803990651093030) (lf 3228009) (lf 3228009)))) (node (node (node (lf 936836693155233928) (lf 1080953530968047640) (lf 135247849914442) (lf 936836693155233928)) (node (lf 16711622809) (lf 7379481348182792060968) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 141296774479886) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663447770) (lf 1099008059235991564) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 990895282853224602) (lf 810743601377476654) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 7527109347266800336942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 141300532297778) (lf 14967038111) (lf 14967038111)) (node (lf 3326221) (lf 9224470993237368012814) (lf 3326221) (lf 3326221))) (node (node (lf 89464347826477860678565896) (lf 1135023665269669972) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7969930299079227113608) (lf 9298140900131284402234) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639371844329504812) (lf 639585920856735752) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3547567) (lf 891802890870865956) (lf 3547567) (lf 3547567))) (node (node (lf 11879702673) (lf 9371657643955939688476) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 9298276037806919712880) (lf 14027448465) (lf 14027448465)) (node (lf 1117027413064843444) (lf 891790796242665484) (lf 1117027413064843444) (lf 1117027413064843444)) (node (lf 3482023) (lf 9224471006431507546150) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p37503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6c18b8afd16a206541c291a78ab215125a8c6d90dba2d7436d8b5f0dbe2d6c2af8a89062e1d9c57e859122da2ce42ef91a9030a33bc8d3912b23662d428d4c6d90dba2d7436d8b5f1672177c8d44afd8db21b7c5ad86dd16ba15745a9855f15121b6c5af85310a5a149c18e8317062215242a5838706fa08f400c8b390bbe024457e80fea3372064417518f8dba1b6c18d83170a8a17ec2ac8141031d1d9e29d85710db21b745ae86db16be250436791b5026e463c59c814f0bbe0acc132858504622d543b384c30dda20bc34f518fa36a466c2b6853b0db21b745ae86df16b61b6c5af853106220c2414d8b51236617745ab91bd231e16640a08a890abe46ea8dec6d906120c4414d8b510dba2d7436f8b5b16a615748ddcd09051a35328cdc53b233546d629d86df0dba1b6c298852706360c440dd8599076246d48dcc4410bf146d68da91a8a36f03243318cbca36b1b6436e8b5d0db62d7c18b8311235d46ce6ab828d1a1946c619387818a6e1e0441087cea35f177c11e8b38a35b315c0d58cd0a353316436c831b062246a466b4afd8db2250418d830900062bf401285592357077c0b451a9837606ac56151a78db2250467791a700062bf667786d906360c240128c8703b2072c57e51a786220c24371829ca34b073467551a3878634e28d0c02501dd43ee1ce90faa33f0e740d58067135144ae36d86d90cfe12bc37147498e9244ac1a3519d804a000a8cdc6dd0db608ec2fd51998db2140429a4a07899e036c07f44df8976137c8cc4a0194020ab41548a069403280415b8a16a33345f407d51978612147c08f40d981b2000a8cac5170d7e20dc3e04c4d825a133c62651938eca08c28c8c12d057e0b8c18f50a186260c0c8504c4d89ea14d2625cc4b189a0c7a8c7c32d09a20ec22e2c6df0b89463626484cb0675462e3ba82fea16314dc858819c94af16bc2d34a4194ae00f401d8a4094af295c01c8b0aa31305040cb5187826604d40c651858e4a0a4c378876ea30715bc2a251818de61f328bfc6ed102d45f628b871f105a1f0a8bdc4b509be45ea26bc12d09ae03fa8bdc46f0a2e45e621087c322ef20b43d447c98de21f2428b4837907220da663c4910ca5330e6638cc3063d45d623c8426a2e715b42cb5171988230fc18f516f84060b0c0a081ba99b7336c66e831e8e4303ec118872110321d9a8b6c14122d70b0c11e51698a9615441d75167865a0e1a8b2c56d0a89458e1458fc0a2c30b8c14c515f826608cc0c1814ca2bb0e3487c819e8e031c0441187a0a22b14dc88a8156a2b701143818790a2b301143a28703901a1c0a3b5c8390ed5455e416871ea2ab0bfc3fe87ff0ef1454e36986d70af9454621b8416a29f203441247b98a2e1ee441c87c08f6720e43d9514d8ea21f9641087e4a29743e41c751498dc21f942bd51478476053a8a2c6df0db61b645ef859d17b12cc636f86db0db22cdc59885731631450e2e48536a247448c1a247958f7e1e52862c44301511b9637290c4a283071c0d0513f8396068289ec563068d44ee0ab9139827a44de88587408eb302cc04946e98dd21d6289ac759064e1ba43c55133872243e40d05131a1de0d12897c6e90e9144b63a4834922571ba43cb512990461c02893c463015144961e290fea2471e543df8746a2430d641af83371a4143fe87f85368f4720343d1473f8dd21cfa88fc2990d01447609f911ba2161d4288cc1cd0339445e29b91158e86208c3e8511382e604f2888c1d302b51b8e37186db0db2435e86b8680a21f0f0c69a50df8dba1b6486f510d8742441a885c8210e69442641086f8a20f1b9c1c75105a15e1e8a881c6dd0db610e42fc475f8fe61d7a880c611166943fe3eb90dda1ee0e4255bc6df0db6437455b50fd8fa6433287dc38f21ca0c9a87cc75721ef1efc3d246e78f4a14dc37387d6a1ab073486a90a6a1b71b843c08328955b1b7c36e86d9155a2a942ce8a848dc71b6c36c856d21ae1a0c86d84970a7e1b8c65690f707221e943738757214e0a2c68550f787760f0c69790f588c60d5a371d0db092e0544184831b03b61b8c3e986e50eaa1e8c1c781cd21ba0672879c3c3072243c61a490efa18e1e82876c38f065643963cf90e190421e02371d0db02a20c2418d81db0dc5434e36e86d915ff118431446e38a4e125c2a1853f0a761b7436d86d90a62073487086e30e861e3c3f790e50c5643a48768ca121a617e421a83af1a2a0e6c67f828b15fd43b61e1815b0b56169c1a485af0c22352a875c16b02ad43a6298851f08c60d5c05483dd21cf015400150e5839a4384371874321c708fc0ad50e18ea61e840ce838f21bb1b7c36d85770af22cba86dc53f0dba1b6465281cd21ba436c86fc4650c51436e86d8d42a1bb1f4c372875503420a2c68150db8a6e43662e78d02956f2adc2b98ab4a1af0c241888298a1ab1d4c371874302ad434e69890cd1a6943461cd832aa19f06b409f50cd8b8e14da865d0ab034143263e890c790461e3a862c755033d430e29b90b1034143064068754a15b42b40d050bf8dca42f63e98536a17734c41e18d40a17306c41d08ad2a16f118c20c50b5a14e42ce29b90b18eaa42be40687d2a15b056c855c7532153208c3a150a7839a0682852c1cd02b5428e1e18390a14304d40ec509f86360c5c0ae818ea13b14c4296834b06f9) (ReplayFast.packedGroup 6 0x451a510c6d90dba2f3c36f8bcb16b615745ca855f152e2d7c4e585990db62f442ef85dd16862eec0a08adb1512023c5104b5f8a620c7418d801701092d6e188859906361b6436f8bcb0db62f446a3857503822b6a58cc537220a0e322ccc6dd0db22f3c36f8bcb0db60c4418485950b322c642a3858f0ada45bc54b829b0abe46ec5b54b198db61b7c2ca831b06222d6c0dd86d90dba2f3c36d8bd10bba2eec2cc86df0b2a15c45e586cf06360c2409b8141028e2a5c2c7826903ee157c2b68c0d1a9a1a445af800502fe1d2c37687770ff60bfc2dd81cf07d20fdc58c8bb7139601440ef4b5f8b321b7c36d85950dba1b645e78bcb02822a5c2af8531063a0c6c0428c2d1396001c04689e696b7166436d86df0b2a1b6436e8bcf17962d5c0a08a970abe35222ccc6db0dbe1b644b686dd179e2f44298831d06362d0c5a985df18b22d5c2a5858f029a15b46ab859916b606140428c3113962d76033919d190d2d6e36c831b0612076c67781cd16312d5e36d86df167216525aac327231e04ea5a9c6dd0db6151c2fd47fd8dde1ff22ccc6570db21b6c5e885270a3e0c44184829f09622dac3318bc48b2b166429d859496730c6c18881ba95fb0c6c18881c095870c6c18881bc951315d40148c5693c3309c611835f18591d9e323836f1036180e3ff8798869f1b6436f8b5b0c062d4c1f986dd16ba157436d8b5f069e2b0c2ba86cf03e616ec3fd86ed0e2e2d5c4f0826b024e11f4056434f8db21b7c5ad86dd16ba180c5a9855d069e1b6c5af876715f926e609391bd0ff51d9e3b386d90dba2d7436d8b5f1372177c59c8b5713c209ac36f8b5b0c062d4c2ae847d07e60d3c298852706360c441dc81c5064204dc0a0836f15121e740fb817f0e9f1bcc3a749b98db21b745ae8b5713c209ac8e686df16b6180c5a9855d08fa0fcc1a786db16be1b3c29885271a9e191c2b9881b16aa1bbc3cc8767235e0dba3b3c6d916ae27843018b53000a00243b389b896af2d5c36c86df16b61b745ae860316a6157423e834f0db62d7c367831b0622474c8e8808d16720acc1328647102a07143758137232547465ab86d90dba2d7436d91d116bd474e8e68b570db21b7c5ad86dd16ba0d3c36d8b5f158615d46a791d18bbe023459c51cd8db21b7c5ad86dd16ba180c5a9855d069e1b6c5af85310a4e351c2b98b55077211045abc6d90dbe2d6c36e8b5d0c062d4c2ae86db16be2d5c2ee91cd239f0ce42a68d48a39b1b645ab85270a620d3c36c86db16be1b7c5ad860316a647341dc8b54a39b15cc1918d1c985f153419d46038db2180c5aa8c2f000a14c418e831b010a473c4dc4603869e14c429391cd0db21b7c5ad86dd16ba180c544855f04d20d3c36d8b5f0d9e14c42938b570bba11e425f8647102a1bac3d48427235f0c841dc4603985e00141a786dd0db614c4296831b062e46bc8e88d4f070e065c196832f0476180a8e8c34f0db21b745ae86db16be14c429385dd16ae473619683b8a35f0d3c298852707721b6c36c8b5f065a2d5c36e8b5d0bba0cbc36f8b5b185e00142ba8ac306360c5c0cb81410c0616bc6a44c2f869e1b6436e8b5d0dbe2d6c36d8b5f0a6214b418d8317235e157c54491cd185e0e1c0cb85750ae615445618b5502820cb459c86030bbe30c28e6c6d90dbe2d6c36e8b5d235e157c5448017137247345aa91cf8db21b7c5ad86db16be15cc1a7831b0622315c01681c1158547361a791cb8a62149c1da51c980ea471638691bd8dda1c5c05751af869e1b6436f8b5b0db62d7c2988527238a15cc5aa91c9237a46bc1dc51c98db21b7c5ad86db16be15d4561834f0dba2d7418d831104d209945448b39238f05040e251bd985a1b6436e8b5d16ae11e436d8b5f0bba1b3c323881b0dde1d3436f8b5b238a15cc5aa857515860d3c298852706360c448de83b9038a0cbc09b8d4902fe180c0a08a88a38b0d3c6a351c3868e470619491bfa1c21e328dec1f703f22a2400b89b8a35f0d3c36c86df16b61b6c5af832d15fb2d542b98d46869f1b6436e8b5d0db62d7c18b831115fa0d3c2a58547235e35225acc1f907ee16ea5a8c815102f20b44154515a166067a1a7c6d90dba2d745a88a8904d21b6c57e8b5f0d9e46fc5ab91bd102e0d3c32385df1672145461687671372001c04689e08ecf14c418e831b0109145636c86df16b607dc36e8b5d04d22bf42b886cf000a05fc3a5874d0dda1bbc3fd87190b7614541f983f701622d4c4dc801513c10d3e36786db0db22d7c36e8b5d15fa2d445448269237e46f45ab86df16b607dc3b3858f0ae22504298852d0a1e11cc23e85bb16b22d4c3fd832d0dda15143a5834f02fe00141bf48178db21b7c5ad81f70dba2d741348afd0ae21b3c298831d0636205c40d86ed0dde1fec3a685bb02fe0fdc0028085137146fe2ee8479097e191c2119177102946f636f86db0ece163c1c9859103462bf436c86dd16ba2d7c5ab8439086e352468d85df236b0cac8d9c78b0e7e04fa5a8d10316a146a689b8158a31f1cf43c4c7bf0f112d4636c86df0db61d9c2c8831716a21b6436e8b5d0db62bf45af85df1a912d468b68b3895fb1d9c36c86dd16ba1b7c5ad89410db614c4296855f0aba2a245a98afd0a8e16442c785f9231e0cb41be4afd8db21b7c5ad86dd16ba15745a9855f15121d9c4a085310a5a)) (q (ReplayFast.packedGroup 6 0x212034c6d90dba1b7c600806d17de11cc3e1872b0db6300c26381250d9e01a417c825f069e02640598a7709d6145c086806f00d63052034c8150db21b7c0348b4b0dba30040368bef08e60bec3e187750e561b6c60182b9098e0494367831106120bfc59f80b30c8618341a7809914ee13ac16b8517170e0a6405e91df020e01bc60a42fb8dbe1b640fa81f115522bbc05989f080db1b6436f806916961dd436d8c030572049436e8c010d9e14c418e831b0136027453b834f04be0b6c17f80b3010a274c0fa81f1155227c457740698eea1cac38a86db0db21b7c60182b9024a1b7460086cf0a620c7418d826523ba27bc390850908e62fbc04d809d14ee0d3c16d82ff021a00dc04089d300da1b7c36c82fb00d2043404d8a7680db1b6436f86dd18021c8423e8ba708e62fbc284871523ba27bc13287750e561b6c60182b9024a1b3c04d809d14ee0d3c16d82ff021a07d40368aa9003230528efc7c30e561b6c36c86df1806131c09286dd18021b3c298831d063618341a7809914ee13ac28b8107006e01ac04089d28e431b6436e86df1802099436d8c030bbe1b3c40a86470e2a47744f787210db21b7c11380f10a620c7418d80b3010a274c01582b3012e10dc39447218db21b7436f8c0104ca1b6c60185df0572131c18d83170e4202cc09b8c15032e05e455451dd84ca049424080aca3b703045c351c9995218d465a474d8e321ffc3a651b98dba1b6c8dc519385fe02bc3bb917d90321c5a85dc77705fd338e5c38bb78cc62fda5a1c12723911bc6093881d0de22d0a5cfcbe7011e2d2a3d7c6f10f5d2cfe36d86d90dbe300c36e8c010bba177c5f3808d16952a468be80f88e371f2c38d4a3383da16ea2ccc599138a0d7c4f2c1cd19d127160e68ce28b330734670437f8a5a14c48c9837f176e0bf436f86dd0db20c7418d89e1174e2eac5cf8a331a92177c59f808d13ca42ec5488599010a271285dd19313c20c6c18b90ba9467464c29686d90a620dfc4f086dd17560c6c18b8a332177065c36c852d0a62464c1bf86dd17562edc28f83d7173a476c59f85df2175476e36f86db0a62149c0a0919b876216528c9c5310a5a15241c29189886e0ce2611c561184545ee0998002a2f334ac1e18d3c984f094c3154bf1857203ea5e5c437088610525dbc6dd0db6151c8dc8bcb13c32edc4f08d1506ca346a5e5c2fd0db214b4298837f08722e7a53cc6dd0db6151c2fc4a338dbe1b64519855d232528ce36f86d9184e2e9a4f8c31b062e46222ccc55f0b31275e28b810b10730fa43e042fd85fa1ca45e546ef8dde1c3a3fcc6f30f791ca629883c18a4e0ec217ec41b0dba1b64298831d0636152419c82fd0782049c09489f113ae005404243c18db20bf436e83c108f627c420d8549067214c429680b307091bb63fc83e990721ca21e0c6dd0db20bf44c986df18020c8425f86cf0a62147c37683c107d2145a1e0cbcb06420bf41e08527063a0c442858a7901fe28ca53cc6dd0db2264c298851f17e22fec8738a7909de0f5c5ee50e781c2000a5f8c6dd0db2264c298851f09c213945ee8a7921ce0f62519c4bf0dba1b6436785270a3e28cc5fd84b10cae108434e919b0f5528ce20d86dd0db21b3c8bd84e517e229e404d809287d30fa41fb8bdd13ae0f6402580028ddb12fc8bc43c18dba1b644c9831105720ab45198b8b01b2135a17ec41b0a922f2c1908393097e1b7436d86cf0bba11e421387a90f561bac37687c3105e1a7c17e82b9056e17e41e046f9837616421e0c6cf1a62350462c83c1071a1b863cf86e10df200d21e0c3bd0782145a5e5c41b23b22f2a39ac7350dc21f3e3e7853697972b3c15986dd0db214c428f83d723b617745ee8bcb1a2a0f0c68b51db8a62147c1eb86d90a5a34c468f8d4106460f0c1be8b9ca3b3152419d4bcb8dba1b64298852d06420c8c1be8baa959f0acc36e86db0db21b3c298852d0ba62d6c21c85fd0476440c2a38bcb1a3a351c8e98d2f06fa0d7c5cf8bab175a12f423c91d915862b3a8ecc2b70d3e475e41791d58dda1eac21151d38872474623184149797440c2a384390db61b745e5480b9046202a8dec31d02d2028402991bca39b0c741ab80a300aa46f60699196979717f411d8bcb056546ee2a785faa35f02cc0534bb793c20d9c5db4bcb95862d7e36f86db0db22d7c5e58c02a31f463c19451938ac62aa28a3c1330a9e0532882cd51185f34841cd8d42984f157c5484bbb8dba1b6c04580890bf92796298852d070e1b7c36e86d913de27c45dd89e49847002c6164bcf8db61b6436e8c050dbe300c298852d070e2eb42ae800918592f2e2bb8af296bf1b7c36c8b5e977715744f08d1b176f0d846954b958dbe1b7436c8c0113de2aa45d38563001a30b25afc5730af22bba5adc441185d2d0e38d80ac95b7094c3164a97865628868c7813c93cf1bcc3894599800e30b2159c2b30b322b0c15985990db21b6c5e886df17962b6c2ba91ac9397432429b4721824a1c82159c1370dba1b645e786df17962d6c2ae855f172a2a5c5af89cb144204a45db814102862d0c36e86d9179e099436d8bd105661b7c5e5855f152e15745ca859904621d9437587151776001400c89e7178b12040584bbb8a6214b41c3833b088216bc6a74bb794421b6436f8bcb0b3225b436d8bd115b615d46a78b6b8a9e) (q (ReplayFast.packedGroup 6 0x1d340338039166e0574557855f18a927c63ce85590e2e1b6436d853106360c740bf808313b20be436e8c0517be0d5c04d846b14f600ec3a6cc8718fe18d464547178db61b644ca800303c214c418d831d02fe020c4ec879d13e600240038bad155e1c5c2ac8bcf13e20d2c5ab815d237a1d324f8c53106360c7404191cd0e9b024c048832d13e21baa38bc6d90db614c418d831d02fe020c4ec81e1000e2abc18b819483c305fc3ce82f918621b6c36c86dd180a008c18d8317185a157c31a8aaf186606542358ada82ff04dc36d86d90dba30140118005174e2e1c0f08017002a2abc4f9855f04d205fc09384810e9a02c20f0c2f90db61b6436e8c0500460c6c1848bb70abe2abc0c281e119de2d7464341e18db21b6c5d386dd180a008c5db855f155e00644f9818513b204a45cf8b87000a0c6c18486410c7e02c438b88190e1a01cc0f081d1166d2e565578019172a27ca0bfc26902fd2ede5db81850166006a5dbcc7f0db61b6418d8309176d2e9e36d86d90dba3014011831b06122eb42ae8c7f174e007c0c28bb799d22d760e98b5c974f0c74298831b01011e7618d83090a62147c1ef81df16ad1c4e389877f0f392e7e36d86d900460c74298831b07ee02044ec4b9584d62f125c3c0230db61b640fb81f9155e005c4ec4b5d83c22cda5abc6db0db22f7c011859f166d2d2e4008b3f8f961c42595c1f907ee01c2057c127015d1d9e1f9855d08fa1d9a577c44106712b3e298851f07b92aa60d68cce94ef10e453c4a3188c6028a1bfc6df0db60dfc1594a2f86ea0cda50cc54d2371283e26382b90d3e03dc504c8330e4b1f2c39249ff8dbe1b6c29c853f0ab2164467485af19d51dd63ba8a2f1432033c4ff47758eea29540618b80936326c4148828b1a2127be0678cbc8d0b1b6c36c868493a71b6c36c85270a3e12c42b686808de71bcc39949b1997a0a3464c499d8a62149c18e831b076a0acc3758b5f010a012c69f8c5706a60e741ba8d1c9057151c2c848158b3e2ae2375c6df0db60acc2ca8b5f0dd51ea68aa85ba8eeb03240608a728e3f1b6438f8a0e8ecb07346798c930e530a440cf471f8db61b6459b8b2b236e2c2238ac0c919791bae36c831b0622315c0e086eb133a00bc4d846eb805600b450442f98a62149c56783b50762110453c40238dbe1b642988527063a0c6c188898f004628c407f86eb0e2a2eec56782f900060094394808105fb0dd400e42f98a4e1b6436f8715159e1b6c601853105f21ca41da844105fa2f9a38ac3110a4e0c7436c86df004628c438a80ff131e1b6c601800301b20be45038b871a9e2fdc3318d570d0b15b434246eb8e2a1bac38f8c588dd71bac36d86dd0eca17f422087288ecb1b6436f80231462149c3758531011e29e41da471f8db21b7c298831b063a02144e987151862019c64386d90dbe0c742938311004628c407f8025131e000a375c6d90dbe14c418d831d010a274c38a85270622008c51880ff131e2b3c37547158db21b7c0118a310db6300c36e8c010bba177c5cf46eb98622d7462c437f8b2a2d7c62b4107994a0e8461d406f8ae20dfa034c311063606ec36f86db056616545af91ac80471b6436f831b0622008c03481bb15dd01a636d86d90dbe300c263812500d21bac38f86cf0dba3004415806f0ae20ae434f8bf10bba2f9c38a898f0a620c7418d81a30052274c0408003020e0ccc394406f80d21bac38f806f0eca1b6436f83110636008c0e281b115dd1d9636c86df06220c6c01181c5235a2bba38ac0230dbe1b6418d831105661c540e28aef16be1c860178c568e2b2d5c011c0690dd620ac38f86db0db21b7c60182b9098e1b3c01185710d3a195c36d86d90dbe300c15c84c7024a149c28f8311061203dc14d80bd170e12c45db4023804601a437587a90db61b6436f8c03098e1b7460085310a4e1c541dc8321065a2f9c2ee91748e2b1b6436f86db180601a437582b30e3e131c092831b06222fc401781c115dd008e03486eb10561ea436d86d90dbe300c15c84c70dba300436785310a4e2e9c23e802317ce177434f857105f60ee41598323084d0bee2a8833885f315c4298852706360c440e083b504632d7c15941078db61b6436f8c030572131c36785310a4e147c1888309004a0ed42b885910d3a15b4258829f19c5008e083813700d21bac3b2871f0db61b6436f8c030572131c092898f0dba3004298831d06360c441848bf101ee02f41188b4b0046274c0408003008e0a648ed8a7680471b7c36c80650052008c57742318bbe0994118402382820234011410780d21bac38f86db0db21b7c60184c7024a1b746008531063a0c6c04289d3020e2f9c17c85df16962fc40148aef02820bec0468b9485f71b6436f853106360c7404289d30db6300c263812500d21bac38f8bf100560acc0838be70a5a459a17cc6df0db201a4375810717ce20ac38f86db18060ae426386cf0d3e15c436c86df0a620c6c18e808513a61b6c60184c7024a149c5f8802b056610dc1dc41078db21b7c298831b063a02144e9882b0f521c7c36d8c030572131c09286dd18021b3c29385dd08f21a7c2b88bf1084e00ac19083b9056501be36c86df0db6300c036c2b9098e01ae09280fa80d31b6436f81250dba300438a806913de120413580ac80d31b6436f8531063a0c6c03489d30166) (ReplayFast.packedGroup 6 0x1efc3ab81a10b421c862ce8bb080d3149c188831d01fe14e429f86df0db6164418d830900d2071c0ed91330ab20f0c62883a11a5d01a629c853f0dbe1b6c2c8881500d21c848998ab70b36315c0178a0c8e431b7c2d0859d228a288c2bc872080d314e429f86df0db616442988527076a150418e831b0e2e2d7c034808519d606140a548158dbe067c3ab87bf0f4a0e4440a859b0b422ad240ac6d9102a008a38ac52706220c7401280ff0a7214fc36f86db0b2214c41da851f06360c2414f84b115f60acc5c98af30e2a16840ed804900a6155c4e34af38a7214fc36f86db0b2214c429383b505662bcc5314b9385661b7c5e0859b175d2bee293851f09621b7c36c8a65020e0a4424e8b6d16f6166c5c049c78a4e0c4418e80ff0e2e14c41da86db0a3e0c2414f84b115f62e1c5c689c70cb619a45b449c78dbe1b6c5e08a1b17862a244e34b8d958a19a45694b878a4e147c2588531076a317465e8d53217206c456280cf14752bee293851f09620c4418e80ff0dbe1b6c5328afb020e0a4424e8b2596f628545bf8a891379041e0838cac95f7149c28f84b10db606743aa880d0fa62ba41c48afb093a2c92574cac90cba2ba2532cc5d0742354a4d8c74d06360c240ef85390a7e1b7c36d8591190214c42938a65076a30dc0e681b107422ac23a6c1a30a7e14e436f86db0db214c4293831b062207042c7839307621d344d886810cfe0a0c24b8b5da296067a4d8c0250a62149c36f85390db614fc18d83110382163c1d8839303460c244d881c703b606742ac85570eae1d543df880d0f4a1f4c1c7838d164a12748d149b18a4e00941888309053e0c7407f86df0a721b6c29f831b0382163c1c981a316ba1e943df875713612d76293851f09620e3c1c687158e2a2d5e2d0859f00451c5636f871f0b362c1450686690e2926c64d8819e8e9b1b7436c831b0612009c0ef8adb191a2d5c1c683c318ee28642ac855518d2322c3a681cd0d6a2cd25abc7a50f7e1d5c0cf828d18e12d3650c8d56964b32d48668a191961299629885270a7214fc36f86db0b220ed428f8c3718f631a4640855907420f7463b83c3155d29163ba85570d6a350a4dbca45134600fc4db4a45807600f45224a6398ba14fc29c86df0db614c42938591076a354c1d08aae94871b7c36c8a6514c616745214afb893a30ec36d85310a4e0ec464e839d05662bce32d8bb495b714fc36d86d90d02039433f4acb8a6e43241a24aaf85661b7c36d8bb10b362b442ba8bb494f72c2c5ce859d172d28d65c98acb0aea2e3a4e1ca41138502c60928267016116ee36b81f70ac216ea4f9c205010127c62d3838d13b343dc3fa49d389ee1b324cecafb22022c9205dc0bb01290e0e205820d01050e061c0852b070520e616686ae8fff100426585348ff3102404047ad8bea134c356479d85721a72399c549066d146628c851d07691c4624284fb07f614d2387c51710720432210c109093e1fe439940fb825200ac26280fa8783049415a802901f50dfe21c841681bf149c29884210762037c36d86d9132a0c74293831b06222f441e081c115e60dfc0178a35233a03fa1e0c0230db21b6c5e883ef07821b7460286df06360c4418485710b2a06ec38789d90e22005c0c28bad03b615744f28b368e23108436d86d90dba30140118aaf0abe1e72387c3c1000a037c01b86db0db21b7460280230d9e04a40fc80730e221c3c3e587ff10021c645ac855d0abe2e545d643c188421b6c36c86dd180a008c298852d07822f441c38bad0aba1e7669e8d1b073a31523ccc1cd19c90f06298842107811c5e298852706360c440e083b50dd518b63a481588843108436d86d9132a000a210c42101be00dc36d86d90dba3014011831d0a6214b42938311004a03fc51a81250c5a15742af8bad155e0e1400b8005170e00644ec89f307ee09ac24091c500e5108619080df0db61b6436e8c05132a008c18e852706220cf438b8bad07e6157423e83690f321ffc3d6800318aa009465480ff146a03d421b842117d51c5e06f86db0db21b74602899500460c74293831b062e0c4418483750e2e157c55781950ab2000c01280ff05322e344d8868503822672342c9d30d091c5e36d86d9132a000c316cd0901be1b6c36c83110612009414c8ca905162e3226fc55521a507860dd919a81bf078436d86d90dba301401184df0abe2abc06f831b062e065c3ce86d90db600640c7855905f226541888309000646ac84f8b57047a0d2c8e6809089bf037c17c8d49199e1b6c36c8317062208f4684822b169907863ce833d0db61b6436e8c0500462eb41f9855d08fa07841b687990ffe1c6460684df13e609ac05844df8db21b6c01186dd180a2eb42ae81e1016630b20f0c6db0db22eb406f831d0a620c6c18b8005010627640058197155d05fe231835481bf1b6c36c86dd180a008c18e8531063605fc04189d903c2037c5d6855d09bd037e06f86db0db20784298831b063a05fc04189d90dba30140118317032a2abc2af84df98fe019c62a40df8e2e1b6c36c899500060784011853106360c740bf808313b20fdc094879d05f21b7460286cf0a3e0c244f8834b17e611cc53d811f01a6037c04c80e1146a2e343168bfd05561d3403384de94f71b6c36c81e10a620c6c18e817f0106276417c86dd180a008c53d80a904a6)))) (q (q (ReplayFast.packedGroup 6 0x3fa2e1c6df0b85170636f85c08b7f1b7c2df4163826a058a0b2c13502c91ac636d86b08cab1b7432a4167826a059a0b4c13502d11b3636c86cc8ca71b7432946518dba1942327c6dd0c9d193636e864c829704cc0a5414d826605320a4c1330291053e099814e823f04ac08f46cb8db21b2a364c6d90d911b1e36c86c68d5f1b6c35746ad8db61ab2355c6db0d550e0e09883828eef0b2426b474b82fa0bfc3bb88190e951df617f851723021df23b9c2ff05261dac3b94c8b8ee60bfa643c2ff0efe1df2640c10f00b92ad60b981588fe3009455a43e18a6e42bc3f843db839a3ac20f1c3e10a3a0f6a0eec1dd060a078a638c34518d3431c39b4c598e6a04ea621c67f186f125c87f4c2d8dba1b640118bdd0aba2e72602cbc3078631ea601d1bf068d3006877839097fb17542ed8b4697ef0d7c5f9d1c106892fc68df832693771a342bd471f8e3e27bc4dd4b6f80461b7c36d8b6e93771b6c36c89ba96df2dbc32e8bd897df043c8d04beb8096437a5f3c04b0dba1b643158629047e110c5224707808a1dc43834bdfa2b2056a382c7bf0e092f56298852d06620df2579c6df0db22bca5cbc5af1a5d2c1631a8616950b1b7c5428b050ac6157c5cb4b058dbe1b745eb856117312bd60ba8158953b2bd436e86d91646182c58f480f8fe6203a413c7f3104d2a0636f86dd15022c7c2af8b1c951f008c5ee855f153929fe36e8a7e950b1b7c36e8a8e950705ac88a4a7f95062c14542855d14fd2f4e36f86db163a15d45904bd186922f3e8638752978b06b40cf4bc387920f3c6934bbb8736441a3a1c74310461cdc09f4bb78e6a04fa5d7c73902752eb636f86db00462fd432e8b7a974f0d242d38b930f212a7e2ee8a9e973f1b7c36c8a7a972b448c0ad4b5f96be1e425c9c80d0fe12e1e2e686b50ce12dce854878296e315cc1594b6d8f020caa118cd431a7e1ad41184825893a0e42338c671217e2092541c6df0dba2a0a5afc80d0fe216aa598cbdd163e16745eb4b279a7a45e48994b258cfe1a041888309161f12bc14c4a0d8dbe1b7436d8a0c96171e541a44b058abe15845874a83965a2a0c2b18b0c95f7043c0544af796ae1b7c36c8b6f0b3a2dca3e8c7d121992bce584859b16091f563ea853695d3445c0ac4a9b8db61b645918b211533197432d9132951f2a6454d855d151d2b6e0e68cf2959f1ad42d5499d8dba1b644ce4ab78dbe1b7458f8b1d0aba2c2a4cec99d156e182c3048af6956f1b6436e899d069e18345934ab5821e018a544c7a10b561fbe41187ee94c70eec1c84a45a25a056a521cd5514323482511d11702b51f663ec853694271f4429b4a0d97fe2a9c2b18ba493ff17342e88d0e93df19a433180de938f199c33080de93771c7c5ea865d17a51f4e1c991068f4b0f0c697478f87260e3a3aac539066d1c7e36d86d916da2dcc32d8b708097012c2a080028d0b1b6c1598b690cb62d92034c39b1939012e3428adb0dc61b6429f86db0d020a0c18d8069006e0c240ef804b0dbe1b745678ce503a215640d08d3d1a4e1d4c1e78823163a2c7c3c7855d06891a1618d8069006e0c240ef804b0a7e14e436f86db0a62149c6298acf03a21a142c883b51a7e2cc40d8831c8d0b012c03481d1063614c429f85390dbe1b6c2938311034607040ce858f0eaa0ec440687d31a8a28648a18d40863b2ad42cd8ab2809701a401b86db0db20c6c184804b03be1a1456d831d0e3e271c0e88a6316462c8432d8b1a8e3f01a429f85390dbe1b6c18d8311034607042c78393138e1c5e3d2838c863b01a401b831b063a14c4342808115b60c240ef804b0a7e14e436f86db0622281c07289bb0b221c5c4e389ef14c61c7c0cc865d164127be36f8add0b3a2aca4e3c3c900d126ee24b80690a7e14e436f86db06360c440d181c10b1e0e4c1c787a58f4a1efc3ab89b183a20672342c069009614fc36d86d90d0a1a0433f8283102b125c3b2c3c907221e943df87570e9b07440d04685863600dc18481df06220a7c34283c90e3f074458046858a4e147c258831d006e465c36d86d903a20f245218b2316422c6c32e89ee80d301a40258685004a1d3467286e30e3d1d36298851f0ab20f5a38fc6850a62149c188802500d2012c652831d01fe015436c851f06120a7c2588d450eea0f5c35a85551a851a160348c7b00970eec29f85390dbe1b6c29885270a3e2b3c012804b00aa015c1eb8559069a1a142c883b5020e0cdc3718ce1188633ac4ff839d03622b52342c53f0a721b7c36d831b0622068c0e0858f07260e343d287bf0eae067c0ce82830d0a1d92083c52706220c7407f87170a620ed436f86db0a3e0c2414f84b10e9a1c7c40a81071376284c5b38a8916d1041e083849d14c9205636f86db16491c7e3a685310a4e0ed436d81990e3e2c5c32e8b868e9b149c28f84b10db61d340838a65093a2ba23a6c5270a3e12c429883b5171a2e1a38fc10705222992034c0690e9a009429f86db0db20c44184911f004a32942938311063a03fc36c851f06360c2414f84b11a8a1c7c0ed805314891c7e6528d450522149c28f84b10db61c7c35a8d430aae33940e68b030cb62c1a38fc6d900461c7c2cf8b728e9b01a463d471586be0c9a034c53f0a721b7c36d86d90a62149c3a68591136200941da87150dc61a0433f8283092e01a4159838f0f4a) (ReplayFast.packedGroup 6 0x1b4466a87550ece38ac3b38571188230f461f832114261f5c19e817b08da18ec8b1856706e248ac29c83528eab07746318c670eaa0dcc1b885bf24122ca28b1d243085e49023aac75506a533563b38cd49f6342f43ed87a30ece073466a91db0362388266ac3a11c41306e0ce8a0f8dd21fda3e5c35923ed1d9e50787cb217a1e8c0d687db218206748ed839b0742071c0cf82830f9e442c509880b0a6e1e545c985710c0a306c66a853f1f62001472983c30722125c20b84190d121a1c22186b309fa1b3426983410b46184c30c830104be1ac42e987669f633ec41e18391092e106434484fd0d9a0c0c18282ef032e058a7d8cdcb217e40ea66ad22f18371f2c85e87a3035a1f6c860819d23b60e6c0e685370f2a3f448b183c30832110c8db47cba17a1e8c0d687db218206748ed839b074207343e58e32941f306c85e87a3035a1f6c860819d23b60e841c981c7033e0a0c50987d7172615c43028fb1141e14e429f920d092e0e441e1859f1cc615f43458337247e0d6466a8162941f42f43d187db172606b4860819d033e0a0c5078fb0a40f0f0c1c891e5892e10648efc44323b93ec60d691db0742073471c85af0afa1a2c71a83c30722168c24b91e499cf125c8a84c1da40e3c7a60dd0bd0f4606b43ed90c1033a476c1d08393039a1f3c8858c1b0f9715647d884430f960d5a60dcc1b0a7228bc8ef4c1b99ce42fc21b8417082a48b419a84a3089e307460d83712481339e6748ce7242949160438f7ea487105c20a844f24114906904853508b6106291fc6870d020bbc4e9523d858e1ac291dc2730ca148e624b8416a46f482420b523586b205ac5aa47f3878a1fca919c6e50e7148c611f8614a45f06b4507522d86ea0d4c1dd838d07260cd23f9c7f3068948ae61f816b02ea3574010801f066e0ce4247807709a2146429a52298736489e85e85370f461e24911c38f092e488a912c443068d488e20b841b06551f2e3e58418a443116c29a442189ca108290fc4af082d48761c6921b877643d290cc433082d485e21a833aa42b10dc20a8417066a113c1b8920899c70d64671521388864802908c4370675458e0d690bd2182067c2579162a41f1f943e7520d8d121a1c20b842f086a1ac418086cd09fa1062905c1731ad1482625184a90a69458e8b18f18a40f0a2c7e35205885e105a901c4350829480624b8418a3ff14dc1e28b0aa3fb0f0c58c51f987fa1712857c5590c6a42ba7d8d0bd142643043d187db101606740cf81c7050605a411f86190d6616842ce91f9072133560b591f699a73ec46698cd502f547ee3ca8346a3f3125c341868b0af947de2d78568a3eb0b3434351f38e0a1d5a507d0bd141e1f3a8f8c57f0af606bc34d51ef8dfe1e2a8f6c1ff03b547ae2d78a130a6e42f43f790f721821f6c2d2838f034215ec359849705061a2c341417b942642f43eb87ef21821f6c0bd51e98dd206728f3c37106a547963598682a3c706b41cfd0bd218244621cbc17102750dae0e890b082f716bc1b58397034e06bc1cf817a872f073c35e85a486d716bc0cf819d0afa15fc16a81c909860ab40bdc3970efa1f1431e86030aca159c0bd836aa3c30e848ed51df9c7242fc6af51dd87860d221a0c3c30681476e1c6859f0afd473639882fea38b125c1c851bda15606728dcc9cb068d46de8d583491fa146ae1cd8b18a343121c3285197845604fa8c0c0b3004145d6872838ca2db09548acc2710145455685e81cb218206728a5c35f068d45161b28346a23f15440d1911f02d6052a8a1c16b02cd447e1c98577066e0d642b448078aa20e4c40c833708360d64403510186ce3642878c6350bd143be1e290f10719437e012810f00b5434e14a8297063d433624a8094846b08d40a750c980ce00ca85fc1ad19c142e61b08346a15f185c11f816702d615ac2b383590aee338e402835299c305e409d4cc782d604ea65ec3bb06ad283e860910b141d32d637e8756995305a40b381c702d6067464ed11b0275298e39e8757141d28ce3748a0f827620b60ce882382d6071c0b248218c6a284c40586168b7316e40d3857e9033154419d480d83620e842c048078c6a17942b98564900b0eec1c647f3871a0d643f3c393066d1f2e24b8a628f7f0f141a44083802a020a210c12308411d9e36a87668f3b049450740b188f602c23cdc6d30f391dfe36b8a3280df01bc06f46478daa191a322c6d50c8903e609280f881ef049407b46bf8da21afa321c6d50c8501d6094807480e304a403840ad824e02b234dc6d30d351a7e369869e8d331b4c34c469d8da61a72393c77f0e4d1dc63e5879a8e631f2c39847638ee21d8a37fc7710dfd1bf63df86fc8def1efc37b47b590321ed23d5c8190f551eee41687ba8edb20b43b647dd8fe6201a3edc80d0fcd1bee40686fa8faf208c3ee46f590461bd23e6c82110091f1e41087da8a6f1f5c29b45178f9a145a3e2c7c70a2d1f0e3e285168f831f0c28b477b8f82145a17fc77b05fd1de63bc82fe8213048c084410b8246042a039c12900e50436091810c8b770fcc2dd49d38db2274a3d6c6db0f59326636e8cc690731b6c41c49f3826227ca3fcc1310ff12cae0948b2a96b31b5c5ac4a07825a281a649c27522d932365ab9144810b04c4042407f826201fa03ec13100f9020e0988082810304c404040ff825a)) (q (ReplayFast.packedGroup 6 0x3532037c9c50786166419085310a3e0f5c5cf806f24fa2dba037c5710dba1b641f9859d0efe2f74400847d0ee20dbc002806e96df3534188830916dd2e7e298851f07ae32344e283c306b216645cf8365185a167493e927f2503196432d90fea4ff1b7c18d8311186a0734679818518ba06ec66e81ab15b949f636f89730a92012c8b249c586b216642a485310a3e0f5c0258d2b24fa2adc61689c50b3a04d48b28311061234e45b7c29b16dd49f636f86db16ae2cb42ae8023165e48ac69c927b8cb219748615279a1820682915c6df0db615b42c785910726068c93a819c965b2d5c36f86dd0db22cb42cd8b348b3314c428f83d70a5a0df4586859923b734f4693835f1a2d1666296853106fa147c1eb8b0d23b649e41e185992456346a4f0d0c10baa42f22ccc52d0a620df428f83d7161a27845cf8599156d49e6296853106fa147c1eb8b0d1a2a48ae1ce91f0a3b714b4298837d0a3e0f5c58691db249215b4915527783420a0c34052758db61b643ab90f724e70e3c24b867ea45714c428f83d70dbe1b6c29383b1245649462a5858ea49334e4691835f1a99476e298851f07ae1b7c293924923b6494454d83b10566166c58a52518a5a14c41be851f07ae34ac5cf8b0d13c216669288598a3b714b4298837d0a3e0f5c58689e107860d7c54d89e523b649460c281e0a49314b4298837d1a2a346c1e18ab7185a0e3464687a30cb242f2916c65f0cca037a0f0c6df0db614c4293831b06220782915c311063606ec296853106fa1b7c36c8b0d23e248ac0d58ab9a3c20c7618e8ab8a4570c6c18b83110612333c661835f199547c618d831706220c2462a8c5106be312a8f0cb570dbe1b6456e859d15c1476e02581650b3146fe2c881bb026615125cfca7f16ae2a12586c6df0db22e7c5ab8b0d0b362c4a62cc1ab18b1447e39f813a97e30d7c5f84ff7a37e0d125f8cbf1068933b6099854b0a89307629e800294bf03fc1628094943f135440cc2bf01fd201e26484b0882308042e2437394be030450f423785e2047a0aac5af241e15fa0a4d0bd218205ec11b837303420a0c0ce81b10346284c3eb90a9172615c42088e570b5e1694359815502d6052c0a4853b0a9e48aa0aac1550c16159a208c23706e63f5463391ea86e742f43ed87a3039a319c8ed81b11c6508de11b817b0aa242f450990c121521f5c0ce81a30362052c0b5837302aa48b488f91ea86e708dc85e90c1033a06c461f83c902f610448f58e38846f08dc0e690bd0f461f6c1b983c31c6a06c48f0437382f642f43d1838d0726496211bc17b03a207342a881330cae181485e8a130f461f6c3eb8411071a476c1c783c7077e167c2d08b57034606c424b857b0296053c92484b902d609d411b83731c7218d42b343738af61b4c7fb91f119da47dc2b3883308fa1f2211bc373046e0c1c096812b0a42324414c86cd0ee910463e787cd14261f5c85e90c102660e4c1d088192492201c0cf8411223e3fda403c393103230744039250987f42f486087a3172630fa938c1a3029549be175926d84e20952935c1ff010949a61e19002a4cf0f0c1c65265839a4452931c69b24c3205c8c54c3f987e067292fc41b24712a0e0e58a82a4bb0e3c0648034903310d440c525b8362145292cc4371031495e1228158a4ab0b9c14c52538886488620d8414882315440d1814f044e0e4c2bc8819083617aa1b9c551086a0bec1b98371193248242fc84110d464882928cf2305163f2a927c443249b12bc20c524ba48e3f02924d19d1bf1491e0438f18a487125c1bf52418736488a91bc2bb053148be25790b6a45b0914724522b8d121a04266923ca43b18d42b552158bea1a1a5b5c13316d546de31a85e6a1d706740d190eb02952a0e54191b6a41b154486087a3033a0e340d183bb029e0d4c13a91e986ea06528dbc14b034642c28b1c3a10736390a3f9d0bd0a6e1e8c3ca87f28f7302cc04a449f8f72127a857c23f02b13ec60d1819e99ab0f141c64cd381660072662c3611b2933063cf90e121a1319e1d0839b1c651d9e0d880328d770d6422183548c7747a43d3417ba17a2e4c3d190c102f61d9c35d819d036218ec61fc38d0aee169a35dd0bd0fb61e8c0bd87670d760e348ed83c30eab06c471346bb874214dc3ca90bd0f4605ec3b392071c4d18ee1e18e2682f705ec3aa8559217a1e8c90e90bd218206745c985772436169a0bdc7550ab2071c0b4823f217a284c3d1880b18ce1d542ac81c702ca05ac31d8767073633146608f8f0736284c3eb90bd17260cf42d791f70ace0d6423e835302f60eec35d85a28c771d9c85e90c1187e06740d8863b23d638aa31dd0bd218230fc0ce81b11426202c3eb8b930f460c843aa8559067a1d9c2bb85a70b4a0eec1e386d106a60d5c1ac837306e2110c7158565215e18ec669817b143210d40909236987f284c40590bd0f461d542ac81c702d208fc61f8c67871a0eec2d08c6386ae110c30c4c3f8eaa156485e87a3038e05940b58a130fae2e4c190833d0ece0e8471585af23ee159c1ac847d0c6a0d4c1dd83910b46125c35d8417086a334a3aad0bd0f461d5461ec38f1653125c85b47558eaa1d9c1cd83a11c491d5650990a90ece3ec43aa91eb1ef2056c1228f828eab42f48608fb1033a06c45c987670ae20e4c2bb85a70b4a0eec1e383c90712) (q (ReplayFast.packedGroup 6 0x1e3c6814a8d973e14b42988c6300de2a8c1c386570a4e147c18d83110612000c0ef802500a6078414f84b101fe06145468c0498c72d4c0374aa386360c2409a81da951b1b7c36e86db154627bc32d8b851712157c5464aa38db62eb4631855f154619745454c638dba1b6c5fc865d16f9290e2e48a42980b0be45fd86d901d61dd48e48cb097f71b7436c8bfb13de2e2a5eec04b06360c240b381da97571b7c36d85310a4e0ec492881e0973f2e7c53b8d411aaa17343c74b9f8b921b7436c878f1a8618d435a8baa943328646a04a438b9a290a3c7c5370fb243dc374806f038e1b7c36d819d0342068c4f7878f0b292dbe4e3922d22652d4e18d830903b52d2e02586dd0db248943144b3586be2b2a598c6350c252cbe66c8acf19b92cb60d5819c964746cc1934b1f8f2a0d12589c4df1aa92c362e88d0c960b1cf409d4b018b8e2c1257bc1d302ad2bce20d91d095b7172c3e74ab99aaa172c6874a7f91b623842ce88c68d77245c2cd8910839f15b4592417f8b8e1aea037c1cf03c205fc0e7806f009604cc2a585450ada348c6a2899d0a6e1e246a68a7f02ca061461a8367064e0e7462e4a7f82fe152c099804b0a8a15b40e78a7f21821b7c36d85310a4e33cc0e6819d0346466a543c1cd02ad29fe0bf806f0266012c2a585450ada42f44cec6bb0b9e34423f3d0c10f46068437ccb5707211a4664e819e8d1f067431fc1a30df118e640b87c08c2b2d645a58b2a8b6f106c2dac781065105fe32b831106120a6c0bf868f1a1e350c4ff828d0c2a18e2144d0dd0ead05fe0e781e10c0a073c037831706120a2412a804b0a6214b40b28185070e05fa144c06f009604cc87441cf8d2216d42db823f039e1ad414482f91a8116de02581690d2216d42e6863f00de152402583f30a8a1ad45438b57039a16da2dac6910c7e152402583f30a8a15b43f385b516991f9e2a4804b07e615142b6823f169a073e3488605039d1a46037854900960fcc2a2856d0d221aee26f8d588d23152402583f30a8a15b4188830905361a3c4ff8d0f1a860a34348823f02d233c40e6863995e618e2348c68f0642073c521468f89be01ba31fc06f0a92012c1f985450ada0c44184829b0c7e190626f8d4a8c7f34246a6828d0ba234f436c86b5161218565ab86388b6b1b7402586d90c5601bc0b4854907e615142b686350b8e2cb40e785b714260f1c596804b02d20c6c18b87ef0b6a2674567834b1a8a42f453f818f0fce48322dac80b0fae012c2da81530c261aec2b545b78ada33cc31c8ce48b6b1ad456d43c7965a1b7c36e86d916610a2635a85cd00de012c31c87d50776203c63141cf80de152402583f30a8a15b40e782891a8618dc6a242898a92012c1f985450ada1b7c36d82891ab2171c31a87d90faa1f3c59686e9101e1f1c58c8615072616540d1819d0b3a15941ac833685131b7c36d85c90c6e30443ec86e90c722d5c59683c70342190431f82890b6a19742cd8b2e8b6b1b3c01180df0b6e16d434786910ef918e629b90f70fb21ba436f86db16320e441c989ef1f62165231bc5c90c6a1ad424dc61507df203c3ea41cf80961b3c6068d3d1a9635342e686b50faa008c06f880f0d1e1a4430a86190c7218dc2218cbd0b9a42f45c9853721ee2c641c88acf07de126c0e781c90ef92ade2218616950f1b7436c8b3500460c6c18b855f0aba2a1c8f48b12951f11ac1ab4a81809605fa4f4c46b06a9277e6a686b51a95273e8d4813a938b284c3eb856a8b330f0c898838c863b1b7c36c8ab881cb068c0ce406f809616642a483f30a8a14c428f83d706220c242b689c50b0a01bc8f0819905362bda037c06f0ada351469e85310a3e0f5c36f86db01ca2c3455b8b2d0aba008c93d8b2e81cb14c428f83d70b3215240378c53138a161418e856d1a8a14b41c2832d002e039453c805f1a8200942e48ca5217a0a4493c431d80961b7c36c81650296339466681cd03560c724e2c59900de15b46a28d3d1a4e1524298851f07ae012c36f86dd0db61b64296859503460cdc1ac8385138a059467281cd150206745968753218e42a41a3815b088618343148d42938b0c4418d86df0db616540dd816b22de06145a98ce51a8207342e4911481cb35146938c7b180a074407243f38a920fca37cc3930b290dbe24b82830d0501be2cc854900de0f245ab83c318ee0dbc00183f38dbe1b6c18d83110266150c37c436f8a4e147c1888309004a32841f991a309620a7c24e8291160501be2cc854900961b7c36d831b062201bc2b691be81b306140b2406f81b20734298851f07ae3234296806f161a0e1402586dd0db20dbc0b289e519e64a04547436f83a20724298851f07ae3234002801700320dbc94086dd0db2008c5ee89cf13d20fdc3bfc07304d61204386917d015d0dbe0e680050db20c6c188927f19e616740c28c5d037633740d58ae081b31664298852d0a3e0f5c0378b0d070a001436f86dd0db61b643678b23163a2c8458f836f150216dc00b8019136a277c094826b09020fcc07280d916020ab416c919281b32424188830905060a7c0d080d90eae282c87b8c5d00560e32072c6db16421b64591890906220c2432e865b16022c6c14f80e500050fce2a4922a86df14c428f83d70b3215241b7406f8b321524298851f07ae0d644e283c300de2adc1b7ca9b2456) (ReplayFast.packedGroup 6 0x61401047d38aba008c037860700961b7436c87d315fe350a3e9c06f0aba008c30387d300d20d6426f8d591546289256bc6df06360c5c0998135031e236a551c3f307760e443d386e90db61b6455186830506067c0d88c5a9547012c5bb4a258046181c02486df0dba1b6c2988527067217e41d78c2f1aaa17545e449ed86360c240ed86df1a3e33bc1cd81cd16291f4e024804b0dba1b646a8862908d6012429885271a5e0ed45cc406f809201bc69f835900961f4c29b90f715ae0e423e9c0491a5e1f4c5cc406f8aba0d6418d831706220c2403787cf0fca15ec2be8393066e06c44f6839b189527b61ac8393066e1b7c36d8bf50096476c68b832316ee2f92037c35900de0e4c2bc83370df21a4c68b46f98fb214dc37490f70df2067234acd450736348a037d10706b20124298852700de46241d7406f8aba0d6402586df0dba1b6c5e0833723b60d5426f840f0bf230146a1406986b21b7436d806f00462e24551865b0cb21a34034869513da28948838b458bf23502512c6df0a62149c02483af0f9e43845e0802300961b7436c841b081e18a45de8609065634824f6c3390882441c6a0469580921b7c36e85310a4e0ed45e3429d97561c72034caa300de008c32e86570dbe1b740348b9f170501a6551806f0046196c32b85270a3e0c441848069017a12c414e8bac80d30d64037839315460cdc011806909da1a5401192811a2d1a565c4839b0d270ea4629406997120d641c98aa3066e01a4512847d07da1a4c36787c113da455c34a4a2598120e6c605406980d2329234ac35900de2e240118aa30cb61a4c34a8b450d1a012c36e86db144a0e6c8ed8d410bf22dde2078354944b008c02586df0dba1b6c36c8d171a3e0e842fc80f9081e18a45128609185d2d161c986df14520cdc07c83a90742345a4f6cb8915461a4c23e86cf07da1dec1f487c90d1a01bc011865b0cba27b4551806f0046196c36f8b4501aa037453682e102112d161c98b8915461a3403780230cb619741ac86df0dba1b6c5d68337185e18245bc840f0bf22ddc1918d1e93db207432b804900961b7c302864304d609944f680dd129e460a4f6c6df13da02245a24a91824a0ad40178a9097570fa40844aa38db61b7c037898d15452e7e188830905352e2603786570092012c36f86db171226348c14b9d881e17e25c4c0491a7e01bc01186590cb6197455cc7e7217901be02485af00de1744685406f80de0d642ae8ab90b5e14dc87b8b8897330d64024835f066e34725c4c0490a62147c5c487a507ae4a046164b898cae0c441848afd25020e4424b829b17f52cbe35a8612961b137c6a84afd80962b5e1dd83529573157436e86db13222a8e32b8a998092012c8c141cf8f9a1f3a037c55d0cae0d64024804b0dba1b6c298852706220c2403791db1a2e0ebc1aa81cf179a0c8c5f4840f17f227bc14d8b88839f012469f86dd0aea15cc57e8ad680df01bc0e7855d06b21f543ee8339083617942208d40839f172450c406f809234fc3468a188093012436d86d900de073c6a24a77848a2912037c06f0092172453b8d4080df42f4860804900de071c6818a79851a06823c7ccef0dc6355a31fc6db0db218fa38fc5c9161903960b98156809303940378aa3009214c428f868f87ba015c001463f8cfe1a0424b828322650126024835907e7012c1a940e581ca14ec2a48baa81cb01bc0e380e507e648ac69c43f381ca1e3c2e48a771a6103961e180e483c306140a540e580de071c36f86db14f2318c037831b061203940ef813500920d640e383110ada07840d18585033a1ccc3ab924921ee0e4424b871f233a0a7a0f0c56d18c60394024806f038e012c36f86dd0db61b642ca83930c760e343d087a70fde1ba40d0863f03560fcc0a5818502ba18ac34781e11a991a3e1ac8365185a30d435a8c328c7f01241ac8c5518ba30b4333868e87e715b4024835900de071c02586dd0db2333c5978ab915090396298851f07ad0126072804900de012c18d830903be015c87a40e581ca34f48bc863f0f220d14695404980920fcc00141e1959e352a024c06f009614c42968a991546318c5cc83bb06ae0d4c1c3800300de0c6c18481df009207840c28bdd013a006a5ccca7701ca34f454c8d490c821a3a31fc06f038e1b7c36d90c10f46067431f838c8c83171c3204a998a62147c1eb80e522f22a642a38d491a5614b4298837d0dba1b6c5cc8b9b0baa2b2a54cc0e51a7a01bc0e386df0db62a6453cc59114f2163a54cc52d0a620df40728d3d00de071c36d86d90a3e15b41eb8d4d173a2a645cd4b258b8e14da55cc15d0c5503965f580e4951b1e0419249c782e604ec89b81568fc744bc3f1468f80de071c36f86db0fb22c64374868e81cb039454689c714ee355a4e3c0e5151a35644e3806f038e1b7c36d85c70c6a42f450990c10fae202c0ce856b0aca068c0b5859507262c645ee859b24612a36546856d00de071c36d86d9217a430493b4a8d951a29dc55c4a8d8b8e173c53b8d0c9487151c2a249c781ca35142b686db0db22c92072cb9f151a03941418321148642cc8a0806e81cb0c8452180e50f1e350c31a86b5138d29e61c981a30c7718ec1c640e58642290c03781c70fb21e3c3748d4101ca29e2602c6351a8129e636f86db0b2a0cb453c49c78dba1b645c5828d138e))))) (q (q (q (ReplayFast.packedGroup 6 0x33340d68d4506220c6c02481bd0dbe14c4296863f0d1a35042a687a586fa45e48ed85af159918fe36f86db0f490cce0a38311063601240de83ef0dbe1b6c1998b570786468c66581ad033a430431f87a581be166c576463f87de45e485e85af0cb2008a199c14706220c6c02481bd0a62147c1eb83ef0a4e18fc8f08c8d06c615e43468aaf075e0cbc1998a85239d18fe0a38311063601240de85310a3e0f5c1f786df0db618fc1b18adf15ba15cc31d463f96de30fc1f7c0490a7614c428f831b061234fc1f783d70f4a2bcc31f8d5315362f740ed8b0d04a63542586cacf0b9a0f82579c0490096071c0b291a487df012426f8d51161a354c1f78af321792c36231804909be35449008b8700920a346854af3809234fc29d86db0db219fc340849705061f9a556d21b07210fbe02485cf1a150c962e683ef165d051e2a88147064a2bcc2a8854f028e01241928d4f162a2ab43e780490aa2436c68e4aad8aa2153c0a380491a8e0c945a38b0d0a7a14c428f83590ac20fcc3478aac973f1e241944b0d8092353c31a8b0c968f051c02485511a3a34fc298852722d2153c6a78d47151a176e1ce8c56864b01246a38d3f0a6214b428f83d706fa1e9454241478a62149c8b4854f0aa21b7c36e83251a2e350469e85af151a2ecc2bc8b9f0baa176c5758147168d2ece69e8d410dbe1b7436d85310a5a2ffc506863506fa2ec626f8d42973f154468b85310a4e45a42a78d411a7a16bc546853b00961b6c36c85790d1a35143408283217a43040cd836f838e07341b74a8d8dbe1b745cf8bc7152617542ee856315190c96298852722d2153c2a8853b0dbe1b7436d86d9064a352468d839b05660efc32084df1a961ad46a6867f0df22f245e38bad0c12103c5de46f98db21b6c29d867f092e166c373c6e707150efe298852722d2153c6a486dd0db6147c1eb9179176a0e345d990f70baa14da192c54f0aa21b7c36e86db0b5e0c941cd8d1f09c60efc5ff863509be30ba1dfc39b0aa2153c68f853b0db61b642bc868d0d2a19fc24b84df185e171c37c43258b5e008c298852722d2153c2a8804b0dbe1b7436c86cf0a5a2e7c5e38a9304d2158c5c7837d1782303c1928bb908f212fc5eb8d550c8618a440e909d176213b41df87c897af09a435a86bd0c0e055415b81ef24c50c9668f841b064a137c3c48d550c0e14da5e0c6df0dba2f1c31a85d50bba1f3c26f90e1064a34825d6c6df0dba2f1c2ee8bb8973f1b7c36e86db17922a542af8bcc9733483c2c04b978ac204ea554c0491552351a5c4c7db0afd2e0e011857301bd2de620d85fc96ef445c8884b6982e218b25b1c1a123e6011252ac65b14a92d865b0859b16c52d362bb857516d12d2e21c841493c3012436f86dd0db60c6c18881bd199606b457689e115d52c5602485c716192b5e3eb91f693c327840ce43c7962a2b5c1e384e3809214c4293851f07ae0ed42718b4b07423142271c31b062201240e083c3155e1b7c36e86db0b5e0f0c5eb8bd90af2175485e8b9309c6295a5a5c0490dbe1b7436d8b97178e2f245d8868d0baa2d5c8f591a2962b0f1c56b910300921b7c29885270a3e34c458a83d70b5e0f0c1da8bb0962b14c41e391031a622b5c36f86db0a3e0f5c2d783c317b215e42718c1b14ad2b5e88180690092353c56b80491a5e0d1c8638a130b96342a56bc52d0a622b5c1be80492206353c1e3806900961b7436c851f088618a46a886350b8e284c3eb856b0f4a05ac1eb8a8495af01248818d4f00d2342c2e58bcb15ad2bfe21b841495af01248dc8d2e89c7012418d8311038247821e3c3c71a86436469383c71a86284c86387d7009234fc03485af004615943048346878f349c0348b4b00961b7436c8797225e18ac11f83c7214a33921e3c6dd00961b64613436f82ca3392034c7d300de012c36e86d90a62147c18d830907ae0f1c0ed8c270fa601bc298851f07ae0124034852706de0ed4271436f878e071c02486df0dba1b6c1b787a5221e0f0c2d78cff17fe173c85e91eb2182159e2bc819c86df0f1c0e380490dbe1b745eb85af1aa2342c2e7836e80d31f4c03483591a8a49242b38d1115ae468c58c4ad78b962d32402c4df1ab234442e790bd0f462014540c04b21e9159e0248d5307260cdc34a4149809616bc57e90bd14262e4c3eb880b06aa295c2b38443038e05ac30b816502a633948d581488fa70d64540436f8db61b643ec85370dd243dc0d0836f072118f68ce83dc86c7012418d831706220c246a981ad19b501be1b1835900960d4c298851f07ba01bc24b855d0ac62b5c36d86d915321a0c1888309233a0a622dcd1ad035a06c462044b98a4e0c4401280fe86c72fac034835906c649246ac83390c6a11046ab43638db601bc24b86d90d060a0c2ae80230dba1f4c31a860b0c0e0d8c69885fb044e1f643b1822519fd0d8e3e983630aba008c303863d0db601bc24b86d90d060a0c23e83590fb21f3c29b86e90fca43dc25c8b99033e0cdc0d891f089c70d6419b91da8973008c27180490d9e0e4c9338d3f181615ec2dc857f0d7a12e415b877c8fa714c428f83d70aba008c03784e308fa01a436f86db0d9e30446a18d35221e0d8c8908bd9072612e44f887c905be20fc35f406f8aba008c02485310a4e01bc30387d317d634d41da91209547204c41b86be944b) (ReplayFast.packedGroup 6 0x33aa0bfc6df0dba1b6c1d38b490bae2ffa0bbc5310a4e037c8b480230aa206140bb814780921b7c6a78d1f186216bc1cd8367171d037e06f819b02fe051c66b419b9a92172c68441478046037c38f816b0a761b6c36c817f1aae19fc34084970506051c3f38bae82ff037c0bbc5cb0b8e01246878d0b09be138a06fc04901be334466b8ccf09c60fcc1dd804919a20c6c18b831106122c641d0917081bf037c02485b8828f01240d68d4e81bf1f3c8858cc700470fbc0bf81470046037c2ce85af02ee066c1b1839b1a3615346a48641187d051e0bf83ef0b5e34f401180df02fe0fbc2d781770336012c36e86db0db2051c0e28bb5179a0d2c3148bbf0c12352a0e2c0490a62149c19783ae828f008c06f817f0b3a05dc36e86db0a62147c0a38bdb15562ccc5d483dd00a2007c61189d4828f008c06f817f0b3a05dc29e86db0a62147c0a38b9b0d1e2c420a3c3ef02fe16bc0a38c0d0046037c2ce85b102ee066c19e86cf08fa07143b88603103a0cc42a68d490c8242f437c87a31a9a0e2c35b84990f890cc602486db0a62149c1d78553152a174c1348646838b012436d85310a4e147c1b4836d06420ebc5da8b17152a0f74028800b139105fe011817703360cf41f7804b0dbe1b7436d86d917fe2f64553826902fe1814314834b174a283423e8d3d0c8a206c30181c502922f220e2c3ed07360da20bfc5310db61b7c011817717b21b745ff80df03360fbc0a380490a4e05fc2a683af179230bc3048bed066242741cd8a0d1a3505fe02486df0db60c6c1888149179205fc1b783a1038a33340da8aec86df1b6c36f8aa70dba2ffc06f836f06ea0d2c5f68c550c1233640bc8c3286df283462a41498092472a011c147009205242a983ef004605dc1b185750ae614c4293804902920ebc15981b38b3a18ea011c19b0366137c36c86db0a7619fc24b83630a62149c0248149075e05dc1f78023073630bc28b85cf19ed008e01186df0dba2f1c549838b0f3e1e8c87090bd0c0e352c1b78d208367008c1b185310a4e01240a483af02ee066c1f781470dbe1b7426f89df03661ad432c865b185e1b9a0d9cd230d2a33745e38a9303660dbe2b1832686c7066c26f8d43066343641f78d3d02ee012c85e8b9306de295a0bfc0490aa505260cd83ef028e1b7c36e854d066205fc6668d3d1a821a346a2863f09be350c31a8aa513c205220bfc331004615340bb819b07de051c29d86db0db205fc66b83631aae19fc3408497050606b4144819e86c71ad4589417f87de066c198868d0afa05fc85e87db028e0fbc024836314ca15fa2bec53b0db61b6433f84af0db21b6c29d90d68a2f1b6436d853b18850e9e36f86dd17f90cce36c86db0a761a04141867f092e2ae2198c54d02ee066c1f7853b0db61b642d785731a7a352434686411a9a19fc24b86e682ef066c1f7804b07760ccc28b81770f4a0cbc1a941778a2e0ccc2a681770776066c1f7814700960d4c197833106ea15f41d38d4918aa0e845d643a780921b7c56183a70b720e8456a457d80921b7c5498579158629f228bc33302ee0eec0cd83ef028e012c36f86db01be166c5538353065e0dd45e483a118aa0e9e620817918290cce02486df0db614c429383af074e0acc199859b17910e9e0bb83ef06360c5c188830907470e6c1d08c4a86670fbc298852700920ebc3d28023028e05dc1dd819b0a76012c36d86d906360c5c188830906a60d641998cc3064e1e143c487a30a6e19649398cdc866714c42938049075e1b7c18d8311037a06b456a41b384d2174c3c287890fb614dc2bf86590c0e0adc09c8b410bee2ee425f84790d362d4432141778776066c1f7814700961b7c36d8c0b199a0ccc06f859b09da2a9c1a9835913c2345c69e86df0db614c42938049075e2f241d183a70dba2ffc13481770aa606cc20d85f706522d243c281390fb615f20d9c5d30db61b7436f8bff01be1b3c5f285fd08f2089c3e48517103a190c30386bd176e06cc64349e186ea34f40bc8c288667051c66683bb03360fbc36f86dd0666153469e8d410b5e0fcc1988375185205e454f8aa486670fbc02485310a4e0ebc19987a58b362dc2199c14700920ccc2a9463f8b8e2ec2199c0231a2e14c42938049075e066c1f786df0dba34f431f857915262f1c2b183270f120ccc29b463f828e012418d8311037a34f40118147199a345c0cd86df0dba1b6c5758a7d0ac60ccc3e78bb721c2089c5bc83288667181c5d8419b87de051c024853b0dbe1b6c36c85310a5a0c6c18881bd066619fc340849705062a145ab8aaf035a066c3ab90f713c21e9436c86db0a760ccc3408283150a2d5c02483ef028e2abc0d6819b218219fc24b875721ee278485e8311063606f431f86df0dba15348bc8d410b5e175457549e186220c6c02481bd155e06b431f8b5707860e3c1cd85731a2a15344f08d30955f33341e18cca950b051c188831b009206f4298851f07ae0fbc36f86db150a2b7c5ec85af15512a160a38311063601240de85310a3e0f5c1f78527158e15e455783af065e2a145544ac78db21b6c29d83330d020a0c33f8497028e0c4418d8049037a14c428f83d707de1b7c8f08add0b5e2c9a199c14706220c6c02481bd0a62147c1eb83ef0db61b641848333199a35140d68acd15be2b8432e829b158d2b361f78333028e)) (q (ReplayFast.packedGroup 6 0xec01c863a874f150c33f80e30d010e8e2b9857515750e2e07c8b2b06df1bbc391436d828e01246a981c51a16021c9178cac85672e0c159433182ea055a0a3c331245a27bc0a390bd2182067c19880490a62149c1da81c5002e28bc1b6831b010a0c440e085b9029e0cec1b7808f0dd50dbe18880490a62149c1da89ef0cae0c2432d829b00921b7c36d89bf170a00b45a68c5686db0c444f784970cae0c2414d8684828f0cc4916806900921b7c36d85310a4e0ebc01182b30cb6051c5e4433180d2071402584df06620db42e690bd0f462ab21b6c069009235441d08c5a8663071426f806913fe441a0e2c017078e0cc40a889e5002e0f1c0e28d4d0662054403485310a3e0c6c18483d703b645e454d41c5838a0cc437181510a62147c18d830907ae076c3f841c58662054418d830903b214c428f83d9002e0f1c03480491a8e45e44f28bd303890cc6298851f07ae005c1e38ce906620dbc1b6838a838b01246a3831b061231fc0ef81c48717012400b83c71a8e01a436f85310a4e0ebc68d839b05661c8431d436d86de0cc40248017078e351c03486df0db60c6c188836d037a2b7c56e857323c218ea1b7c017078e45e21b6c01700920c6c188836d038207821b6c017009214c42968527070a0ed419b43318092005c1e38d47036231520e2c1d103890c760d6813a838b1b7c36d8b210c7615cc58e406980d2005c18e4069838a345c50c863f009234fc69e85af002e01a43e787c70aca18d45d841c5809234fc69e85af002e01a436f86dd0db614c4296832106da350431f81c5070e2e8c5d285dd0b6907161b68d4106623334298852700920c841d78d3f1a7a16bc0e281850d262a321b6cd0306da173c5d8436d9a7a005c03485370f120dbc19443319a7a005c03483310e7e0db46a080491a7e005c36e86db0bf6089c867436f8db61b7400b841b0bf10db619080491a7e34f42d7801700d2174c31f85370f9e1e243e3832923ee15942ee816b17650d3e14690c2838b2d4c0e2434b804a3202199c5cd0a6d0cc600b86dd0db61e2c3ec83290c7e106c5a241c58f32071218ec3c71a7907160248d3f038a339400b86df1a7a16bc4888a99233a1b8a0e2cd0319ca31ec0e5831b06120764298851f062e0f740e2825509be349c5e18be6838b012c36e86d9038a18ac6a141c58dbe091454e834f0b362be20cdc46b04a905fe5bf80c1145905de24e82912265037e3f2879e80470c6c18b83110612008c1d08c4b0736008e02485db1a39005e0cd80230a5a037c2988551070e06140a2854f0a76147c18e83dd002e195c08386e30f1e3394674817f0665041e29e919c802f012c36c86dd01be14b42988023033615441be831d069618a41c3818506360c240ed80170286071429e80030a62147c1ee8049004a01540838176863b14b429880df03361544540837c85f30f7487a419b81be008c298852d06360c5c18881970032066c1be8bd50a9a08f404a419b86220c6c02481bd0a7a066c2dc919d0639066e024802302d6037c1ac853b0db61b640cd868105060be469f8d3d199a47dc0d686e50fbd0be601180df0db21b6c29d819b0cfe137c3408283092e01240b58359062e0c6c0cb83750aa61f9c3ef90bd06622aa48fb856b1aa2181c17c4331804605ac06f8359062e0c6c0cb83750db21b6c29d819b0cfe125c340828300921f9c3ef853d0622000c2a981bd002e1b7c18e819f09721d5c93a82f921ee0e442cd89af140a15a40158c54846306b41cd8b548337137c01180df00920c5c18d819706ea154c0e2835902d6149c28f84b106120c4414f831b009206f418b85b905f205dc0cd8d2314ca2d5466d419b80921ad48828b8c82ef01241188d4481bf008c024831b0622037c0a181bc81bf012406f8d3f004614c429381770aa2153c8b481451a2e350469e85af0d26066a0bbc0490a62149c1da804901be34fc66681ad004605ac36f86dd0db634f42d7817715da2bac1988c52863b14c428f831b06120f740ef831c8663012469f83a91a2e0cc42a68d4086d31c4c1b643318baa177c19741478b362c6206fc0230092012c36f85310a4e0c6c18b80df0a9a153c1d7818f1672051c6688d1d0b72315c654839d213e0acc558859d15a9051e0a385af0661051e06f854f0a9a333c0a38d1a86630c6c18b80df0a9e14c429380490a9a0ebc59c831106120e8c0bb414781be153c2988527009215341d7839b0dba1b6c0a385fd044e0acc011816b0a761b6409e873d0e72442c87b87db066216bc2cd87cf0716125c916867f1a990cc60bb81a30afd0cbe39a813c828f037c2a6854f1672106c1cd85310a4e01241d7814702ef012436f85b915a9051e29885270092037c2a683af07360acc2cd917521a1037e01180490a62149c06f855122d205140a38d471a92346c1cd83bf0566066c32084df0df2277a0a3c14702ee008c06f855102d601241978d1d06620d7c6978c5715fa0d8e1ce8b188663012402586dd0db2271431a8d510c52110c29b87950682137c697432f828e008c06f81450a62149c8b4855106360c5c18883090b5e0e8c0cdc6df0dba1b6c5e48bc70bbe2d020a3c5310a4e037c8b48551004601246a781470b5e06144f641778046037c0a285310a4e45a42a8853b009205dc0bf8d4f0b5e27b20bfc0490b9205fc2d78d532256) (q (ReplayFast.packedGroup 6 0xc6408185c513f9040e095812d01d602b465580b18b5e329a056c0b101a202b2058c0ad025604b405880c713ed02c606680ad954e14cc18c80b1025e2a9c4f180ad16fa12041358abb025a285409889bd02420c3c18c81f907ee040c0a382b1056a03cc59d8ac91686001c8e38a8a820704bc4f18131137a04ac527810305ba0b6c3bf8b03169e001400389af1515051e0fc89ec815b2aec553812f13c604b409889bd0256293c0a3852f155e02b4133825d04c62a2c5a78b3b153e2ab45bd877507ee13c4298812f13c604b450a812b149e04842e985f30bde2dd40bf84c108f61c4255dcaa70a660c6436b80b18b8a2dea056caa7158e2abc55d812f13c604b450a8131137a04ac52781470a5e0c5409082ff23161c6c40b80ad1516001c0588b7515861952056caa7158e2abc55d814701592b1e0958a4f025a0b8416d8775155a2d3a557c12d154e28540958a4f061e14a415882b916762abc0bf40ad825e278c0968a150256293c297812105fe462c38d88170a622b0c5ba847b01592aa638d847f15512b0e2e985ed02fe131c34d4abb826226f40fc8a9f16f528de297812b04ce098c51b8a4b0be614c2555c52f062a04ac42088350d7e181432885d30bda2aaa55cc521060e2ac630e86cc955f17bc3584aad8a420c1c30f86cc95571a6c5384aa9801202ba553c0c5025604b44fdc0cb13f52a963e18a6f8f6a112a0a3c6570a420c1c3658146945728ac0608a6e93bb03042638a7093b704ac096812f13ba03044ed4a9f8a660c642e24147825604b40a38774953b1bbc3bc41478a520c3c32b86af0cb6051c0958a4f025a02fc50a4a9b84ba294e8e6810c8cb704ac09686690cba06ca0a3c12b025a196c0a38a529533328c61c83a119552a562e785cb1f792a4e0d5813a8fc728ec3f14a8f8a824672546c35f23712a16092812900612a060e885a694fb133c07f4a6584f217cc32a4a3d840a021231fc3c903a618fa51dc35507f60d5a51cc2cb03f606ea518c56d0d110d0e8e08342945f15b43508686945b06c41d08b5c94431f5c39b4a1d87fa170a50dc1bf11d91b2628286c89433146c28e838706a1285e21684530825066e18a812b060e04bc050819b014528361ac801c940b44dc09d49ff86c205c45aa49f3825604bc51849ef8d1a17245cc429d853a03da4f6c0ad22fa42ea4f2c2b90d3527868be80ac93bf0d9c1af8c248ee30ffc3b849d584ea09b40b347ff86ce18d419487ff0ad5070e00d8021081227ca0dfc1bf061a070a4e4c021003612142048308937f0e541cc87c2935f09bc0fe815d03292676245848306a920762ac84b109ea206e22d8356837306e40db82a2900b0bbc27e86270d991eb616387ac8fff1e243f047e78aae15123f1c38706a91e3e3c787df87920f3c80847d385ea141408f47c5899a1aba3d2c3ff01091e6635786008f1f3af41e18ebe8ee307fc02880808e4313dc33d86c88d1f0bcc347471f85de1b2232cc4f30cb11c4e27f82368e2318e434d4701873a45d419546f983160532375c367064d003e033800e8dcf101c2e146e5858e179a371c1850db51b7e8098361200d1b7626883088db7052c161814c8db307840c2853902cd0ede1fc83dc87670edc29283b28d9f458c72346bd8c5618c434ac4870ca9140628086ca8d270d84193468f8a021b32342c55902d117de2fb856a8cfb13d427d84188cb3121418f464787920e42320c3c90c7f0e4438080448c0f04c409781850035180e2aa8a8e8bfb0a6c07345fb87fa08042e145f78f2a1f822f3c53f0a72165c2c884030b85176e2a4843706760ce420a841706f613cc18f45d7880e16fa2eac39b071916e685490c7068e18340ac45b18c4648ea2bec4870ca514d623284148a6309f432a452d85a609648c54527898e205c8ab869d052203e228fc4c7005e15e407c8a090d39138e13285df0c85137e27e82ef0c4e1b2225cc1750ad61f8c0ac43f3890a124c05343e183621d9c65a819c877f125432a43738996134420b4017802e48221b6c01721a50c7e00b87fe8637005c3884317802e3132188c01723210c2600b85348547005c18f42a185420c0415142f98c2216aa159cbcf068907160e785e6836705fc53841478186285a037cb071612196c581406987c216aa025d233027d01263c4880880472884194401780d2008c0a381c5002e0e4c40240178046051c00b80690092299200bc023028e07144ce806f0096005c8d88d2280df138c00b814700460d646918147004607144ce91b0802f008c0a381c500de267400b833706b235341b681b30346052c0b583f28367008c0a381c5133a0db40aa8d4c829316bc2bf406f86da008c0a381c51a9a005c51786df06360c5c0cb84df0b5e2a4a025c023028e005c0378d4c80471b6c36c83110612008c2a183bf161e1a02011c14900d2005c02592110045012e00b81c50096000c17c80250a8a0c6c1888049038212e41b68149056601a436f90f5216e015433e8373187606c40d98ad485f30714298804b0a3e0be228bc4f105c246520d9c59b0365138e0e286dd0fa62e4226fcd4d186a05e466e43f395ae284a1f7ca1b14b603045b243c7895e03a21b9c6df0db60f1c1b98b4d16cd0dce36f86db06e615d452e80c114390f1e5628a03018228ea064c9f5147a032451c43bf8db61b642a1867e875f) (ReplayFast.packedGroup 6 0x15dc2b44add89ea201a56cc17302e235fa56bc23d058a024a56ac179004529861af8a6095a729743e74acd857608f2564c35f027a31a41a34ac78d1a19ba562c3c321fd2b0e24b8bba957704fc2c087398fb61ce255cc173065d2abe0f1840c955b0b8c1514aab8a72113c554c99d08292a9e05980b5013a059c0b481fd032d2a7e1cd91fc953712748834a99810e2a2a548c18902cd2a2e74883c31d1d29d61e18ee694e704bc096809094e3094c0b34a6d8f160caa535c2f30d9529a626686aa94cb11943174a6186c235fa52ed10b21c21f3409e83290ac617a252dc489004129660e680e494ab021c75f4a518786293e8ee8443149b30dc20c4a4b8522429a523c0871d7928fe19490e5072128de1228b009463114c515c42d082928a63c683469437114c20a4a15891a1052501c4c9061127f609e85e10ad527ee0b9822b027927de1af85b493db0a344ed49e5851a067a4f1c17306be008a4eec0871d15276e0d6911d178926f61b081710045269610081d89347049c54d47a982521ea228bc1230a2d20e62628a908a5b0a9c29648358b8e46da3cec5c721e11e6e0998a1a8a3f0adc28f47758da61e72056c48101591c8626389e483271534577419183260c4c0c846c98362067232dc4c70f3516e62468a648b6315641ab45a985ea1b222c1c55906a90efe13f83be8acf121c2d8453185d21c82293c551066d11d626c883887df0d7c1e8c5b90ad5098e1b38328836704d48d3417f8b9a16a20aecb930e8904862ab825302d103d623e855d0c89032676d83c31dc9031e0fe82eb02ba0762056c26b0c8901be03780ad01a202b403780c700de02b4095812d019a27da056c12d015a2854037812b13f502b603789e3019202b414380f481f705740ed40ad826204ac03789e30182268c05686d70da626f4538858714b600ac60340c9826204ac03789e30182268c0568521025a0c1c0f881f9019226f42c1858901f61a1c36540fb826204ac03789e30182268c0fc89bd015a04b40f880c90b16296c2c489dd03660aac2b885310f3620cc39280fa81eb04ac03789e301820aac4ed8121025a0c3c29480f50a12143423a847b090229ac534817f157228dc3ba8c871556195c32d85ed0d5903d6095806f13c603044ed80ad0ae204b407a825d04d6098c526817f14962ab43ba83d10366277432d879b105220dc1f784e914d6188c4d243ef8d7e18144d243d1815a0c3c29485ef14621ab207ac131025601bc4f180c113460aac4ed852f024204b4299918b05fe1c6c5548a590a4e03d41e8877d098a13041f780af14d200148b343d1806e04ac03789e30182148429983d107ba298207ac12113c60aac8c58527190e20d43bc86ef026204ac03780c1134602b42b88521025a0c1c07a80710a0e00a401580c907de16340d9869d0cae159a293c131025601bc4f180c113460aac0568571025a0fc41fb83ef137a161c2c581b3019200a429340f58ef21df437780f500e1278e037812b017e293a3d4c1f907ee1ea24dec12b025a28a40608a6c934b14bc18a865282ff01bc0bf8b7c836701bc095812d036505fe095812d145501be095812d01d630e40bf89a5025604b407580ad00de28bc657856d0d1226f42ab8ced192a323c11589cd83562eda4dec521060e1b320bfc12b025a03ac65189bd02fe269458c417f825604b40758ca302620c6418383bb03b60f240bf49bd825604b40758ca3192226943ec86e9137a068c88c49bd825604b407580ad00de0e7464d8549072615b42998319135f170c2c949a5825604b407580ad00de28bc65785cb19291fde854821d02b51fd623284188fdb04c40958a61139a00e458d406f8fda04ac09680eb197214841878529060e1b2c1bf86ad0fea1fdc4d7806f0cd226924d7c521026204ac29981d118be01841eb89a988c210623fbc12b025a03ac65986b50fee26960378663166d1fde095812d01d61484098853303a2317c03089f307ad1fd6095812d01d614cc18c8c95051a01bc5c0859d0b862dea3f6c37f025604b40758cb9025604b40758c95051a32bc2e481c721851ef650785aa8e2f0c6418381de8c33282407c45a98d6a18622d1c435082d02c621a86b0815b02c4056812b025a03ac6558131061e14cc2948319187207040d883b5153226a2058c0ad025604b40758a99025604b407580ad195602c40d88c38875f173c85e40b18a6614a41da80b0828f0dbc03a40b1815a04ac09680eb01620c3c18c81c114062b4c56284bb09ca0b5c1558147075e195c25087bd0e4e03da1d7c30f0a521abc65c866315b1051e1d7810b028e1caa2bdc7ef0b49040e1e48716816304ac09680eb015a32ac05881028acf1b2c298c5310cc61974539453194aa293a0bfc06118bd040e056812b025a03ac18785330a520c6408186af197217145288a6d0cc629d2081c103025604b407580ad195605fc29886b30b46071c2bd85a90fea1fdc87b86e91946159c1c645a38256168c54f8a468e230bfc341c72501ed168e095830f0a660c642e2871114a115ee655812b026214cc18c85c5134a1acc2d187ed0fca15ec0158c388a6305fc056812b025a03ac341868b0a611c460cc81c1147d14c66518cab15320e348a4879e82ff02b4095812d01d614cc29483190b8a29b46518389076a29720a3d15701ed040e095812d0a66)))) (q (q (ReplayFast.packedGroup 6 0x31e46158a7a9417270c65480610aae0c641878ca4853f32a40308557138604c4095830f063201740128ca5053d18f6654806108c216c44e1863d19120a7a31ec9c302661484299863c80c30504030829f004a282a030cca90282270c290813102560c3c2998319025e32240e089b707ae01840b080a099130c3c18c8559194931f601280e89843074458649b3984226cc68941419952270c38b81410c0e148429989f307b232bc29786070a6627cc1c2812f0256028c2218cad18e714bc2998385184226846448c7d18e632c62e78a8c995f14bc299838518ea26844d98d13195b15448c4414186320c1c0ef8c6d138632a43038c1f1a0e32ac67d855902820592655c52f0a4214cc19e836507b20e144d04ca9862a04ac183812f0142028c2328254897318d425c4c21936634641b28c20941b0c540988319025e05ac0ca8a0d0c59329e85591108b0b0c3c18c85850381282e2fe829e93f304ac0968a0b007227e214fc521061e14a4183829e8bfb04ac096830f060e0f1c2fe429f853e12c40374ca5838226de2b68cec8fdb04c409589b70fd930ae1e183c918e90a26144819c94e7072c4e34a41825604b409780a313bf103c04949c3862a04b4187812f14e6024c21c823c934304c409589a08283050453949b393be30ac1b08d28934329044e189b3007e26824e1c1310256270a651c1cd078618ea57cc131025e2be221fc0b7087a024a21dc43b087e0c22024c26300921e72650c27d193b080c0ca4c9b8a4a0e1264ac48d219932461af91c2942b0e74876457d8ca615f450a4c8f9d5e0f0c7564c8d85220a3478244d38906134c18447bb85da029a1b4c47d0016158c1b4807289430e2425b87c10f761282640c0d3023d31fe0be874f103d31ee43a800298ef0b240dd4aed85d62bb2631c2050375317e06d800298bb22c40014c5b857e0a62619c40b1865315e1768be698ab156406c47af88ca49323b4c0b3012110c62188416845f05cc1af8bf1068a2fcc3c68797097a442c3e3912f027a15ac0ac82af04be11e42f08213045e1da43d7842298a70b740854aad84da2ab25cdcb9b0339314637b878900220ca4055841b0129070e05981c289ab024404a84d501fd31360b8913a98973fb47e983a91c6d310e22f84189883132c2584c3f89ea0eda567c7ef159d30ee35a8f12987309dc0504c35854e30d261bc40b0b85136626c80fe986b09846454c33841a0202618c6010bf2124413c8652985f164c2c782cb09a61ab2616c4c9090613cc1844c0d981a0ce2614c96b0f3615d44b34c1b8c92306a613c39d220d308e1ce838e9837192c24a80a701463056176825498230a8414d82e701d1303e27e8688981b0cec32c8416981713d418446dd86720cdc24186dc9813039c27c80ec980f244447185751229301609a800298030a346cd4a23839a288a5b4c23b228d2d3e1b08b6893470b6c4d147a98dae1ea228bc6d10a2d1f9e09a87e6965f2d3c5974b318b8e2cc24f4c55513d12ffe13b823c97fb0af414c4bfb8d4219fa007c36702f2003a4e7c173139d2fe635091728b4f07340ab85610b4d2fd61af81730c592fb6241862e97d7082c2e24be98d42163a4e9c4fd0d8d179e3508a2f0d02179c18289d2961f2c3c3444be784de09525f2c2f50d992f76010801d17b708240c74bd98346164a5dec6a1177a28ba5ebc6a10c012f56122911097a705ac0ac4bcf873a06ac5ae4bcd8f66113239cc73902752f2627e86ca978308fc5e04b7b845627b2420cb7b0c5105fe3ea880f02fd036630380d88de71bcc42046e3839a43aa06cc6e301b206140f08167029a07ec17589d505452f1e2e6902c97870a347934bc1888605fa5dfcec90b923b125dec67f17730ba43664bb58c0217e413c857c97670d641a84bb19d8e17347644baf9f9e17347e64bad9e6a2e9e2e68f36974b0bcc2804aeb875206d45754ba38d9618c25cdd14d0afd2e365c68a62972f06b40ce4b91998217525c7ca2123ed2e361cd8b8c8e4f1c9c3d843d587aa0f4c1844b8d8f1243dc67183269713072c0724b85879243fa5c1cf4b0a8e3d325c0caf3065501b634d8a0900d928160b981cd14092dfe17581d896fb06b458446b38c661acc3144b7b8c5e0bbc2804b6f96de15342a48f6496f309cc32a4b75878a30043df4b7196e215442a48fa696e3411c2a58f8c96df3d042a38f3e96cf41f42a6904496cb2d942a5854f21052d967d385471f512d5e7d2854f20f92d56872871496a7139c5524b51a0f6152c7d24b4da0f6151c83e4b37969a152c59b4b4f8a9e15347834b4d9e0e15247874b499692151c2a48f9296933e442a68fb6968f06c40cf4b45a3de00d25a0ce1b0a9a384259dcf5f0a8e3d7259cce230aa2390a59bc5511e7d2cce7c2855120112cbe78885511e812c9e70885511c15281650280e4962f2c5c3e74b2180361fe40104b1d835620b4549480382fa1d3c4014b1b87521c5258bd0e10e292c1e1b08b0694c706b45314b15879e2e9a589c70300892c467a2828b201d2c3e35985aa96130a2c0cf4b079fee1a4a581c35f1b4927f60bc89fc95fb0d841a24af9803a48d400d4aeb8a6e42f43e787890fb6442c57583268e731ce42bf4af397121e12577c36117e505762d3815d01c92bb60ff82a295d72e5c2bf4ae186b20cd256fc35f221643843e3813b0e2a) (q (ReplayFast.packedGroup 6 0x2b760998a0b03563eea4c4caad113a28fc26d8989094a0a824c4caad147e227425184da913b28fc44e485f947e217c44ec4cf082d217e0998aad147e150c0498277047a0aec42f84a30d0d217e44e8aed026628fc0498277047a0aec152830d155a1aa4259853d15ba463419d83ad131223d44a68b1f10be00a41e08a0b0e4a307c4198c0c95bb0dcc56e4b1f8a4a2c7a56ec133147e024c13b823d05762ab456e8c0b185606c4612cc25183d30ae4a985791289309609981ad051a388a606c68d1819307e09981ad1c5d303634d828d1c99302e56e85430a7a1aa45568597026628fc0498277047a0c3429288ed11f615cc2e288f695bb150c29e86a9155a165c44e8133147e024c13b823d05760c342928add11da23c44748a0b0056212c042801511d60c8c5fcd059051a402256ec5430a7a1aa45568597147e2274099809304ee08f415d830d0a462fe44a2802f1cfe2b7429a865097f314945058029005e215c58fc0b30109282e741828d1c9522765768133147e024c13b823d05762ab4354853d0a86222c44e8893099646342cb8a0b09462c7c2528bd982662aac7874b1f912e28b4741828f1c952be601c888c95db28fc91c4add92a625442ee8948955b133490c4aab835606b470c4a7b839a240a521c029005623b2520c53d0a8604cc52081be8d530b0c09981bf0376081c189823d0d52150c29e83730b1d1f0e8ea87c29483163c10381ba947f132490c44a189c20f942504a2d826606ac506cf91073a3e9a505c8a30af2225a501c2e7246d27e66da8ded048a3702322c2690abe19124fac1f900e527ce21b806093bf021c7aa9087051a110c29b87d90f2a1ba41a481a10776071c3f883cf1dcd1d7e0438f55249a421c1468419010e3d5409a8003139242142e784a518be038405180a9133e02dc11f8de11386418c4ef8097044e1d7a4efc41b086e411c1b085b4939304d412984650152439c20c49c38ab216c451d89c189ea0c224dac0b301220b2426a49b3821e028a4d6c361078a28fa4d5c41b088632424d3c0e9057e0a6a2bdc5af0af6284a4cfc0b301452666841822b1f4d061e0c381890545209e6f58da5045637023f6c41515ba10623a4c43500c11b760e58b628d6724d4001406180c21052336d12d02ad19664ab85448c0f05d43ff406180c230322fec06115d917c603086dc8877018421d44d380c2134a2edc061185914ce0308aac87ab01841ea41b980c206e2297c061139114a603086588a4f01842ed401780c2005a1b6c06106d90c7e030831e8637018418d452180c24662184c06106110a8e03082a287b3018429c835709ea28ec20a8aab14050dd629c868d0b921f543ee88270bca1acc336427d8a72094c0b3862f04fa17c42468654869b16b45ec430f80c20dd4231835106aa14e41878339216e0dcc1fc842918150c6622f84ab08310c562b687e6861f14e41a68336860f152419c42fd8786209214fc4971845066e2a38bf8832b0f1458f4141883643b2098c7570fd2067c2c086610a6d04be1ac8022817f02fc018412d86b20bea095c5c7222d031e0e98b0c80df1d240ad40618282311c520806f061e0c1c0308299025604b463e4061828231b40638315032a0184520806f0506050429081310a6632fc60f81ab00ce067c4d687570dfa43241c483dd053d031e18a819b00c205042908131025614cc09780a105fa028c00d83d90886031c6368cfb0a4e43ba18ac1411a01066e29485330762065403081410262340467a8cbf18da467c1ce81ab0bf90656520806f028214bc098812b025a0c3c2998529060e0c540ca86070532340460f8cf5188e03a401283b1073a31b403383871a0e0d9c4e04195826204bc0cd81950035066e0998a4100de05042908131061e14cc18c83070532340466f819b183e467462383d919f631b40ec83c50396019c4da431580c215440a58133148201bc0a0812b061e0c1c09780a10532341c8ce80c718da06543038c1f195627cc67d419582820c5418c8cdf033606544cc8cfa8f271e4c4078b008e2f06ac025463d994e44fa2fecaf9183d05862218b74828327cc38b8161028212bc4d341418e2e27cc0a08ca90c0e3324097812b014618f40378283189e06ac0cf90c1075d0586097812b01460c3c183829b00de103c096809282831c5c4f9812b025e32a40508253014617f40438c9f02820a0c03784af051a34da0a0c037184a1484098830f0a660c1c0a08d2507b2313c033899f00de0a6c0b087ed199206ac0cf89ab0eae0e2437e90c88fdb0c6418381df195d05860988a2d1a5a26b43f681ab02c226dc66445fd98ea269c01285fc934f021c64f471794821c5a3afc2250ebe1f5238bc30f060e01bc14c89a713e61484098812b025a14cc09780e9004a0f64051844308ca26cc00e871718e526ce297853306f9269e096812f086e024a4d0c4370a69267e096812f13bd266e1e78344933304c4095812f0142028c00d823f088628324cbc56d148518f64f984651a65161621a85348a4f04c409585270b0a18f4017899f007e269a31ec131025604b44cc803f132d1616095812d005a00ec01589f48a4f0a7c01589f8853f04c409689ab005e266a030c319060e1484299863d07ae0a7c0ef8ca900c2155c4e18607026614bc0b283850b86050c2a28a0b0d96161429389b31342) (ReplayFast.packedGroup 6 0x309c1d481b50f9e14dc88490e10fca1e5401983270afe0d2403283590b5a0eec2064d2b88722d245a58417243e125c5dd8c278ba2173c2329098983b317c0494b498a8e15342e980871692413c7ae837f0872487c24b8b4d212639dc2e88c2696932d2c231854f0a8e174c0438439183a2d247878f9d243e34ac5b24c1d9696151c22185d3010e30747a58b6f08ca32c47b34c1d8a9a151c5a584430872105c24b921f183a00946978d31210e34a48314d318a8e2d2c221854d0872487c20b8497183a00946978d2b20e639941468bce9a5f411c81e8b751da134b629b836523f534ae1af8b4b08860d1c3c690e10e2a0e7469485471d0534a62e88a8c9a4f0d7c6018b1a9a4b12240494a2986ce05e456f8a289a47071c0ce49db8446086c4ed4d21864e1e143d1926687b30f6420c4d1189d234420a3c3c10052051a0e0c1c1136e06ea63fc4a3240919162af8c7f0c89200e4018b589a3f16ec00585611005347613d818c81f3131c15c80f89a37002412e847f015d077e180830d03bd34660ff80809473163c51c85928c73049426386390cb5345e10586e69a2b17b432a4d1388c6104a688c6090d7d343e2f6865095572aac70581b11e1d11e601c81eb00e5099623c826489a313442008308947b101451e4d0d892a09fc3284d0b8c3a46824fac3f713e91d5668587551f39342e0d681ab1cc9342624483089a0f0e4c2bc83230b2a0cd472c4d03a3ae1a6a22ec45d08310c5e1fc83169a030e745f847398b5e1ce25c7c179171e42fa672c3c3039a44ca0add1bd02b5330e139827f194e330a66ec49107f60c22661ccc306e609cc13f8cdd0612339423280a699ff04cc438887f10ee15844134aed998e2bb44214cfb83ee07bc47b4cf7921225cc2ce897899eb1e3c1088c1e924b25c4492878e995332a44394cf3826a0c4c678c30303b533be00d8409004133ae0068cc7120a102c2cf895c99d300f46474ce58a561932671c45d0611337e46d88d30b36238266ec27f04e6121c0534cdb87fe0fec4248cd98012233a66bc8d111b6212429e8543118a164c01685771ad533464ac840910b12bb6005887692d70e4c29e85430266068c09c802d0af2165c716493991da2bb44b5492592722494108894c999f05cc6d14cb9826632e2666c0091091332e6dd835f1b7927e609a89f8999305cc6d7835f1b612c0e6d08b031b3d32e665c8d9c998f001c0068854998709e413f84390129330627e867e997b32f436f8cb9826a32e236fc6df197f0d941b39002997b04cc6ce8f7f06ca3e0a65ccdad196b05cc6e04cb3918e04e44714caf91de0cfc4794cab912a226c19f8898995321ac0a9886e994f029c27f80a097cf04d45f346f382121bcc35f4c9f8dae07dc645464389d613c44c342658bc209943214c7d98fa140c27d80a918fa13d428e83730a36148428184fb193e073409a80010a86028c385827104aa0b8c48180ef0d120a2c1468f6e993f04d464f8ca58152028c171926c98fb31f408e845f18fa00043858062993f00042a1868901de327a4d3c00105420b944d34c7d826a077463e4c9fa06e227479a4c7d993e31f464684671dc132360e58c8c993f31f42a083571dc2072c6448c8d8792242263ecc7d191304d40ee4c7d839a0f0c4844c7995ee31d63a090a9221604f410d8a1298e702dc1844c6d86e615041aa845707a9313e13882ef04a91c2e09a80a324de02a234ec41509e6105a22dc54108b60d5c27a841887e30fc426180710d3a205c3854c47a31e04fa4c8c08b082925fe4c8897f0bc224aa616c8db11ba15744674c2b8f76047a612c2c10535307e4aa85a11205304623285a8981b04cc64681331f120a2c78a4bf9826606fa5ecc571036a0e843cd489d893a0a444a64373913a0dca341c683106528fe0998203147d2ab60998a3f857a06ea504c58b037d262616581330b12081c0de46cf826a07ec0ed46a9835638ea34fc22b1235129e3a8910b232d0dce1b98433012d0dce1b984a68a4b237c3ba888889b7282439044b380020aec60844a7913a2ab43548a3f0a4a14f42a1833b09b6165c4c4869f11da23ec44588e9096600ac42584a70ae623dc2e2c20d0b89129e2538bf9073a407c1469086894f129c367885f05163cfc1ce8f5490bf40241ce901e8d9f0ea41d0900505163cea259c6a9155a1a7c47d889d11160ae44c488e9147e23b42a1853d0b2e0cec42f85d309661b3c32b806c8d9f0ae42598a0b15ba02f407c872510661a6c14686ce95bb2b74728828b1c3d2b76148828d1c1d1a7e4c485430a7a1aa45568597113a28fc26d833b0d3e228c4b58953005e2b7458fc133035a38941cd8e2895bb282c60584a717b11a7e4c485430a7a1aa4556859702661a7c4a28b1f181a282c56e828d03563e12606cb1f13121a7c0d88c2512892c7e4c4869f128a227444b84b3147e2ab442f85d30d52150c29e859709b62c7c15b8657094e1c844198725181a06c40354c0d97b2030445a87d31816290c42b804d0332241a605c28b1c951a7e556889d147e136c25184b310be174c15b85790d3e20cc3928a3f155a227435485430a7a165c4c4833b181628b45054b1f856e150c3408aed0af21a7c4198725163e30344528955005e282a606c2b70cba302e449802f00d52c7e56e8e83005e224a576c94512da197456e81b1183d))) (q (ReplayFast.packedGroup 6 0x87430b821b042e277c69f8d471c4e08ac7334d479a8614ec29c8ced2452399269fc9df042e086c10e853b0a7234fc6768b6706be48a473b4d458736350620d8419092e43b269fc2170436087430b8d3f04562d9c1af8e789a7f085c10d821d16ce0d7c71549df842e086c10e8d1913bd34861b08b669a332d9c5b8c35f1cd92d9e3af853693bf085c6a18e608ebf1e543c48bf1068d085e5b3821b042e350c10e86170ebe277c5b8925b16a2312e1af8537151a1e245f8c44324420ca25b8c21b042e2c8a4efd06504563e623afcb670436085c6a1853b0a7233b43af925b20c51d7e29d853919da04dc5b3821b042e0874190853d24b62d448ce8ee71356277c58b90c30ebe072c62549aba49a26ac90f4b67843608745a4c39d244d050620a849702812d061b08d20964706ac28a412f825e0072563c30d062608f2069c0b30126025407e80d3047a2a5613680a093db0f0c5f849cb87362c5a4ddc3c307362fc241ac3c3159519be1d4866e8f9b172c29b466f836a2c8a2f2c9cb15f90ebe0e890c286eb05e4197421d86ea08741d7854920890ebe1ba821d075e2d9c54a90450aa23e948a8822b095e27b484043af9a86418210ec375043a0ebc6a185490aa2185c83190651f32172c1159151086e12bc20a9069106a34da1d7cd43207108761ba8617043a2dc454a85492092179411587cf1426442c3e6880b158d08761ba8617043a454420b84192092179420d844308ca1f3c509904b0f9a202c6a5421d86ea185c24b84af043a105420d84372092179482687cf217a1a343e6914f1a8e19ba10ec4af092e0dd430b8443075e41242f2904d08ca284c85e868d2096202c8a7821d0cdd0ebe1ba8551081e110c25786171a8211941138b410b9e0ebc3e785370fb61f343ca834706b20cd41c989bb1f5235147d649bb8f9e442c5db813d036a158473889bb1ce92d062a8908d1f5617445db81b51ce52a561ba86172106411c2e59151086e12bc4ef841486eb0dd454a8b490c2e152429e9151086e467424b841508862dd477b85cb1681293e29b8795149d2d2630b85e5152a294629b879514a12b1e09f813d02d605cc0bc8b491ba22b1c7ec4b49969206ac7194b498a7209f40b3823f158e374c3ce925316012b1e29c81650a7a2b1a54ac3750c2e14f429c8a951a8640f481f854b0b963e2c81d822b0f9e442c09e816b02e605e47e88dcb02ca2b1e059919d00362c8403d8d18952b0dd42a485510c2e350c838906b1f3a172c1159151086e125c25584a5082a114c18487cf220e442c1c9813d066a05e41bc8dda86eb2b1c54a83751a7e1cf487b910b0c2e350c8a88497071e0e8456d8e66958f2a541ba8d3f22162b1c3e785d10b9e14f48a88437233a12bc29a8f00958f0dd469f873d21ee1cdc86383c516920e4254ac3751a7e442c30b87cf0bcb173c2e58d490f5e416a13ec46504fa14d21baca950c2e14f41ba85e508ca14d492684190836125c6a49125220e0e846a68ac71cbd35368ce8ed29a9317442e5905c8bcb2a541ba86170a7a179482d85cf233a14dc7698795224a2d2690987be8bcb2a541ba853d0b961f3c29b8a130f9a1e5440585e508362b1c5a48443249a106424b9125233a3b5a5a4c7bf169235246a5cb0104261e726a4c53d233a3b525a4c53d233a3b3a563c5cb217a453c29b87950f9e1f3434685eb042e479456345e5952a172c29b879506ea477c20a43759a86185c81d903f0b961f3c50990bd0f9a202c8a783752082179420d8417243e105424b904308862d2210ec21d1601179631a85cb0f3a1794109868d1602493c82143759a86119429a924d0832106c821849706e9351e10b85ea952b185c2a88d4722a210dc6a08d43095e14d41138f9b1f3e3e8c54a8fa1106b1a340e788349a8f14f48ce85510c2e454421b8d41092e12bc20a8535044e110c54a8d49224a351c7514d4996ea3a7a6a3d1250f9e3a9475387cd1a8b1a3441a4d4388c60f6269fc617219e089c6a08d3e82ab0e840aa4d418a7a454421b8c5f012d34fe09b8d3d8ae2154a69cc5cf0b963a12699c5cb0e6934a62529218984f073c2f44b49960208745634b418a6e441c3ca8ae187262b841a34ac3886e487a30bcb490c2e2b0c5a5854d08c611945a0904106fe173c24b910d1ca52d065a584650c2e2d045618b49088615341bf8497095e309c658c5d10b9e417a613cb750a7a441c1d0919d1bf9185e5a58ac3184e2d24221854f0a9a3e3423184651caa40e482581b50b9e2edc3e785371426084c88587951016185c89e813a96832b0c5a48b4b0a9a174c043846506fe3d0c24b85cf1e76441c1d08b409587309c5a48b4b0886021c6948cb1073634d423184651e9e0dfc2e78ac299632d2c23284631a52309c22180871e8e32c47ac4d29984e2d245a584431a6634e41af8d27068e1e3487083290836487c6948e749a7334cc5a58c271692153c69b85cf08c63e645758e609a6f119423190669a67309c5a48b4b08860e6c91485d10b9e34d423284631a6534d61af8c030e2934ce83c8d318872487a697d0f72481309e5a5846316922d2c2a68c2708ca0dfc8288e57092e41142e7910c984f2d245a58087184e0dfc23284971ec2173c5dd8f529a57297c0494c2796922d2c22185470a9a174c695906116ae0dfc229845f095e12941848e6d0766) (q (ReplayFast.packedGroup 6 0x5166a1812f02a2034c19080310c2e021c011838103de05147a48ad51b21008e19080b307da106c216802302d6133a0f7c5cb025e09f406980310c2e14f429c808704262a9c68684150836022c04680230652311c59e8a1102d61e2c3c381ef0daa09a409282b502ce1d8c3ee823f013217ac1128a49098e0b5c38842138006084c20d821d843a1052109c023065205ac3c18165218e0d1c2218419014613e40298c2a825f034c1908031010e350c09786391e063c241af875f0e8e20243ce841b085a084c0ac8af502d626b46c44213810e00c430b8f110b9608fc10982450bd20f34789479d81a6021c6a180311e12185c1af875f10223c4420a8535088628dc78946398c2e034c0978087006218e41af875f0e7a1f843ce841507da110c1a3878d21c20ca44ea817317ea278e109813c93ab3c8c4fe8d8a8f3b034c31c80870c2e00c41af875f0e8e1cf46a18321083610b43ce8f230b9608ac1ba813d1b1626f60b589ad8166133a3cec9e304262ad231cc0870c2e00c46a18f4d1e36172c1158173020e04f47a787370e7614d485487dd083605642f4823f079b18cc532421787522db2097cd4301a60c840188617010e3d7c7868f1f1e9208ac10b8419082a132420d842d137a3654059899f099e13e4615816b061201dc09742179a86021c0188f490c2e3d7c11580d30642110c22984651ec209145a78d950166133c0b589de81a700c430b8539010e085c1e685511ebe3c341158437082a14d41f68f611b2a087478f817101a5087655380950126275410e43cd842e00c40438f3c842f00c430b8087042e2cdc59785710b96350c1e685531e7214dc5098795101618e42218465068e3d0c1ac83651602363c12280b3144a3c6231cc0870062085c59785cb166e0f3420c84971e76441c1d08b26879b350c2e580870c2e00c42a884371e1210541f684431a5a362210bc0870c2e00c41e68b6f0b9608ac5b782170c720dd46c746399a8604dc05983ed083610b4267816b027a1cdc39d90a90fba1e742f48f430c6609f453290af1e31133e010801b08120df21f6c0b3082e105404a809308be0b14267823d04ea14ba1e6c137010e185c01885710aa60f348a884371a86125c20a85351e9a110c7b585cf0a6e1e5487b834706b20cd41c9838f1ead0f3630b81370ae2154c04380310b9608ac10bc32f026e14f429c816b02f205cc10b8167048e10dc20a8aa707472b5c04a421d858a08f210bcd8b22a210dc00180b3012a024c0e7c2c5140d05166a18f1b04fa3d3a083c17301a709144ef407b875206d455d404986ce351a018c107042e0124059803101a611941e68417083601ec5a88b651572172c0a1c1cf0f3901ee10e857100f60ea402483210766034c059845f079a486429784430062041c10b8d430c2e0cac3c2878721c21f6c3ee814319222b6c5ab4143a0ca35147cc85eb0362050c0a283a30afd0f3629e840f1839034e6a8841880f7041c6a1821d0c2e398473885cb1a3100c610e83210c2e04dc69e86170a7a0124001813701a610b420d80250166041c10b8d43043a0c8403d816b027a008c54b87370e7a1cec1ac90c70dfa1f7400e806507da26b432b924d088627941ae835f16e20d247728b4d1a760f340d585cb0bd618e401849e5a0ca351483090f11a6d26b610b821d0642350c024853d0166000c0128617026e034c216807b02d604f48858107149e1f3a3b0c1ab13c901ee010801b164201ec1be4049820e085c10e861714c2110c23280491752378c2e58d351b4626b41a3875f0f1a1cf43b088111bbe297409e841b02d605cc90f8a691b6534d629d853919da37846ef8d271acd2ea60248a610886041c10e861706c20d1c3af878d21c20ca420d921f149e14da534c53902ce08fc5808225051a4232024ca6108ca114c08382171a86087430b90651bae34dc5349069243e106c0244a699a86375c83283210a7614e432b80490836105c69a8f9919da418c53490610702193434683670c6a2ea269ad06115ab18d46a9404980924182530c107042e350c10e8617249a105420d8a4f14c241946eb906915aa1a342f587dd0f0e098c8304ad5a0c641842a5836715aa3e62530c617020e49345278a6104392ae6842854b1f55298629b89ad0ebd293e2e885cb211526b61af83611bbd041e10e8ab91a9634d42328535249a106420d8497020e35444d685d10a6e293c3af83c514c126b610e86171ab20d844d6875f0f9a3bfa6acc6171be2361c6abc5cb1aab0f145274d518a7a000c6a7c0e1133d352e2e78a51157134d655c821d0c2e34d41ce8d4b15a614dc3af835f1cf5352e10e8d35073a2ae430b924d08863a1473d85cb151934d655c8107043a185c6a5924d243e110c20d8d3506561e0c86387bf1de5352e9138ad38ba2172c84d4ab9842e350c10e86171a8a2b4c6a58b491c4e2ae47314d4b9a8614ec29c8ced2452353a569c6171a86351410b821d0a7614e46a58ad319da353e5a48e6495a7350c29e8d4f1aa209f45a48e671cd2398c71386351aa6359400180d308362b4a6a9c36702f204f4510856a9aa338d40d58f749a9f350c5a48bb71c4d35361ce878921ee488a6a5c6171a863514914821c9a5f1e246974d47848a12e26a2c5d10b9e172c83b87af20e934fe2328d450a69299629c8a6493bf46a409e42179a86) (ReplayFast.packedGroup 6 0x1b5c36a898a8c4304cc09a8b4d0c4205e40b88fd48c4304d4099897b1b9d143e17982e50d0100563508ad7002a0b0c287858b148218824bdccc91605188600a850f0a8e2b5c35085f904f2081c2b685450b8614ac32986210829227e27c82e701c6047a41bc4fd177120be34384f70d011eae17182548d330bd4031450f95ae151c35085f904f215b42c785350ca630c40c9850e8c3703743bb449183f21242298c89f111a167c44c450f8a4614ac1d84509825211c45b2449184b6054c68f447b899613cc184442589220df2052c4f3015100560cd856d0a8e1a842c884030bf202942a28373002a2b5421283090c922ef2212c51b166d00562a3856d014a15141b98135002a110c0cd86a10b22100c2fc8ad7084a1a0415d847b0532458417380a888f712b406e8309092a024a212c4430ada151c0cd86a10b22100c2fc84f718360c22052c56d0a8e1a842fc80a50d0e1a0430d8530814b151c35085f90ada16440cd840315ae0aec052849504fe186c56a84cb061212b45f640a5802a109417382e308860292212cad70576151c35085f90ada09e423d842515a911ee60e8298884b186c329851b177900560cd856d0a8e1a842c884030bf22b5c13c897b08da005456a8b370ca60c2430d83730a8900564bd850d0a1211b456b819b0ada151c3508591080617e413c85710ba6195c265830909ee13e4279801517c2299c5f18699105220dc3298605165d0056201846d09960c24279850f0a1a174c32b847708f6005434c882f0f56109419083b0802b09e45d08ae7130a27ac64c8a65011200540028a27028e27424bdcad704722fc456b8239033615b42a386a10b22100c2fc85d30cae2fec2658309092a121c324897b0a8a14c43408bed183b037404945318ada14c42f34bfb8ada151c35085f90ba6195c56a8a2f05d21b3430e861b12f615125f8c19b0ada151c3508591080617e428d8bf1166e2b525f8c19b0ada151c3508591080612b427b868117db170c182829892f725ec4c288f3056e1bc625f8d02815b02b424086f097af0f3c6104bd3a3f60cca124c24f04920a8a5d4cdf703623a82567c74d03a22b3c3a94b838476025a5b8c35f23ed03ee0fe82eb01f52dbe23585550c5d295e57b90ab13611a8e54390ab22310ed635086a3076920ae350882a941f07444d88a0f14ad113641e87b508992d961fa87c096af05a40c74713809a1c4a5a8c1290f912cde3608b370ca517be16385ee969f24b449085a111fd04e609c8b4d969a2c0c1b383611f352d366cf8f8f02ea3dca59ecc2b014506ce6ae8d691ac605cc1af8d5f0366359213fc49504fe194a0e2c5cb0456071259dce6f035a38a259bc3130b851f1633b87c48bdf09e42f7823c965f0b8435f44db89b603e2593c215043e012a585c40306112bd63d090c723b92b6e1e9837106a12b5e2a38bd693bf05cc4ef4ad58ada2fea55cc23b16d62da465085fe956f10bc18441438b8e050a0a3c1f1028d2a9e2a689f2952f14e42ff4a8986060c2c14d4a6987f6102402e4a658a8a15541c24a618a6e0f3c5854a5d86be2fc48a54a49888646ba255c4ab08b928de1459132944b155c4db4a1189e612c2503c4050b2527f65448646846f13e411b49e5820243124f1c55508c2275620c8415136b0d5c51d84f509922674184452d854e0844296876d05251b96151853903721b940a74533857614ca224c77b0f6611224cdc4f507f20c22404c48d17d91f762e3817a8b030ea40d885808f9b0f141a242b393620f3c159469387521a4a3cec3ff061116562e385948f0f09b412a830104791cee20083848e230a3428a463986ca31c4670461782b2039410d913882b305cc50987cf2152442c4f1815887c30e841f045eb9986092c31745e98166028221dc33706720fe421d45958c6a27121e6c55902c90e1e04a826d07450dd650990c71335062e0e881458ba20d3a069c5cf01a500c6018835481a709145114031933e028c05b8386804700c40698d43010e008c0f781450c2e062c1ba87cd1ead0dd60a280d30062185c0438d3f025e48a20c5c75f1a5e3d1a011c3750b9e18140118d43028a034c1908031010e062c22192291c2a3d4c6938f46831710548d7899f079a0bb40c2818b04a90dd60a280d30062021c1ba8f611a7e3d4a1bac0d31a860c841ba855382d610b64d68a1b079b10b44d6437581a6021c018814506ea350c7a78d3f1e8d0dd60a280d306be1d7c3f091f6842708fc5e94145810e185c018853b0a72008c6768f5d1eca172c0698d4318963d2a097c5cf0b963daa011c61701a60c842a98d4301a600c430b853d010e008c113812f06b207bc00180b307da26d4048801d085a10cc109845f09aa0c24166840b080a1652097c0230436350c0698031010e04bc5b38f08825f008c10d85711a86034c018808704562d9c5c140238ae204bc13e8d4301a600c430b8087028a3c445c18b3b1ed60d7c2e7802306ea365a0a2c12f04fa350c06980310a72021c2e581451e1a3c24789835f0c6a1d7c3f08809102215ac2f4816b0836059c20a823f156d05162e58d4301a600c430b853d010e05141ac81ef000602cc1f68021003a106c216843302d62a5c09e83930e761f742f5868b0426117c184840b0b2a324c4da4213816610644cf804709f230aa0f7c1ef06be33120f7d1011e91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22cc42380370ae6157401586148c870494458895112a613ac36a8473098e2a9228bc06b026a18140548c4f0145143629e854307f20ff42c741ff83fe076218fc31f015112b61b088ce88f304d400081db03ba07fc02e4369826a04cc5ee431fa2b201ac1778373026a095405186c118e50a960358373026a02a405182ef04e2095436082a505bb143418442a580d602a40518271133e22ec177813504aa181430f898306d2243416e83e30daa048c00081330a2e0a8c0c682a511ae09a418f8779190e1bbc40f8479130212b407a867714d2256a23ccc370dce21744ad800b08f1145e4868517089a235c321867783a2175e09a81330bae05d40bc8e948c87000403c805a8baf04d40998e9f02e23ac228bc135026606444868541147622ec29e8135000204cc46b84ad0b7a175c1fe840312b625bc031833712f600fc6bf44ad91ae260c09a89810abe11be0e68db486d30f8c11f81350002071c0ee80fb03b607fc100803714d2017446b81e510ba26044ad83bb04d20da423e800b148a1912213c1d108dd0c7e09a81e903b62432035c06b0a2d0b4648b8609122501ae213831f026a150c099870b0152028c13883a504aa1a04180830500d61a840de827f0e560b4430484ad12a90b464a88199122501ae09a831f0152028c1388255060a0b441d2870b0cee109c0358643024604cc68687870de6267c0c687ab0da218244a8891311ba0a2c3b647ab8246255448b899311c20a2c36a876d83d22eac61a46f3925a18244944677863e01ac21385170cee02a409a81331696028c1388255074a1c2c18286f30a7a493420a841b133e27cc045818d0f563dc4782876d12aa030445247ab826a1eac7e58dad1f822c941b08b9e8f571db44aa88a511c203040b88d8c8edb18240e689128e5723f430488f88de7150c34084951a1e1052306c6090c1a250235fc9930c2224f233bc517084e0c7c09a854302661c2c05480a304e20e9412a86810d120c0418282df1efe19dc48b8609122634343509015037a06b44714677826a07347e14517930e0c7c2a1870b0152028c4868271074a1a044a5819911e626242ce89808a1b02dc051446f826a0734754442781520c7c21381351f9a01ac32b870b014609c41d2846f019629ea237c135014609c412a82d1074a190c0008f350de6042407389550e5602243b6892d054e0a4a16fc54105bd109e213841485bf0d5424982de884f02a42a184270d0201ac18f81350cae028c138848f04aa343c16880870c861bcc084898713261cb42398a6e884f0c7c13243b9811603a216fc3730a8228ec4e0835680d701ac45c88c3117613a418f85430cae1c2c05480a3115609c424782df074a1a0468788bf0c1211cc6888a6f107901ae18f8543077201ac132868887730c7c2a182650d010e9609a87aa84cb04d4652406b917611bc46186d109d2000432b867718ba0b6428688bf0c12344441d883d107e455c8bb917f04ca22b405182c706e604cc13b8089047a221c2e986a1024a0aac26087c900d6109c1f183a506420ee445a450d9186000433b8c5d11760c7c09a81331986143430888af04aa1c2c0518301060a22ac68686a1037a0664454450d8cae230c45d84e9000219dc62e82d90d7e20fc23786d1063e1c2c05188ab092a14342d088b68a1b13d41b9899b061222d41f183ff097a2d44423432d8116028a18fc31f0a8218a420a832d0145142e24a80a28a0f0c8c31044ad8332245a226c13502660642196c4951986345214ec50d05390c7e2a086290c6218141b985430cae1a0433f82e3014612544b5899b06ae2654276831f095a141c1968961130a23044bb8471067e11345974507910e226c2568cab112a2cbc238844c89db037462d44ad8a0e12b2196c9950a820dcc2a1867f0c5218c434082e3014612544b5899b06ae181432b84c7063e0cb4256c50b09d213b428b895a865b150431485430d0219fc31882e31986028c24a896b06e6266c1ab831f098e04944ca86d10c0a195c1968b2f1076205c39085d30ca90cb645d88b70ef622ca18fccc30a7a100418f84ad05320aec32a8425065a18024cac54106e6150c33f86290c621a0417180a3092a25ac4cd8605130e230c4ca897909d6048c3698a6705320afc45284c70ef6258c20080168ef711c419f83e70ef5299e3698373133625e425680dd063e0c24452896307c6131c238833f0ef72f343bd496b8a8218c42a1868105c619fc302865714ce25ac1868299017a03745b28ad70de623f4452851f13292d9645a896d0de7190c17086f2966f15dc2bc898c96072c0c4834139826a04cc46d895d11ee04e4493496b8a8218c42a1868105c604d40ed85330c52330c188867f14ce028c24a84970506195c4b5801695cf33dc35dc6bb0b42167c4c7451792de22dc28b897892d7000466186050a7a27cc4cf918712d60ffc031807c92d7150451d83e3000214f42a1859700b6078c5a78b3714ca2c0c573896b0b4225bc45b851788e2145a4b5c8e111fa26544b58866966f25b448385a112c92b9e000805b03c604d45818ae7166e07346338eae966f04d476e8ee719ca3aca581c8c711fe238c426896b12292b9e5738039007a22da573c8670b423342566c13315992b5e45488c10a3e221a533c2bd1481299626184c51145289e88b8ab493d721842ae886293a3) (ReplayFast.packedGroup 6 0x2c641d8125114a18140008657017a03e4339867501d900f617a853d026a00042a18657066e164c1fd8379049600f40ed805f0fa60db4076867303dd00f609a8133032214f42a1859306760dcc32b830d041e07740879161016200f2263c8db0aee231201ec5430a7a164c3cd83f1005e00f4196884882730494036806b0a8228ec000813907f60e0404c8cef01f6226a017c509005e222a167cee71da20e7470241ef8f3600f44ca4139824a20ec03688a500d60bd432b924d08321f4c04c86730cf617ac01b8b4b026a04cc00e81910a8228ec29e8543012245ac563859103b60ecc4e0885711a2223c4ab41258a7a20ec036861f083219cc32b806b0c0a229409284050a86163c33d8133037e0b3c926809909a904962a1840507fe14f42c785411476102419b89d107c604d4099826d0e4606fc04c88c106d204942638191107e04e40f784db12b6257c4ac847316a5136e0438cbc83df14f419b854114760f8c39581ef0c4104e61ff8405081204cc05e810f00fa2b1c2e9813909b501b603686730831142628f80290a11147e422802d112d141e42c81290ef112460f189731276253c49382110f1d0f0629e833b10ae2154283885a80db01b44c880a68473150c06b883880db150441d862f114a01ac099877b092206fc32b806b107622942a0862f0ef60f04248806d07f60ffc11c831f148614260178856863f05ac00f853d066e150c099832d07e228d418f885687e32cdc3e4432d826a04cc71d8e2d02e235aa11cc16b003e14f419b8543026621144458897065a2252036c65700d620ec45285410c5e1dec1e08491147604cc03684090f3608e4422888b1132228c3aa802d056e2cec1e283f084731e6c099802f11f61e6c01786570472147c2bc80871c9508e63cd8657109623dc477803d0ae619ec737838911e900be521802f109501b63bd816b2302195c0358541107618bc66188a50ef60f0451d84910e46230429586550ba601b409cc4c70ba60ae434d88310ffa15040b5853d066e103417a8a3b0d0602f43e98079009a0a8c11c81390a1223bc2cf88e28a1300bc2ba85bb12ad01b626382b900d90f062488cc30a8228ec29583f90802101432a85d317f21eac46087230da6131c3908833102e1c941e088f30a1223ba248ccc305ea14ac29e80010a8615c4286858f0b22100420286cf00be195429887d30ba602f43ba898d10ca258449f849112291dee45b867b083103e62a08a3b07c604cc0df88c10f56049439186d3098e03e447988ef11d6139c3bd40f982661d5401480f916751c8e09981bf117225da07cc02901f21c8c39286ef106601c432d83c50aea25ca45bc541114a01ac17a8a3b0a7a04d42a18657116e10241fd84010b1e1e6c01e88490dce265201ec5430a7a163c09981bf007a222c44c8755005a25aa01ec5430a7a163c09981bf148600f447dc8fb140225da01ec5430a7a163c09981bf026a247c01b81dd0fa602f428f88ef007a238a3cdc5430a7a163c09981bf10ae259444b879b148628063aa896b87862cea45bc8a50a8228ec0358657116e0fe41ff850d03c600dc02c896b1382251448381990f35270609981bf132a27044458a01114600b41f849c1826606fc521891f11f6254c59b8c0b1555247e09981bf1486299415c83f111ee23a448f857318150fc60f88b3707e1265609981bf109a214c0cc884a92d701ac45b85411476043c0f1491f91ee222c521838a9187212c004886c916f150441d862f1986229430288b7080a029c46188db11ae234446988cf11121b5c2738a65024a1dea461c13502660824009818c917f150451d813300f201dc8c381bf107d22de2a08a3b00d60bd445288bf0002017c3e980bd014e02cc45b450991d6139c28448c18266222c6558754917f14f409a854303b61b3c0fe8591107d22de2a0883b0c5e14ac09a81330cae064445b48b98266261447d876d12c122de661888911be195415c85d30d0517ae2a085ea914b01ac17a883d0002102c1fe889b80be49343e947b38002102c1fe805f080614f420383370a86150451d82070b7a082c3d58517107e223c475865912b21ecc482488f8a7a04d42a18133001618845a68cc9036637646f48db51bbe06d41d48ca2910f04d40998563169a06b46f4483f8266235c46288d30eda233a41ec1350402076a41dc06b0a3a2f9240fc1350266207a41cc0d50d0d207e13d8813803a06423e4c8f70ae623ea3d9c02d007a2c7c70247ab82662174425885910aa1db619f87548a2724cc4b389450eda247a288c5110a2614b23bcc93512e6251c490876d8dae14b6169852c8e57256c14e895912ae225447584e710711bce1218a9c8d071c8426386828dcf07f40ed46c18d8222ac01e88468d8300fc01d884c8c8704d445788ab02a6190c20483fb108e33a445b4643917a04d4459856103a23ac228bc40b080e007a271c00100b60ffc031406b80d61062196c02d063f002c0d942a5922625d42cf898a853b11cc238895e80d701ac33d8673015204d417780a304e2095430f8517063e0a9429a829d0c860cb444388a309d6228422587b31026138c046888e8c8711cc04588a0853b150451d83e30c860aac36084eb01820b5c084872d0f6a0a7422546c1824a0f8c45f88c10daa11cc2638aa509ce22dc1fc83fd07f60ffc0f188b5117a)) (q (ReplayFast.packedGroup 6 0x38c2c785310b2628e43538d0b0382017c1828579023d038e3bc800701360dcc18d876d061a1dec07186b10abe02423bdc76d060a001c27f8ab08edb001c27f876d05ea2ac23b6c00709fe0dcc2428309080e0c6c3928ae6874f04cc2f78cc3000e0e9c3b68d0a8ef31de4003809b0a8600041b9831b02661dec02f811b0e4a2b1c695870d081e48523bdc00701360dcc18d84ff0266047c3e983010606038c11e80ff0beb17d40494779800e13fc1b9848506121004203853d0a8604cc2a08d31158e1de42c78593058e07023bcc00709fe0dcc0888d31247a0e9c23286cc8eeb04cc0df886d10d621e439588428edb04cc2f985ef0472024a395c02d163e0cb2392c13505e2076a391c09f000d01ae2a083d306a5001e003837300d628ac184470d85320afc15d80908c9319241d146e7926a24042d08940824f04a409388428d7f123404946a3816e029a03cc135182901ae035854309f2141403c867f05ce0b0408982988c8b044c184461f95da212466c886a8c17122c04a4269898e234203cc54309f21414344403d9abe482c6ae4007800e0efc134840b07fa14740358373026a00045a5803d0d620c040ed805f00f100f6003840b07fa00f4071806a877f08043d942698c1602d401e800700d60ff420580e30d42182c1df85410c5209a409c84030002262435385bd0a860a8c17382f10d12017c088849714fa00bc7428e4f1ce638242e58b848c1b04cc5ff460b80d600f400383fd0816182c071c5430d020b9c071460b826a001c20585bd07fa147403580010c160c0c0ed805f249a30aa305c0070d4e16f403587bb054515e6237809081c704d400085430d0219fc071889f24aa017c2bac30d03b515ce2a1858d0d0219fc17380e317f9142647e88f70b3623ba017c509005e23b22afc3730a8611bc07f86a5057e1a02003c007198614ac5a586548a6314f42a18be88a3f17bc04844e991322164015896488df150c06b80d50d110b4609a824b83ba2b9a0fbc2cd012103e61fd801d0a7a150c2c98135026606440f78aed03ee03e2121c13505a107de6d28d6917b237a20f7c3fb07fe007c0f7886a800f00f403585410c52001c13481390a7a150c099865703ee090c57382f10d9e092c200859308de0de42748fb31cf641fc5ec909089d314f42a1859309d216bc430896711ee00b458f44e9826a04cc7dc8ffb1d02136e0b9847289ab25d42af897288df150451d853d13e60e02125c06b007a1504314800704d204e40fb865704862b9c03682f10d9e007c4c8846f09aa30b412589930b36262a26ac13502663fe47d98ded1cf605c4239c1ab0d4511be44c885912b225d44b988ef0052157473d42438a8218a41348a3b026a0eec1fc83fb04860b4602c81dc848714f42a08337027218a409a82431ff23f6c7f3835f12c625742ce8904848714f419b81390a8218a4099824305a23e547d0835f039a2412121c541027218a481581cd122e2434489891112022414274825f04862a8c07a42d18a7a150419b8543026605cc616827b16ae080c2c982d10eaa08bc82b81b11cb90b4647e88f70b3a238a14ecc69027509a609a82ed24d904e609c86bf1305001e01e806b000e07de1ff8ae7016304d417891ec800f150401e862900d6001c05880a6827318344c3860b126d02c61768be680db04d417886e6800f00f403683fb19be00f4677806d07f604e42a08629026a04cc0fb898f1302218443f860903ea001c0588da902e636e20fbc03d19de01b41fd81390a820d6431481f70abe09a405888850b3621ea058c007016109a6433859b19a104e64c9898b0b3625d2036ccef007a01b409c82678496262c2b0895e8497157c2b1895c827300f4677806d15da15043148ded027221f44428609110104e60998da5026a36d40b68541007a18a46f689f907c601ac058898310c624f4176825504ce33cc0e582d0816337b401e80b110ce182442e40b1826a36d46f689f907c601ac058893705da0954679877f03962432058c03d0a3a0f8c035860d05da1dfc01b8079a49a047a036c5410c52238446e884911ae21ac61688cf0c1200246f6403d80d60dcc09a800105ea20ec30288a500da187c01e924d0fa602642f5813901620eec03c805f03b60c3407f40ad84d602b2092c13502662bb407c83c31b6237640b98da081f304d40998ddf199e36ca03cc3bb19de150451d853d0a8604cc204840500f2013463b8593117e049467583bb01f232e209cc135026603ec5ed8135000204cc02f83fb102502c612580370a8228ec1f1800119de04e4058805f04d2237442488db19b607e43bf40b180b202c209cc13300f231dc09c4269806e0f8c09a800100be0fec663826710aa21344f5846e84cf099c0fa80730efe1c344c1917d053a02ba125c135026621f4440887f10f611cc1fd83ff00b20074421886f032207e44358aed04d2073432241ef87f2336c66b41398a7a150c0328409080a0ffc66883370b2625d446988ef001b00344434125826621f443b876d10d902c64ba887b12e6234c134855f015900f609288a500d60bd429e80010a8604cc09c803d0d9e06fc1d5858f066e19cc33a83fb01da017c3e9403d8272049403688a5107601ac2a08a3b026a04cc01e83f908020eac04c801d032220fc67d8aed197202c407cc08702662aac6c88caf11d5) (q (ReplayFast.packedGroup 6 0x3fc06181f5005608e412e803903a2213201cc0090d8215c4003837302520a0416b8039111a23fc48889090562098418d87a90ac22412140c009000e195c45e88ad0dae0244296809d115d0976140825d03a222aa140c8470182211212ec0c115f108e645888530072240a015c133037e150c29e858f05960dcc07f830517fa038c11c825d1bee3a5c145889310a600ac4a2425d82662b1c2eb8d771b060a2c34f4239826a04cc7458d7102e23a220fac8a71092231c46888db119223344448039054e0304262802b0715030e29580090002016c0038373003e0ddc18d86550186229c42488d3119a222401d80c11515030e000800900b6001c0fa86730d9a189c3218491124a030c0ffc6c103a22422061c0c309aa13a470140c38b3e2a2c061888c83eb150c003868902df103c04b404d8a5604cc0df85310a82150c29e858f0596070456382030626002451c80e3000e0dcc026811f06362b9a08fc00100b604cc00f865514fe099c07a81d111fe2414426800b104d03d62eb8d7e809b002400086750ce603ba004c11f0012001c27f837302de0c24205804d01ea1c4c3e98ae681eb12bc07a416f88a6001a08fc373000e13fc004804d023d03d61b9800709fe002402680f5023f0ffc184848903e903d600384ff02de150c00384ff06e61a2407a830900120134173811f08162b9a0fac08100fe0824297411f826a07fa07ac0f508de001c04d8483012503d6026800709fe150c08f87d305ce1a22026c00708a60132071c1330596318a05dc48909060252027c27501750136004804d009e001c27f83730612102c573800709fe05ba056c135026606441968c2d1ced0026003809b001100f67168e4b045639fa004c009007a023c099803d00120b14056830305ea157c11e40ad807a00241628373015a11bc07f40ad800e13fc29a86cc80f704cc6d28dcf1bd201ec6b44075826a37e46fd82451c1100f604a800900ea11bc17a803d059a038c391800709fe0dcc26981f50d6202b46618d0a815b15c400e813301ea0a945768267104e02b449440f5826a04cc2de80f5054502b600e813502660a945768cb919fe209c6da80ad123107d669880748367007409a8133081a06440f7826701f101d600384ff012a01d42a1840f0d1205be2328be4807b002401e809480eb0b9c386403d800e08e42a1840f0cfe1a1c17a870c8013001c1b98543001202445018d2b007a103c343403d800e13fc1b98009026602440b78d2b09060c24071801d00ea1c8c2f782c7247a08f42b88303023e06cc1528aed04ce00f40d58da4836700041fe883d00bd05be04885f5000e13fc0048091140614f42a186810d0e0bd45588b9c81eb064414040af99861a5203ac0f500ea0024071801d0e46001c27f837311ce23ac42588c304ba11fc1fa80af0122113446281f51a562d0c241802f0612100c2dc81ec815f0074057844d118902be2b8884b11d60fd423f825d1186001c1b981f51a562d0c0578483005e1c6418487fd080616ec47b4127800e0dcc29e85430d4200540cd859109062c2a07ac00901ea024203ac00901c600740938723026a04cc2a0865710e621dc421886900ea21b40df857101ea21c412c82b102de0704556830b0d4e21d40c6888305a621ac369865b03ea49820b7c1e5040607ec103886b1952347c43f40f5826606fc00384ff06e60004161925503760c1456381fb040e047c00a8a2f0a62017c21e899a80eb21dc42183f510d200740938029089a21ac576825b00e9002600483a7012101d66098074801302f4071801d0e46195c07a816f089a0022056c2450159002600e81270266237446588cf10d6212444486d504d600241fa8075118a06cc0df4075826a0ad40f8802900ea357c3798d60836715c44c4858b11be234426182b90cb600ac30c416f81ea038c00e853d0a8604cc2a08aed007a05bc0d98563112a215401580290cb2282447541b38266218c450802b005225a450488f882df038c00e8aed007a03d42d68723026636940d5816f10a22244473802b141224ca0b7c0e3003a2bb409a8db50e46001c22189f902a62dbc0878dd9162a35fa07ac0e3003a1c8c09a8133036607b42b882a515da099c65c803d1b6a36940b781ab094212042dd846b0ff62204439917f048a03d2240c1351b6a1c8c49888eb02a615cc2408904894304d46da8723127623dc0a985731222120617a86ce88d711fc4dc85ba854b04d400e81330322232c467886b109230b446d8b5910021c6c68d41ed826a00740998191037e07b4467886b118a21246168889001200a46b441ed826606fc00e813515da32e401e82671b6a37a40d888e71b4a06c4593839e807b04d4099803c836704d400e81330a7a06442a1833703da06fc3ba802f054a2bb419681b31aba06b447542a5919e333466b41ed826614f42a085430b1e14c42c986a703822b1c04840e381c6001c3bc809b0121038e2bc8779000e026c1b98543012a038c07f8a1f23e9038e003809b0ef215e427f8373090a0c2420380e3063610043918657017a0444087846f01aa274409381350d9a077423582a5124a12440f685130a0e1284240887310e2144443a45798ef2001c04d83730122035c2078a5e83db07b40fc884c81c7330c3bc80070136150c0008373063613fc24283090802101c29e81330a82) (ReplayFast.packedGroup 6 0x1c1b9853d026a00042a1801303ba11e402e830105ca143c23f86b108de00a62058a06802700ac00480010266018c00980bd00ea033c0e088e311562424480884d02460b6c27783eb03e2042c39783e90dde01c4014888d014203fc47f82af04b2322c6428c6f045631920e0c0cf00ea004c05e80010012018c015825f041a070414a80a10c1a248445688e5109e13bc0f383eb18a61cbc37781ab00e10706000806304be083407381c101fe02820e0c91b0332239207fc2c50c19033e03a801300020024031802b000e0dcc2a080cf01de039c23f849709020d4c1d381c101fe097a0e0c373090204cc4808903042223fc56382c5047a09d40448cc30a5e231c61b81c081ff15041b9848106a604d4120820d0b9603fc0f28c8f21fe3aba0f2c153065d03fe4738199125d033e004801300ea02f414a81e504ae330c06784a103e5033e14180010012018c03a813301fe3a8c74b825f019d03fe0f28cc300ea000400480630056083447188ab1212240407f891319660abc27786d504f6268c437420d884e08ac12041f3801200ac47f8921115a2464472892902460b6c27781e70daa314c1f48c8b056e24ac33a85a11259079603a8013017a0004004806300562b341b68209041a07940f9824104be08ac493859f1241097e09a81330549090609a828083e7238c4558909120223fc463891102460b6c2778259055e327c1f4810a83cb04cc74b8427196623fa03ac01300020024031800706e615040ff8075084e0e9c4848353090213f423f81e506da083435d41e58002002403181ff06261fe203ac009076207fc009800100c604cc03a82830422039c1ed8ac7058a183411e8275164201f203ac1d100e903fe01588e303ca07cc61b891080eb0024484890303fe001c1b98541079e0f2403a80c309020d4c83280cf8b96430a03ac00903fe0004031867518662b9a009c009002601d40ff80c1881608342e1407580020024031802b026601d474b842711c606ac6fd407580ea000400480630056030406788e31156242448084ef05b6048c154813502660a2c7458e8918c2042c12081a52399033e09a828b039a3a2a060c903039a04d44ee401380ea004c57380c100020024031802b0a7a150c0998e97084e3a3424888e31156033c0d6890f1d8619cc2c840c180ea004c07f80090056124406088ef03322422060c9d1018222f44c588f71276244409184ef05b6097c15481e714a503062cf88e31156244c48082a903e6048c27782db04be084417f89a311fe1cc4437810b011203044464491929e240c2cf894681ff001c6618d0b15cd004e00380af0012001c015807506e611fc0ff8481092203fc09a81330026064207fc3b104ce03fc1ed84a18c1a0282248c54106e6001c03a847f001207fc2408353005614f42a18491058e164409981d111c624241e7875489230dcc003807508fe00240ff8481076200ac1ed80af0921004e00980a089230c2c18681330a822d5c13380fe89031214204830888ff001c2a184f3181d03fe0e88133120632cc1088f8280eb000400480630056001c29e85430266150423f807501fe2b9c2c982e90cea2ac414c830d06160aec15f84810ff22d5c13380bb07b607446038cb31f5d02ee05d816f11fd12060008063090103fe000806301fe30cc240c1ff005e37ec0438df481ff0dcc40c407588fe002401580070a3613f406182c105320c0c03a84690ca101d657386e706e6150431580ff0002018c61981ff005e01d223fc00706e611fc27e80c315ce0b042c386b088ff0024003837308de04cc2a084050802100c57382e915620a6412e830d06162d5a237c30908d7122405043db91fe248401f88ac876322bc49a803f12010e9e3c7842712110e2e2418d248597073475542c3826a073475642b5826a07346ba42a7839635fa133c26718590a960e68e948503073475a416f826a0f6a094c135000201740ee813303fe175c07a8d7302e635d2071c5430cfe13b434040bb82663b0474f822b1de1013605d8006805700ac09981bf0b1a038c003804d02de28f452d812882df01340158133037e163407180c3000e0dcc29e828107f205ba026c133037e00ac2c68543147e45bc0268686850304d4000800900ba07740158133037e1634071858b000e150c12e8cc3090e195432980150c3a17cc026867e81c7001c24280e284bb007c000805b03fe070411cc8c703eb236c2cf88d282df17c41d8404d800e04cc0df802b0b1a030c026816f18ee0c143668627156200241648c63000207ec02d8777017a080c0f2858b0cae186c2948c3f003e000402d854106a6141c24886c10b3e231c0e0c26701e905be09981bf005616342a1867f0c361a02061c0070a8613cc660404d818600ac09981bf0b1a04a42c5800906e604d400083090a1a01740ee804d155a0c145fe80e90cf62b9a094c133037e00ac2c683730a8608142028aad105e0c22071c00706e6150c200852919820c22061c0070906025a015c133005626241038a41155a31dc161804d8a861a1c0b78006805704cc0df80070a7a150c51c802b09f613f4573402b8a8204cc0df85430a7a163c16581c1062614c4003837300560c24269803989120e8a015c133037e14c42a085430a7a163c16581c1158e080c18981e5060a002451c800101c6016c1b9804d17fa)))) (q (q (ReplayFast.packedGroup 6 0x150c2a08659111e215a056c009000e0004067806b09fa11fc168806300ef0b9423c406b80ea016c009802b0012001c1b9813500020c24093806b0802101400f805d02520774463406b800202b4031805d14d201ac23c807705e6142429e833701f2234c4b989650aee28b419640f98a7a0cdc07c89670b3625b207cc1330eaa03e42638577163e25741d4862081f304cc516896a815b0dcc09a854103ba238c4848907122215dc07c91e706a60ddc24080ac819f01d402d8013005600241b9853d026a00040678309024e102c28b84070806017419b81dd0159033e03a80130056002400380010266147427984fd15aa10444718063019d038e17289a4819f2ea40d581ad1c09030e09a8133118a23ac07a85d712f502b646388e3120e1cac4264075800200240e380ad00c607441b980cf0612030c071800709fa004c2798ad5005614f490b807481c70ed400940cf800200240e380ad00c6074402d80130056147409380cf08061004202801f025207d2067c25f0a7a04d403a833706f20ad40e6835902de2e3c75940ad83a2071c009802b0012001c1b9853d063613ec184812709c60fe419b807480b7004c003805b038e03fc004805b038e0dcc18484e3002600ac09380070a7a02b418d83f9066e074403ac25f00ea06ac47682cf07420ea476640ad815a002402d81c706e60c24271802b019e0d6420080750b3e23bc668802d12c9033e056800900b6071c1b9830909c6004c01581270a820d4c071810b01f215dc06781c703fe00fc20288b48217016c0e880090056004c02d83730612049c05680e3038e138c09a810b080a25942bb81cd1d65042e004805b038e0dcc18484e3000e02b44ac881f02de15744ba84650af9038e2cf88ee815b002402d81c706e60c2427180130056049c0b580070a7a04d42a0810b021a345c1fe840b066e0d4c0ff825f015a23bc0e68c8e815b038c4b280ad10b104360e384e302d60dcc29e88bd11ee259c086831b07fe0cdc0568860821b04d4099854112e600fc12f80e306a60ddc0c8410b838e138c2a083b708061004202897311ee0d4c0ff80cf81c6097a02dc05b0026001c06780ff8a3a13ec27984fd15aa2fac57340cf8056016c471801300120dcc2a08309024e138c0678409080a102c1ff8907122224241a9857701f303e41e783c920c503e609980e31d41033e27188e30266150406783b7080224240ff835301c63a741e18e9a81c7038c0d68edc81c706b453a40cf909a238c0b5853d026a04cc48380ad066e0de40c840ad805a04d40998b1f1c0a38b47258c791c75016e0048373026a00040ee81fd00b6076c172847f061229a403b8cd2809f173c0bd4029805225fc2ee8928809b024c04b8277159900f60598368807314f409983f113e600e442f8a0d133208ac1ce9054807304cc01e40298bc625fa009c007002600e440280ad060609c402780ad06160dcc3588029062604d418181db0026001c4028039019e161c57384fb009a0c22067c0ad062600a4015853d0a8626ba038c5cb073d00a60568313026a0c0c0ed801304e209bc1858039000e159c015800906e614f42a1813319de138c03886b10052033c2c9840707fa187c0ff81291ae6232410688c6819f161c20083f904b901c60568303000e004c138880500e102b60038013100a00e42b3802b00120dcc09a80ad060a0c3412a8469013a116418480cf0d62013a067c3050a7a04d42a181330b7a00a42c98401003a0fe40c8847904b902b60098543015a0a8c1718689000e04cc207809d074502ee278810c815b004c01c8007013a07dc0098301000e0274038c039009f038c0484039800e04d42a18133158e09b43c38533047a189c1638680802704cc0278013158e03fa009c0070056004c0388039009e0dcc29e84fb001204d400085430122025c2448309081e0f1c1fe8593015a1a1c34486b105e615d2056c13505ca15d414c404f80720dcc003801300e213ec0158009009e001423783e307fe138c017807511c622344268907098a051a03ac13503a207346fc404f807201c4003801309f60dcc0158009089a013c235830907fe0ff4107404f943a0dcc18d853d09f604d42a181330b2602bc027826707fe00bc7158e491cf238e405685cb23c5013e1b98309010a12240f64039826a04cc01c804f0321016e09a813303fa33c40c6404f80720dcc003801306361504099804f07fe334a027c4fb06360c242418489003a08243b8804f16ad00e6003801309f60dcc18d8039003e14bc1ff8d088073001c067869502660dcc0038013019e00e4038831b0056002429e80010a8603e407f805b00ea0b141668b030b2e47e413381d1017501d60388007002613ec1b9831b0056002403a40ff80e2004c01583730a7a04d42a185fb03b6164c18086b10a1d03e61b9800700260c6c29e8133019e00e4038833709f600ac00481350a860c14186807503ba17ec2c982670d62038c34780ff00d603e4045810b063e0f044478957005a23aa085c8cf118a235442488d111be00b468340ff89f60c2422a83d6807313ec1ff8309090600e2067c071000e004c27d8373063600ac004813506060c4c1858cc303b61e9403ac53d06e600042a1805b07ba0ff40d9859304ce03fc35880bb03a22c0a038c009000e004c27d837307f211ba009c02b0012) (q (ReplayFast.packedGroup 6 0x25d4139807a872b01042e684c5099233e467e91070b6a0e540fec39903f9132619f85b4898f04d463e8fcc898b01bc020800705420dcc1978f29200a251c44e84b108b649a2261c007181912860208007054204cc782889d1f01083e175847881e328c41844041800e39440038041201e01be29e89f28083130c1c98133000e3e2425081351f9e010420d832b236a1e143c582270df61cfc01a839701e21da46e44041800e3cdc51881351f9e04cc7c483730002105420b8d2b041e01bc04d80b300ba37240208ec88987001c79b82a106e6130c20b869d0961130e00384a10836130c1ce90248987251419580c51689128609981ab1f11126e1b29123066112461d081b102761cf434886fd21ee49720fdc62916f218c20dec1fb03b60c040de4481972e446c85f447f859a136223dc46315fd11be0e881cd1d5d11a6205805e84f30b1c329830b04f21e62163ca97058e17e222bc45705160a4480d44579e560a347a842c7858e1aba22ac483156d11262a68bb5099a168a208c1ad14ad0fae1bc830887b71ad480743d7851a2b3a1d5c3ab06f21cca1e8c72701ed0f1e2a889f2878315244f943b7886a005200bc309002e310a1dac53508ca350216bcaf524cd09063d38240828311840a089a884b3072c888863d17be1d1c16b90f7072209641c641478ab210540a3841885ff0ea417f43b187522bcc19343a783622c221c1cb11065f0a441468f28865b2d1419341ed835607b217fd1350d910bce0c0818305450b860d5873f14650b467e083311b750b3e2e686b50af502fe0118e4b004602fc29c853b19da388a165c79322950ade20d8262817f350c05f428182e6055e0e59114824f049c6349144817f008c1408e4d02ae02fc0118e4e817f0aa41908023017e18d4722835f0ebe1f842b5816b02f210b46b042af82f20d942fb914482af09f405f80231c62008c154828102e63934722835f02ae1cdc3c1813d065217842fb8a5c82af42a40ab87d7218e0d7c1a2859f0ad10aa615480231c850aa601185491c9500860598cd300420824023818f060609d46408090854b106c8e142998642114c4d6429588862d2a140c5470046392a13bc3cf17a21d3212bc2571cfa392412fc245051a18f212bce4917aa39b41e2865703961d1c12b870521ee01141c6839101960b5c12cc4b70841095e0e590ca82b707340ad40bf80463922033c5390e7a1d5c58e40418356019c1cb81cb0e6e1cf489486fd017e0102120c78b248108b6244847a841f101423d420d918e000a0fec4e7067e11c422441f7804a018a0facefb20e60f1484341f38b9a1f620f8c6350b8e126a0f7d1f3008507b60f681ef15c6178c57841ef8bc2177c57241ed95822afc2ee8abc83d3172c2e7907483cf06b450741e58792283a0e0c17515ed06ce0e882ca835f08ac09341a786ca05d43eb83d082ff132c28c84b082df094c0544147899226744e1412782f204f2086c5c71041042e0f183a681ff0ff40f740f9879227f207accbf1995038e2b68bbc8053106c01440c385721a0a05dc2e1017502b62e78ad280f712346874075891a3452037c4f5188101ae16087c480b7122c268403b8a0a2f92015c56d0bcd004e2e6817e801b06b439e8757027604fc0cf819d04c207a4115822d05aa1dca004c4870611001e003803b08ae00ec295851b07ae004c003803b090e14f4015851b024e121429585f109120dcc2a0835300d601bc004852f03a2238c489886f120a00344634009800e0024015803b0026146c09384870a7a120c2ff85f90d16016c09a813304ea2f6a037c0070076002401580130a36049c243853d090617fc2fc868b0d4a016c0358037214217f4235406b800e0024015803b0026146c09384870a7a120c2ff85f90d16016c242852b0912089c29e85f108860dcc035852f04ea0da2035c54106a604d40008133032201ac03181c708222744133806f1bd23fd46268fae80df04d409981910a820d4c03788c511d623c43108b4d06462aea037c1330a820d4c09a81ad1f3636947bc8f8f035e069c1b088b312b221dc03784ef134501ae09a813303220e0c06182671dde06b474f405b890a15041a9851b0a7a14ac2f88489026a0004099805d003a064430f805b03fe030c6c081ad1ae5016e09a8133090a121c0c882270a3614f429585f10822099c03d403b802600ac004853d0266150402d80ad00ea01ac07a819b01c6102c28b840706a60cdc07f875501f200ec5168b3b065a0f14469403b92ca22d401d885681f306c407c40ff915223bc01d884a81f304cc3aa8b1f16760f144b240e3802600ac07a819b00d601d4056803700120dcc184847f01c617140ff40e3826a038a07ac06b0026001c1b9840308f60c2427e8ad50b7d01ae03a80ad006e001c1b9813500d60c2427e824a80d701d428e806a80eb02b401b807500b6004c015800706e604d418d84fb0612049c1ff83fd07f2007c0ee88c711c6241c488884d0aee00b419640ad80ea016c009802b000e0dcc056831b09f60c2409380cf87fa0ffc00f8135019e07744638911120a158407a40cf8a7a0fe419b83fd07fe007c1b983d5019e2314475888f1095033e00f81330eaa03e406788db119e21244688cd706ca00b430a40cf8a7a0cdc1968a2d019d03e629e8337003e09a4067872b0aee2182067c53d066e) (ReplayFast.packedGroup 6 0x17c01f800100da08043928c3700b901b602f806d08f20c14181803f04e600b416f8041000e04d4099828b051a30340c78f6302e6337a03dc1ab02b501b601f8273005a017c16f8041000e01b466f828b051a30340b98f6280bf00fc000805f00f6018c05d827315cd01ee1dd80c1005a00fc02080070486115c03d87ed082e110c24183490712431c04f8c11043e167416e8940843f00b416f83490f2a0104522821f0a6d030601680070182090c22b83bb00be00fc020807b0fda105c221848306920e24863809f12760b7610f8a12848700fc003837307aa113c3f640c180be00fc000806312e602ec13986ba80bf090c000803f0182017a121c373007e0ddc1f483090486114c16e4243807e0ddc1f48243084e0dcc18480b7000e150442080a700f20c4c50e4427807e0dcc1bb83e900e90b7e016804105160b7a16ec37305b90fa601f8001017619f40314243807e090c08e8243198600fc1bb837302660c242468487092a0e56053864900f10dde00083fd08d1090e01f80070002018c12183890fd9090e243850a8177047401f402d807e00b412180bb037a02a205dc377000e0e5436382430542251c01f811b12aa02ec60f4395807e04740168243072a02a21bbc243005a00fc000854106ee0e5431885050d8a11e40314395807e0df608e81bc86ef001c1508243128e00b401f854104e6255431881bd05da02ec00382a1007e090c1bb8273800e00043658a6b0d3109ae2e890c28487001c01687ec841f04d48b641bd8002083c031402d88be001c150826b12060dcc535895508a60c240168947037a102c13941bd800e0a84016894704d6240c5358955007e000402e811b017720f4139402d86e6114c1848007054209ac4818a6b12aa00fc01b800107fe0ff41fc824310a6253c62e802d16561c241f480ba805b251429e81350a8604cc0168a39037a23a2135c03f006e001c1508001038e0df426f809f12aa31741c4846d0912121c63d895104d602ec4f0872c86fb071c01f800705420df443a848901360e261b9800100c6138c27d830886fb001c01f837301560284653811b1792114c1848007054225540e38c1f0b3a251c1fe894e86470c8c4a4434388b2095201fc03f00f642dc0f142df8082001c09a8bc2807f0b7c1be803f000e0d0c1ca8041051a303434e808d087224841158f6c86fb00fc003837d08ae0104145828d1d260f147ad437d8686150440d43438082021c1a18007007e01042a0828d1d263d6c1e290f508ad0d0e1b9800709620b7c4b8803f008204d420b841906863a4c79381cb03ba24221a1c007000219a4331897912ee137c3d686b30422248216fc03f05160102091c1230b42016a01fcc8906fa001c1ca834305be0004150842718ba251c0208903007e2a621bec0070542109c4a3839506e604cc2a0894d083212241be84fd09be0c2464489030d8e1b2c30e8303060a111c1c48945080610142008b5704b9111e09a846e86fb04d40ee837c884f111c1ca809b08310e5600382a1084e32241ca8376888f001c1b984f90961109e00387d3084b028c26f80a0872b0104003813505160a347ad8f27191a3a4a1bec00705420dde60f89468687001c1b98a10867f04d4099801d0322099c30f8dc084e7166c4a741db835a06ac7254123930e0cfc4b1407588a60c22037c90712160c8c482405b9212243419f89048083010400382a100b601bc03a807b0fda048c44e8f2a8247105c241800706e604d44d483d513a6109c0ee8917121e19a4481407b800e0dcc27a84b080eb01bc00383732022116c25881da80df016c1dd800706e614f43f6844309f60c6c25884170836120c18483f907fe0cdc037900506860d846698dbe80df016c1b980070fda0c6c29e84fb0962105c241830907f20cdc1fe83ff0836110c1dd8041054209cc1a4878d0f22438486087a3104a3ca41c8838d19224344091839d10a6253c89f861480b7131402080070542150403784a1082e01d40ed827300f6251c4a6849d07123cac4a2845b00b60d4a139c041000e0a8409a889d1e2d01ee20c84170906106c020800706e604d4099854108ae01ec22d835302e60c241ac83770b6a064433588d883b742dc808407580de131420c8443082e106c03a812312e20f0c02082911e59048e020866b0a6e2db43ca834907120344796407580de105c20d84c5000e0a844a3894d024601d402090bd16da43041c48a4b1e59048e00382a1129a105c20d84190886010400085c90cca197c4aa89531822137c27e84d318ba24bc1f182db23860d74091837f2041048e09184e1078a126424e8c9713ad01d602081351f8a127478b406f80de010400382a106e6125c25884f709f213cc28e851b08b61a7403a8f2d20220a444a3894b067e0df44a14075883613742628041000e0a8403a8987129625bc45d86d10cce0b6422b865d02460f141de898503b617b44c18b6d0b6a0e6423e870e80f701041488f2e80eb010420d84dd0a3a13140378007054200042a0807b0c0a18a46618075084a09cc26386d3072a31744a18123067e11c422387b5137e43b2263c0070542254c4b0833f08ad0e56020800708ae19842644273928e25e432e897683b7001c1b9813500021ab4180830d03b6018c085407b8836010400382a1098e0e544a389790cba18443048977126a))) (q (ReplayFast.packedGroup 6 0x28a03fc01f005a01fc93581f680db00b4036800101de0dcc08980f080db00b401e80fd000e035414d82e3014100f6016800706e60244036830900ea03042598119007901d60168001181101b60498091026a04cc1c5843d00da1e1c351406d8a82146c003862910120bbc365402f80da00bc03a80070d9501d628284f7010900be01780a509fe0dcc03a402f805e0294016837302261a8c184402f814a01b4017802d000e0dcc04f830b01761ab4089842b0611027e09a854104aa027c31440bb800e0dcc29e830b04da17fc35640a580da0294017802d000e0dcc29e81350002039c16686ad019e0c2405d84d30bfe0374136834281bb11ac05dc5410175033e0368085005e150427980bb8c52083c05440a5800e3092042c02d000e000407480ef059a0a6a036c02d06e6000403680a5010a0c2405184f301de0b8c65340af803e1b9a042c0a500da0c1401780af010a0204099813506060c1400e818d003e028417585c304b902160368303014a0c1400f800100ba0da404240af890a028a052c111005901b6016811106e6001c18086ad005e0dcc6398305005a14f400080510bfe022c07380e909e60b8c0544051805a000404480e701d214cc052402f805e17b41b98051092a1a74184406b87860d8a028c02f0bda04cc2f78094809b06f4050403d89e6028a017c1330bde00b4003837300021ab416682c101ce03b427c8c950611007e026803d00a2007c099851f00a203ec026803d003e0dcc0178bf90a1a017a017c06b0a1a00ba035c05101f6013401e801f06e6017e35f8308805f0144026803d003e330c1dd802d000e04d41fe83f907fe0074017803f063e282c71d80ff019e461c05180a1060a188c5f3405180d60dcc02884fb003e121c18483f907fa14f42a182c9059a164c02f406b80a2007c0358439015d01ae026803d06e6014427d801f090e0c241fc83fd026602542f78a410a1a017e01f804d007a0ffc00e81350266113430f80ff1b6e369c0b98de880a3013401e802d136615041aa81e2809b007c1b9831b00a2337201ec01f092a00b400383730a7a00042a180dd09f6026c18483fd07f200f4073804d0a1a164c160815a809b000406e809b005a00f407480e706e6007c24a84fb06120fe41ff83fd19862fe4035802f007e0c7c059840f005a02f40998097009a03042e98305032e149201ec02d01fa001c01e8475003e022406e853d01161804057403d803e0dcc24a80dd09f60c241fc83fd013614f42a181330b2602ec51c81bb0166138c182820304fe27a402f81cd00790146028806d057e03ea06ec0b30a820d5406e841481f700b400080fa81bb007c24a802d06e6000404580dd061203ee08984f501d1037620d801f0776001c1b9853d026614741fe83f907fe10ec05d81bf005e037401f85ed0d5503766b58e5915de3992067c101021e1b7470240bb87f20ff400f80070a7a150c28685ed185d01b601680070226014405482e30535017e29e833900022414106806f0c4100f60038501026a29fc0e886771ae900a6014806d1245007e00f8453003e146c29580bb005a15041aa803d13660f7a01ec0b7003f02ec1dd802d000e0dcc29e854100be0404088810f02260c241fe83f907fe0cdc067809b01320d54365862f0272007c13d853d0a8202ec1b9802d00be044c18483fd0776040408783ff019e0fe419b809b06aa02643178111000e1b2c09c803d003f04d40998267003e3ecc7fc905120da37b40b884ac819f001c09a801d067e1134133861f1b6a37bc6bf82a7051a2d8a02fc0bb005a0dcc00080cf006e014407380ef06120c5c1fe83ff00be02d407d40cf817600b41b98001019e014407380ef06120c5c1fe83ff007a03ec07e80dc81f7007c133853d066e00b400080ef000e028c19f861f1bde373c1468943128a103c19140dd81760dcc06780510612000401680e70a7a0ff401e826701de0c5c00381330112022c2ff86ad0a1a290401f908f1cee07b47d7403d817600f422640cf8176001c1b981350266033c27d830907fa0fe41ff80fb014203740c7811d860a0c3414d40dd8a7a00b40038267003e047415f808901ba022c14d89a70bfe0ba408f411d800e047415e815b955a0c1414d411d8a7a04d42a18133005e164c6b48e391c5639dc0b8826881f7001c04e82e3003a0a6c22682bf057a099c30f802f1ad1033e0038541015221041d240bb805a0dcc2a0831b07f602ec29083090c52044c1328050817700b41b9831b0926028c08883f3000e04d42a080bb04da210412a40c1800e0aec14d40bb8926182a036c02912fe177c4be405f87fe207a028c02d000213d428180ee808328b401c88e4807f150c29e859307e230a201bc007151100b602f803f00da01641dd81c705be00b40038373006e0d6418d80a9014608fc2498b9507aa115a01bc03f00be01b402883bb0182071c16f802d000e31b422b8037088619b40b58171003e02ea01bc041007e017c0368059000e2e940e3803706e614f42a185410152028c385862905d6125441e830907f203ec3678593019d01060168007007e01b4636845700be014402c83bb038e0b7c27d80a901f6007c05d849b008101b601f811d06fa01b208ec06d007e047422f80a88183130c0164041805a0104003828b051a3d8a05dc02d0082001c1458c0080db) (q (ReplayFast.packedGroup 6 0x17447ad8a251eaa450c5b840759e5a3d642e780750886016c7a38a8d1ea501b6232806d1e763c2c11f8f2d00ee3d5c1158f530b963d6431a807f0a72018420d8c2680ff016c7a384431e163cb47ab822b024e364c02f8a91086e02cc1d14079886e0fb203bc06d00eb2a9c79d406d9e163cb4221805b1e8e0c847a9835f08ca3d640368f570456114c0938d93137a01be90e8a21027901b67a9844300b63d1c22f80631b2601b411384390f7101b6796802300b63d1c7a98f591e5a173c1af806d1eaa010420d89f680832ed420b8015008101b63378e1480c70d7c1578a29024e470c3198f55044e106c2a385fe80bf110c78e8f5300c63cb40368f3b00de3c2c03a8f5700be016c7a38b0110221e5421b812d068d01d60368f3b08863c747a980631e5a01bc78585510e9101be02d8f4702e618b41ac843700460ce2036c0631ea6016c7a38f1d08860d7c5fa862d1e1605ac5b48f570596017a031cf1d1e5a091402fc4651eb1017629c89f280b7016c23d8f3a80b70c8402d805d0ab2118c2c183d918aa1f8c245841480bb016c7a98f1d08c6017c2aa8f5916963d5c796804900b9017e7a98b4b1eae0d541ac805f1eb214d44da89a880bf3cb430282450972017601f8d9280b73d4c7858f2d009a15642aa8f1d08c63d645a58f570456041a028c26316e60cc2026c46313a9010626684b0807f350c2318c55235e267c1768255007b08cc37c4039a3ba0f0c5af403780463c12017c39b028100b61bd83ea80531744782401f8002265a00ec5cf1e09002678389cd1c21001e0018001803e0024014802d08160d2c0008407003a15041a9813503ba001c30f802f12120494463402f83a20ad2003c01f005a0024014840b069615042038353026a0774085800700020074105918704de09d401b86e7169e084467a89468053007c0038ae70052000400f813503ba02c40264029800e007c01681350696092a003c0090a3a001c36582f50002001c212400181660002005c0c9079e0f2483040018052002c01784650012100c01c840b080e0274000801f00ba001c09a81dd13a607fc00f854106a604d40ee810b0a7a0cdc373803d121201bc64782451da900f62a0801f06a600f201cc40f00ed00be09a802f03ba002c00f800708ca274c573402f8052002428e801f005a001c1b9853d0002150c09987f1069629a41398479013e101418080e7066e28e40df86af0112022c01f8601127200e4020891d124624ac68388e4801700a40058009080e10240008a69089a007c09a81dd0252007c11c400b805202a4017801f0a820d5c004853d026a000409983bf0816100c68e805d066e2dfc0ff8051118e213402d8905001635ea028c01f0a820d5c01ec1350366111c16182b507860d844ac402f805202a4004801f0a3a001c09a81bd03ba00bc12886cb15cd00be09a801f037a0774004851d000e1c7c57340298012007c0168007026a043c04c8111013600a41df802f0b52092a017c0090a3a001c2a08ba28053150404d802d02220264004851d000e2e8c0168111021e04d40ec801f0a82026c1ab80990012001c2d48029005e3adc75c8ead0d6a2b9c4bc8407024500be016810f0132026c09a811103b2001c2d4802e805300a4017c01f0a820d5c0048ae70dce074420389171212243402d83c90c22419a014c01f0a820d5c0048ae70dce101c08582451dc2073402d400980be15040148009005e00b41b9853d0002018c01e80510612021403a80ef011213dc30081fa80a302dc004403d80120dcc639803d00c600a402f85eb0012021405480510622025a031c05f00120dcc247806d0611017e0148009005a0dcc02f848f0612044c0548271074a022c03a405f882a00a6004802f005a001c1b9853d026a00040998489061213fc27984fd01de03a401b803d134e0224014805f00f218040318d1d0b86047a03cc3730012122418484f309fe01de01680010771018e1b9800909120c2427984ff005a0004077803d006e03a418885e880bf0dcc00484890612017c27984ff005a0004077803d010100a61b9800909120c2427984ff000e00b400080ef134e00f402f801f0052020c0ff402986e60024244830900be13cc27f8007005a000407789a709fa119c0858063006e03a4044803d062200bc29e8135011602bc3008d0d00523ad41228efc80c70dcc004848919c5017e004801f005a001c1b9800100be122418484ff09e607dc4d380ee80bf002400f802d06e6000403b805f092a0c2408b80ef03ee13dc385801f0a8206f4318405f80ee002400f802d06e6150402f862917de043c1a584f7061202e403f405f803e00b4000807900be0454031405f80f20bac02f40798012017c1388079041d027e01e801f05ca1c9423c407780ee007c2a08009005a001c1b9810f0fe21c2c4d3862909ee31ca03bc00906e6125403b830880bf2bec016403d800e0472004c009007a0dcc02f8309090e1234051802d01aa024a02fc009007a330c036805e80ef007c016811700ee07da02fc3a5194d00260168001001203bc1b98645001200f4243848d005a00040778cc302660e52004c03d005a0dcc00480d709f2017a004c373007a028c2798008810b044c016406d895600b201ec02f005a14f4099803d00da035c04285f9012a2a541d14085805a00f403680d70bb6) (ReplayFast.packedGroup 6 0x67a03ac5d11e6501be00e806f009a016c05d8075006e02c203ad0bd218200dc03a40bb9ec601a47a440b19ea217447954083887214d203acf5101de3caa037c05b1e2a01340348f088003000462f405180024672024c0010a890076001805b003a0134024809f00b6000c00e804d0092014469f806e80a3016c024801f00b6035c0b9805106be0f0c3af822f160901467a68f2b1a660352024c0010a8a15b40248f3f1e7204a479e404980920e6c0288173035a1ce2028c0cf1e9101267ae8f4b006f0f0c0e6822f138d00b60e68050803b3c1c786801d1e1e0e6c01789ed1e110076000856d006e1512006c39b001a1e2487b90d1064e17541c7841d083e0f9c270849e8007000c7928f1f1e06012402d80751e4e173423d8f1b003a362c0588f230c6a3c5c11581c502861a3420d8f21060e47641c983ad220e00b424b845f082500767928083003a3c8a041cf251e3e3c9c0f9873f035e3c5a03acf2501d202ea00ecf270326041c9014003803a000c7b78f131e6a17440ac8f608043020c09c400381ce0074024813508f605040788a132152000c0898a270fb21d8c7978f5f04560a341124003800208fc1228f2f1e6636340b9859500ea000c2f48359004105060788141048a284c79781a71e5505060788096827317a48d7802189fe008209ac01d01620122099c17515d1039e00e8f1500923c34782824501623c4461d81f0816310d490185a30892284200ec049003a02c47b081331ed63cd409780e700f23662099c1730a9a007c7b385af039a06b45cb8b9b0ea60e4c3eb87cb066d04b620d814281630074024805b025a03a404d80b0825b2a9c02441298b5e0f0c0e6815c824f05cc09140e78fb21cfc0b880e70279048e0e68a8721562e5a05cc497088643ca00ec04900b63c4c00e80b901d300042a49164817305ec787404981d2012402d804d1e723c647a180b91e8904761978bc481d3012402d80e91ede3c4c08e81231e9d04960ac8f34824701a4792411f8ba23cd2034c1cd078601a408f86670cd616ac4ec8390823f0f0c0e68ce5034219943de4069839a430c87f866900d104767b78f251ec2046679a85d10fb21cfc889822b08c62d2c7b541179692383208ac22718a1044e55a8f62821f1f5c7978f2b02e60fba085c39d0e2903a602480e881fb029407e40e980b603a4793810b1e3617341e183631c19042e79385cd01f9041e221835917a503fe50987ef0d6a07341cf834d0b4903f629b90f721ea118c1dd835507220d6424b85b50836344a07dd21b235503c62e385cd1ed903be0e68a7881d3016c02680e9014a288a074c2451e563cdc05cc1cd07862c32052c5cf174d01260528f1900923c1c79e81731e8608fc05c80ef1e8102e67838f3d047e007c79f81ad139d0296024805b014a3c4c7b08f2502e608fc05c8f67003e3dac4ef80e784563cd2052c04900b603a407380a481db008c78b40a581d208fc05280ed1e421f7479140ed813603b2052c23f014a3c8c78f85c70a6e043487b84430832105424b841b072227dc2da83bb17663c6a052c56d047e029451185c71ebe3d341af8ab50ebe1d1a077c5c715d1029600080a481cf016c00f80bb009a039a076ca13215205ec55a8f5c81d308fc7818f0d01d23c4408690fd08861e8c20c829f1c1503a600f8f0f073616bc0e68aab173503762e78f1680df008c798404980b601340248f4f1e263c947a18f6102e63cd40378f670736272c56f87150e821e2c55a873f042a444a037c35f003e3dac3af822b0e7a444a024c04d00b601247818f1b1e323c7c1af8f170b9e272c790801f1e4618d4115806f1aa605ac2168d8a819305ac8c0404980923cf40648f068093016c02480dd01cf02c42e78f2f1e563cc40b9835f046103762b6801f0136284c3ec87cf218e1cfc87080d50002151452e80d780463cba06acf491e9a27ec79540499e1a3c241af80491e1e0e6c2cc4049803e3c44782824500920b2c5248d8881333ca42e78098819f06b465140c99e52173c060c17318b2384205dcf21009e3c5a05cc1ad223e0902058c17b1eba056479840af9e1e013c78240a59a86151204fc0231e51026e2e785c71e6502660bd8f3e812f05c4574408b8aae29c2044c54d0166110419d8759012a0b1426b4085879e074c336408399a6020c8c0408199a646040408083841209bc0c740818002000c8d785e908ce0082008c16b002101fe00085570a6a094c13e84190c62151427b8679100d01de0c2842c80bf445c92b405b9ea6017c20a841b1e5a016c7a38b4b086e3d5c79d85cb13ed01d605991af086e0e1a023c001133e02cc00191af05da006c12a804706262c82031c4f9133d017e232806300be0f1c79d405f80ea3d5c7ac805f0886016c7a382cb1ea5018e23280631e763cb4036c02313e5018e7ac8f5300be110c02d8f4700c60b2c7ab406380c605ac03b40639eb2110c7858f5300c6364c02d8f47087201b456440779eb2110c7858f5300c6364c02d829880db089c3dc406380b63d1c157863500c63d5a02fc05f047e3cb40368077030a1b640b181670346071c2ab8f590b9e42c203bcf2d0886016c7a38d9300ee3d5c2e58d2d1ea501de02d8f471b2601b4221807508a23d4c8a2878d0f8e01dc79d843516b61cec17d407780b63d1c02f855700da08fc7968443151a))))) (q (q (q (ReplayFast.packedGroup 6 0x33489940d18ea61e84068913e81fb074c1e290c721521fbc3df82f9222103ee5c4901c81a303441c840ef804e001a03dc24500f5039e0e5849a81c70f3c13b89e50db903062218101133d02ee12b8e7a8163021c75d40af879e074c55940a5835a455204cc41b20520054813407583962e5a02fc173082101762328ee0805306ac53940038006002402e855700be00a479385d11e2d00a6004805f00ea000c02e85550162016c01480bb006e2a9c7a285d11e51017e02d800300ba15542ab80bb0a72017c78d80d301f9017e001853900b602ec02e805f0aaa02640ac80e280bf016c001805d0aaa02ec29c80ee80bb02ec00480030a72016c02e80a5015e017c7a780d3032d017e02d8003001202ec02e805f015e029429c855b13e61f544078f451e720f0c09686b51b1e10b4059815f014e43fc221849716620dfc7a0405f815e029402f40af814a156408b819280bf034c06a405d8176039c00480030a7201744f980a5024a02940b980af00be3ca2057c0a502b202ba02ec00300ba0302052cbad014a17447b740c18012039c05d80fb014a02ec073805b01820cf40a040fb82323dba073c0091e2a3c4c2e6805b0176000c29c80e701df3c24069811e81cf002478a8003187615647818f130b9a016c05d853f0a7207342bd8f0f0b9a14dc07f90f7072630f205dc0030a7204a478680091ec6000c02d80e70aae155405d8f1e81cf3d842e680e71e3e15647a483c306c6385a073c151020e156a071c0371e5502be79a810f142502660ac815c8013000c29c805b015e04d40ad80ef01ce00242ab80fc801304d429c8009008203ec2e787491e85002602e81a71e8602641e190ff092e106422f80e31e8208ac00441a78a7205764f98f2881cf05cc07384731c1d039e073853f0a72172c4f98f4107860734502812702ba068c79f85ad1055065e4f98f4281f714e43a48f2881df016c00180af026a14e4077805b000602bc09a815b01f6064e29c855901f903ee29c80fb0aaa03ba07dc193008203ec2e78f43076e049c7b340fb8082174c794812701f5064e29c80ef216e118c24b84a3082a43fc1dd83510916005c1b880c082b714e40944135826a056c0c7c35f031b0f0c017415b826a056c2ab85551e3628140d58e1282b704d40ad818f01ba15640c6418f9692045c2ac8e1282b7056c0a0418d9e56173c7a7415b940a06ac70785cf1c3905060b98c591c2604e685b8463092e105487f841b07762ecc2da41359e5e041c7a481351ec2155c78f83c308ca10645268223092e339209ac5cf1692385a083cf2f0aaa15647b08f1f0b9e041c1cf412d86ca20d2094c9f31e79034e1af853713ee1e5420d841508860d02057c00300b63c3478280d31e1202bc78985571e0604a42e580f11e2104a61e190bd142620d45c990a90b4d02be78280af0b9e14dc3ca83c321fe125c20c84170886117c8a283411b120d7c78383ab08a9047e4f98f0681a73c142aa85591e26034c781411d88362fda089c429002d03f64f98f188173480c05c85a281f73ccc1db8f3081e30dfc05c8b4a81df27cc79c40ed848a0962074c5cf048a2dda06ec0dd1e4903565a48e12816f0b6c210409b86c200ba044c439002901fe21b841501724542037c54d03261104044833b08020e1429180b714be10fa006c22b0259000e0068003154e10dc10e4041813604bc79a400d801a007c001402f97e60d1420d8791082e1e8c8e2402980523c5200fc46500fd00763748240801b007c0068f431ec20074017811f1edd00be02d8f4f162e0e7470e401d80b63c4c001802f00063dbc7898f350ba203a41158f6b0a8e10e41bf8b4b00de2ed2006c01f008200347838f451e7e173407787d8801b016c00f8041003a03f405280d5014a003407689cb162e0e7470c40d59e9203547ae401d9e1a3c3c78a85cd0a6e1e2400e8f091636382a020c01f0006016c07880fb1e8a173479487d90dd21cfc19781a1038e05940b5813d045601047a040fb80b6007c07880fd00b602943ec86e902260474020853721ee03ec20d8417082a125c22181290c6a0c92094d0a31e99010621c8547082a117c020411d9692387a089cf2f1ec60a340cf81078356385a07ec05b003e03f207dcb4913ee384a078cf071e1a3c540268f0906be173441a401f8006016c00f8f131e863d8479a80f11ece0e6c0268f4f0e2a1e2453140f18ada008c024409f8946486200fc01f0006016c0578099009a027c6978a62813f3d747a58f3106be0f0c2e785b524be43fa00fc56d0092027c02d801f013615b40248b490046383a077c6e9023903b67958f4b08ae2dec1cd81ad1e9a490c5ae400d996e32ec7b480a5001a2eec9218f6c81d30a34074823f044a1d6c3ae910b218204f44118a7881d3059c342816b038e04f488d8a7880df133440e402f9e862e347b3401d8b9a03ea001c06f003a000c0778f191e4e013478d805b07863c5c2e88b34800700747818003005e03a479081ad0b0a3c8c78b822b0b962eda017c01d1e0603bc0018f1900b600bc790856d01da0122017c39b005e3c5c78d89cb0e2a033e067878a81df007478f40e7942642a452c40d78e6a06ba00ec01d00df2684001401d803a01bc7a281cd070609ac79440d59692272c70b407581aa01d47b640d58b92172c79b40cf835a1cfc374813f0432) (ReplayFast.packedGroup 6 0x1d1c3ab86e2811b046405a808d029a32740a7409781ba2ca40e986470c7e1e8408090a921c6449a009c4631696080c09c400981ba004c00d80091d2e004c040c0870175002606e801308c6493408380088063173c2e88f008027474c06e8151006214e42aa820300261f3c3e380971d8e3b047648e971d8a18d40b983250ad6110c1ac8415010227cc20d8d770ffe3aea04bc0310026155410180dd012e03847c380c71f11038614080dc812f40ac063902c802700c42aa820301ba06cc00987d9012e3a947518ea7048a18da04bd12f0e7e03740b9813d0456495c77e40139de63a7c77a82450026025c2218d7f010e1064003800301c2045a063c3c9018d08262e885cb1dfd080e05681ba8403074432041ff83fe3ff42e68ffe83ff17242e3900083fb3f742e68fda81bb06f406e41fb8b9a403a0fcc28d1645037606e81f913c63f320fcc0dd08c611ec85b8415092e106c0fd85c716963f2a06ec9e3010e07e423190b7249a125c74580dd170907e64f181fd03f23aa20fec0230326118c85b8415092e106c4f981fb8f9e43fc87083bb06a20d641948b851d5507e65d781b3836642da0fbc22b028507b65a48dfa83b3173c2e58efc838b173c2e5909483831f8c28d83dc837b1564018d0f508c628ec1ee850308f600c20ddc1bb0b92171c81b41bba066173481a41b3892e2e120d7c5cf0b963ff20d3c5d10b963ffa0d0cfc1061e36b20cdc5cf175d065e14687648327173c2e89000832307e44014031947600c20c6c539058d058621a8448803704dc00d415f8a9e2ae20aec49d05222e1a0adcacf1f29048e231814682270a341d7409f87922b3a037c4a5086100861e48c208037006c028802b004100de043804c8057021c001402180360134015802109b60cf405e80371c8e390c03789f3086e393415485350fba393a01bc0371c8d00860158e4900360084026c051000500860d5901d00360cf405e8021200e01bc4f980790a92370481381710921008619e815106420e744ff8dc102b248d4010402b803600ac0b98a050356027c51880171c8a0f4c231860306a22d2c72783590b2a3932025d0b70946118c56d8112805700ac8098d43216e125c4f98e490096401a015d01d005640444f19022805718140b98a05024649940d185c721aa0a0c808901f204200ac0264159816626b48c08523090a122c4d98d2a828305cc62c413583560e748da412998ea2a1a093ca130fee430a092c08720090436062803481e72c943ca8afc81cb022480a40858cfe20dc34340758b964222038c0f30de1012e0d58c2321f24462014cad918b2356a00dc02900da006a014c075010a000c00d802900e2021400180e50b9e012c3d78e08809706ac111821b0095039629b879523be493203ac02900ea3b2c04280bba45e000a03ac0850006006c0148071245e01d202fc7d90a6e1bfc39f878921ee017a03acdff03560e7490f8d31083601d476f40b786b216dc04a40719c0206ac69880711dd101d611591b48053006c042800300ea00a40e580b7249a118c23280bb1cc500a60e58029165a1d4c3ab875121521bf43c490f722162f5402f87af20a101d60e580751cda02de0b9861680eb00a40d5924d1a62119483e907f04561d0c5ea4065a302084c8d7405f83560e74611813f006a0cac19384b5045608a407b84770e4e108a00dc0e500363b0c0938ec08037039404280030036019402f80b7249a118c80a406580be407a00dc0e5203a409c0e58075035a1d44885813b072e05ac6e080b30036392403283e081cb021400180e51d82487c20d924d095e110c0b98a05039a069408684611d7a1e3c336410d888631bc63586571d8e03fc76285c7021a050c29690b481fb15b40cd882b072616b44f840e5824a021400180fd03a603943a28b93218215b40d08283095e0f2458740fda49a12bc232902b01fe40a407e84632025049675f901d0052391a05bc3c50cae49340e584430f7e2dd48778a450f2212dc38180b7008903fe517883715a902c62d68a80810b021405880ff14aa04540438ebb1d8210dc4f984150a6a15342218ec71d8a18d4157411586c2063207fc09f1462005c058808502a203fc0438d771d8200841bc80371d7503fe0428a5481f715241d58c7f02260182058c08501f6291c4f18d4308c627cc20a8b4b083602c40438ec51d82181c76340fb810a054407d8d7d1af6064456c8d7f013e305c60c8a3113c6350c85b8463002e36144f98497082a2d2c1f18d790836360c32685c70c6a2db44e28aa103fa43fa07dc085017a0464523408581f603fc092811502e2021208ac0fb01fe0494043901d0396045424090050782407a08ac36102e2072c57b8c4d022a1d1a092c0871b7e37040928dbb021f10dc8a88415092e058207ec0fd0fa103fe04380fb021e05c407f9011203a07046a184630e8e27cc20a8789056e4012087c10f010e32d407f410f810e36fa07fc1d307922bdc3a3870521ee01140668646810b2bdc0428747088643dc20c84970c8d03ee043810f01fe03ea092c173078a0d7c117829d0f9903ee08780fb203a1d1c53987950f1206b480f852714ba401208fc39d14d9043e08780bd023342dc23180b3022e12a4615411788c6267a087d0110fbe0342083c3c901a103fe1e280d08043008400340d18396034489480450196)) (q (ReplayFast.packedGroup 6 0xe7458b404381761fd2020c42b143500e606680cb0ec9004e02180e300820f0c009808d00f200e474b8e95015e073423287f5249a125c51b800280730f0c01c800301ce03447b840af9d2e3a9474a80870272045a03cc04300f21ebc00f4079802601040718043011a01e405740e780ca0a2c060841880f3004c020804301c6023401c8003010e04aa01cc1d10cae0f0c05e924d088609dc87982d723ba00e416c839900f102be1e18e971d4a173c59a8e9e811b195c1e18f7d1d3207440328419088609dc87982d723ba00e416c828b096e01e63c884211625019624b84af0eca0a2c00140438082038c0098121078602341e180af0fea125c1c887a1218e0d141ac87a70dd21fbc85491290a6a106c5fb846501ce2e44032807903a203e4100804300ae046435c86b702121bb45ac406580ca3dea057c0e7078603b403c80af051a0492073c3c301ce1fd424b83910f42431c57e8d731b56065c6ce40e781e2039a076cea71f123efc7bd80d101d9048600980410786038c046814702b6028e2328121011605bc17880a282b70f0c0788203166a3e0c74f81131f6902367be8f971d320a340ad808d0ec9051e1e1814701e2039c0abc9c9003d039e10180e700d637dc0898e22828f3df47cb8e99010e0a340ad89c9000504e6927800281c7038c02080370257388c1ce92670f3e438438a8f82824b01a47b84117839a29da071c013006e3df2057c1d1079e02ba020cf81022e3a740e883cf01c6021c00181251eee0104093412593923e947d585cf1669045e01b8f80812308f4048410788ca04843fa823702dd03be22182a481cf36ac753836106e9038e0098f8c8183110c13b40bb892e2b12057cb63018209da051c1df030d023624b87f48103125c22e40799d2a01a47534013802601fc7c0404b954e01e2009c07f011a3ddc0408e9d00962a9c7d485cb002603ec7d6828d0c7a08fc071404b811a3ddc0408e9d1b46012c7d2408d811a020474e808700062b0c4e48fad07ae3eaa046c3cf1d3a0206028817280273ddc19e8fa70026014471481bf1d3a078c0ee81b1015d004e009805a80af0f3c540405586ca2b2a025c3cf01cd011e0d5839d0205010611182210c7900fe0d5836a805b06ac0cf401987922c62009c28b21690026004801300b611ec0238013005a278c8e9804b0406045c04381072049004e00c802d13c6004a00cc47b007e002400c8f29005a403c24e89e323a606ec23190ff0776023200cc01900130144004401988f6006401689e31962284c04390a91e860914852403f80120c3c4f18051005a00fc0408f28807f00244f18051007e00aa00cc041003200b44f191d303fe04e200cc3210096001c23185830b62002402a8057014600641e64081a01e05748064041808211ec01689e300963f747ed81571f81012e231855915521f8a020c463061e001401689e3216e051c24b81fd1fba06847ed86b5051a19c2016c00908c61054025841b249a278c020805b010202ec00d80ef0416049483f802d1bc904960048463082a106c8e98041249a012c04080bb00b6006c077820b024a106425185c70b6a0d641a88a3107a9049683e802d1bc502ee231924d0082474c00489e3028e105420d804b01023fac7f88fef0b8e14dc3c48263008e36ca040c12500b501068e980810082082c05d8463082a106c20c849713c6285409581390b8e39ec0168d6e825739e40168d6c8083020402091d308c6105420d8419092e02ec00d8a151c4502ee23184150836106424b814713c604e450a80bb08c6051c71e40bb8b8e38fa040c04123a6002423184150096051c4f180810176082c803900b201a073409582d08177118c0048147082a012c0208fc081033f0400d8f7c8083002423189e3249a051c20a804b23a60204105804108c6105420d8419092e278c09c8a151a71010692380871e8601046c780bb1e79011e231814713c6011a105c9e3007d074e1b381c1873a46c20aac1b102a906f61ce8a9a8337407c723901d15d63e020bac5c71b89055e85b813d892e0a345c341238b8e3b12080d12f012f1ba4371407b82024032004c097001204f404b80091a863afc2e7807b03363bb414681231d5e0914574816b24e2145206ed24d095e03fa04bc47b13c6037400481bd012e41fc84680092046174403d815702ea00fc6f241bd8012037419e8d37249a016c4f18087204501d603a9022836717342e7902481bb002404b80dd00f603a48128d430b9a2a0a0cdc009010e48bc02d4097812e00240de89e31fe105ce043805a812f0374004860500f6118c6a180971f8a066c0898ff2812f156406c8559012e16c2099c5cf026504f64f18eea8267171c810411985221d3208bc0871f89041e85e90c1149504060438f4280f7048c06e800900f63e0474e8f771f5a278c12f8faa80f7048c06e8009020e002409180dd00f60024080407b9fe639d44f1807b2119041e7e290251d7e074c4f190230b9a44540b9901c82031744237834e81df021c7c040dd88c64934077409794760702046d0b7082a2864403404788c6045c8d78c57008d00264f180dd00120544046809681c33b0c2e78ef8811b118c92690b709522cf420a8d430119025e8e98096818f00c45d8409788f6080c04b80dd02723b5c76a8ebb1da61ad412281f11d9d02ee1228132816b) (q (ReplayFast.packedGroup 6 0x2ea077c0d700be02e400640d780be00e4065800d1afa2a9c766836101de3bb42e88b668197017c00680f100be00e40068aa71a62062c8268de713920484690405f819600e400680d7017a017a072c9c91e0102f62e58a5080bf02f44e481d91c0e017c0fc8ed315863bfa06bcd7d1dd2172c06b8ee4819700340728d57001a00e407f8103001a00e407280ff078a042450990c701962bf407e410980461fcc00640ffa49a110c07f822304ed040e4e4820281cb003401c80e50456172c0818113139a39d2081c5cb01ff49342218a6081cb272484480e51ce103f66b680191be1032e82e8d4903f2396a01cc0030056003401c80cb01e23afa065c039001a0a5406540398056003401c8d771d8a3afc00f8ec70b8e03ce0968ec0807300ac00680fd007203fc1e2810301e6007c0a340f38b8e03cc09690068207045480540ffa00a007c81181331a4100e66df8dc5003e371c2e3803881fb00345e580ca81f7065459240cb83a20f3c13b83490196456a073c6fd021903761e781d103de26c2068c3cf15f9027e6f7836120a5003606e80d1001a00247d18f7f051a3a6c4e48fa1013e3e6206ec0d10012491478440d181a2002472281ab1d7a404406e8047092e454480140dda0221f7c0e8828881a3002400680d11dc617440fc8dfe81a30024006808700060374073828d01a220541bf40d1801a0024043800301ba039c07d822b01a227240108e6881f717440fc8e6681cf272483c8e6b01cb173c01f40dda0d217440fc8e6081a31d840d5911c803317440fc400f89260e12006c00d001e00247bf400f801a002400c8ebd1c8a06ac809900313621d4c3a886f52216003c09d85531b790066004800d00320f0480a401980120034808901300323af2058c1ad06d500e60e883c90fb200e43834019835a0792006c009001a3a6c7cc801900ca0dfa02ec5470ada0f240e880fd034626c4081875307261fbc0588be8803300240068f9f0b963a6c7cc806522a23e2c00c839d1c4d0036004800d00ba3b6409c80d101123b72068caa701a23b2a02ec009001a3b7c0438003249a487c20d8edb0456050c02e40d1803a2df204cc56d0a8e1f9c06e400d801201b404c8e61010e000c4e4800c813300240438003139234c40f4803e801b00247348e531bfe398c2e79229170a399424b8089082e003473340918aae0424170841b0f4e0a7c20b4049806e014400f40378092002401b80912032034404c8dbd1c8a039c8018b490b8e405c0728009006e024404c8e45009203446de80e700a2000c0b48f7e81cf002480c8aa7202e1f74293901481330244004803720323dfc06880990b8e405c55380e50012039a04cc009006e024409e901281230574048803701a201240098051000603ec07f83c30132392c7218165002a04747244099878603ec04c85c7201a3404815409981f603fc1e1816f073a1c044f6809882df402c044900881ff458c07f41698aa6124207fc1ad000a05441e1926722ba18ec3cf8287050a072488587e5027604fc0a4915304c234143a540fb954e059407f8aa702d203ec81841698b8e03ec81741659c9e171c726415d809200dc009815d024b04940d581651b8205646dd41658786045431c9006824b358408a8e4281ff0e84933879f0f4e43dc88587e50dd2298c549880d005a2e5c29f816b0d160a0c0e3923f02c502460248125006e03440288169012240340358e4e812305a4004817b02ca15b456284970832021421680b301fe11fc3538189012105a66738ac4824b057401b8049002604940358c591b7605e480341659c9601ac804415d80fe0122068c037001203440ae8161a036173480c415d806e034402481bb154e056e0ad85cd205640340ac8e4e82b740b4728900f02b30e744f64147822a4032068c049006e0024068901b203200240ae80511e5504f60048f7f02f2316472241259c9204b46b040d1809200dc028800301a214dc3c490f700960bf4816900f02163942068c53701a243dc17e40d19b9204b481640bb81760dfa024c049024a00dc81180d1011204ca068cf81203a00243ec873f0dd2391c54980d102d605e429c89f302b236fa092c0371f02409481181f30dd2391c0d587290099034672381ab105a3162026c05100b5012602485d30012049402690230266407c85e90c1035a391c0ce8c59038e05ac0b2853913e6066c802404d8b961f6439f822b139a2cec8cb40498092420c844813320423ea4068804c8257004c7cf40498256012480f8aa7200a0024808901d06be06b42d783b11c8d03be1b0924d01de487a024c0491a6200aa09ccd31000504ae004812580263e62046c4390bfd01260468048824306cc08c9022811b10e429c8417082a02342668bb4811b14e40924049811a00242b7804900464044811901d06be06cc5b3411983661744846408d823204ac0469047209a401482585cd0241023621a8415086a14e40b0808d04f104ae0959047209a412c82285cd059e284c0e3880b16962f040b4412b8a9a15bc0244125831a09e4325857c824306b4388411f996207ea08cc00900263e8c7bf8fa1027a0dfa08bc7810dd50426170811e81bf052406f926681f3004c7bf40ed835639da073d0130dbe2e3a071c3db201903463ec86e916f9033612681d705ed02be1b0839d0b310236243818c80f3) (ReplayFast.packedGroup 6 0x31143be40638052033400d820300ce0454031806c819b003400940cb8f9e442c85e90c10a6e43dc37e81ab18b20d8c1ce8033006a308c0168397027e05b41de8073018a12ec158836f01ed00a600680cb003600a47be40cb805240148018069201d03266e385cd1b91031e5e3902a81831b0c35e40bf8dfe1ba405dc035017303145a3400b868e0d24005835f228a35e41e48dcc816b1a2401d80ea8163352480785c92015018e00387f508ca353c3fa853508ca018c40340a59a4236fa04bc5c1155d02460328b6b06fe025c1648a7c80db37142e48dc880cb0dfc0008096803b0e743708c22801b02440368065001a152c0048e45202a0074808409180da01940148009200501d60ba8dc680db0244036800d014a01d44f640a5812201b4032800d0a9601d472490270362328a048c06d001a019480e854b06be391c80f81cd05fd01b60368065001a152c09b802901222ccc59c91630362037a048c029200d01b6032802920090196011800d80ca0024014800d200640447228d4d01690036014806500da0244080800d203901b6048900480cb0544032843900d901960328009014a015c04881e8814b00a403285cb014a002405890651cce0e741da40b1805201942e580a50b96024483e8101001900760e6801c814b002481f80912091028e8b180de81330e8406f406b80121fd42ad40318062400a032c09900ca152c004802900d6400c80892292029026604c80650a96028c0358075162e48a481340a3813201ac625901c8133294403280290046401200ec01d0d91025e21c8b82812302d43ca90f7240d01d61cd839d017d01b611d87b902bd01ae01180648063021c79c40298052006c0048aa713e6154401880f90012172c09540318052006c4f9855122a2125c21b841508860f04004806d1f02284c88390c707260cd41ac83470061012e0e1814a80530f1c1e0804b0052014457f84370012117c229915102fe12c464d833480530f04025802f086e2a9c29a82030051003e21b8009001e2bfc19a822d22a1019e52780ca805300a40338ad918b23812033d155050203b2014c7cf221606b405283970051019650987d92152025a02fc72900b5017608d80cc80af04cc03a404f83262eba024c209177d011e0248004806f00dc002403f836204c2017c02f0012004c74d40398d9245342c040318eaa0e7a017c009000a004c7ba80311f463e640178fa11efe01943fa402f8026002401740318012072c0a28f7e805f03a47bf402b86be00ba006c78b0f2e2972002c00d0026017c00280311d763afc01580911bf500ae00280310056017c75d8ebf018e07b2018c0390146003402f80050056011c018803e808f3b5c2e88046807f312c01f404783f237f2015c02b000a003402f8ebb1d7e063c760402b8072028c006803900be00140158047243e106c0278099007e07644fb404f801a001401c805f0056011c90f841b007e0d7c4fb8329019e0382023c04701463b52023cecd243e106c0278ed101323b3c0fb8ed2807f3b947018ef30b9e01aa002c057001a017c0588005007e011c19e878f00ba019c2ab80b906be40740488e4881730d145f987970836105420b8443092e2dd41708e4680cf056c090405d966a40740358e4880af0014006803900be02c401f8047200a028c07240478ada0264926921f0886106c02b8c91203a011c7244057a016390c8028d550f7e171c3ca900d00ce1f9a01fc005016200e4006803f0006015c19e878f0172407481681d102ed015e006833d0f1e015c80e80bb00ba041c81485c7205502e61af8bf30836105420b8443092e2dd408380d680af0d7c5f9841b002a0fb201fc005001a017c083900d200a03c480585c714a1001600680870006008c058805f007200142e785cb007e015c05180b901e2040a05cc099008e3a1202bc5cb0b9e028c658809920b500fe2e885cb0b9e02e404c89c9023100160028d550019001600680390162017c01f8571000a054406080571cd903061e78b34807f00fc72a40b980ea0c5484540578356015a058c05f0072003405c80b1201200140a881db00af26c406e82b30ea61d441af87ef2216015c09f813b04c20642058c05f0172003401c800502a2030405881ad079e07440f389b105661d4c3a8835d218e44a43f7910b0692011402b85ab027e04ec27585b30c1e0984225817d0e9e1eda060c3cf03ce401a05dcd55203902e600680b90ba202ec043821b0446000c06480c12499032638b8e828177276c05cc00d00be00e405c80bb079e2cd46aa907a817702e41d98a9f037e02ec59d836a81770cf40f181b507522c5c0058ad0817302e401f8e5881730dd43ec83590e7e032418e409b82463b1a02fc04b00730344006805f017635dc19e878f0072026c75d40398072034402f80bb001a35dc07780b9177e03ca077d24d095e110c2d191dd1d8a1e5459289c91d8d034602f8ebf0177003406880bb00be0492068c0390176003402f833d1b7e40141b087df01a22fcc3c8879508362e4c90f90250a6e105422181d104ee199c2d540e5a01a047c6aa40d782422d9a065d0210b92409205dcaa7017601fc00640bb80be00e45619025204217240068bcb14c1017e06b80cb00be00e400680ef1a6203f405d8d210b9e174407240fd9a6235e46c385d11692356a05dced70ba2)))) (q (q (ReplayFast.packedGroup 6 0x21c0018047004a006402881d100c10066012801900a2072c017808100ee04a43ec822b02a61cfc3b1813f0332089200cc025038e006403780410fe2437c18c879c803300940e5802f019604a40b880791b0e00646ad4025804a00dc1118221215900960238055004901e6003843906fe036c3ac405580aa005469880950136129c0ce4055828a013a012c051005d003e006804f139202b4004800f1bba39ac834906f0002074c821400f804a003c000904c801f009402889c900460154000905d20be03ec76b40018012496421b82fb08020e140078a170002024a02ac35900a201541b28dd50fe6361a02accad20a500964e48009064245ec01280a700f201541af809e80f3425c03c8e8680ab02bc84c8f011be60f1402a40af964a1e548d883450f9a0e6c00281f4814f312c84040978012029a03ec3b300fa0e0404b40ab96aa0e32050c0871c61020e048809a80230024008404f9c82020c7ee802b073a0ed40278b48810700247f4802b021e01840288082811f021c014408b801a022a042c009085900de0938028802f39348108dc5015e402a00ac009002e0f040428037002a3f044d58fc6810b0144065403781663f0a00bc0170a96011a00bc315006e028400b80ab011d005e01b83c10ada002492684af243e10cc0428453007a014400b858d0b120e0403e8aae811f0c5401b856d011e053a05ad013202e391480c9003202203d42e381c0814306dc0504015805601440308015249a34c4221809b0b9647fa00ac009016603142b6854b00d20c041828297002a03040a780b7011f12bc90f808f016903060348297002a0c1418080b703d2068c028836b000900562a5915f00d215b400a86a1047610f48dd86810d86194a05bc5570492059c0c182f30aae093c06040b381663dd41e08fd1243e12bc92689b70056106c71a839d016e026c56a86251fce173c5b640b78b962d22059c3c11fa2487c015841b016604d471a40b38456022404d4037862a00da055d15f06d9029e0148fc28137026c791809d1f96029c0288060814f069c0898ffe813b3c8c7e58009095e1fd47f2802b035e294204dc0871f9502560d686a8805701240158fd28093022c0248f76811700247ef8feb1f8a00ac7e9835f01223fbc2e585b50836021c02d8051243e01847e2818b1fe501260048fdf1f8a01245a5837f087211947f885cf011602cc0038759039e0252024c049035638da024cfef0092026c39f813b02d604fc113808b016602dc8c0409b9fde01243ec408b9a4236ca024c5cb1f8900ae4f980231f8900460098f74800b004403b809100090046002854b019a00ac2e98049002235fc3ea880f1b0e022c6c286b50c6a184c221809a802300ac2e98049013a004404d84431a5a01fc772409b800a001c013809b049a01a204dc0a9022201a2008c09d0056174c0248005013614dc3ca86f7068e110c034824d0152029c17880ab0022058a066c1850386078204ec00901163b842e980050a963b6c31a8ebd22be193c0028069049a00ac77183250d6a110c05481110fa60b9c747828f171501a62a5915f037201a204dc36106ca3b3a03bcee900ee002403f8ede80ef01dc0048ede80ef020419e8ed300ee003475a808b0fb21ba404d81851de20d7c2da841b082a114c267809d0db2058c0d18d22813700ac77f8efd06661e540408c851906360c1b085e5217216d48d884e707ca111425e87c28117272408340818056012203bc0051d6a00bc0158eff0fb21ba401487611c0d01860048ead1d5e018403f8eaa80c33abc0308eb700563ae42e68b491bf101860048ead00c235d40158eb90a6a3aa42e884371a423aaa030c02b1d72002475680611d563ac41af85351d52106c2e885b480c301841e3802e80c300ac75c8aa71d6a17240048ead00c23acc0d68437082a284c4f78443218e2b82030c02b1d722a9c75a85c900123ab41d585491d5e0184214842f158a0204184402b805600141e3800900ee00ac0028ecb013606140458b691dbd022e004807701163b847658ed90b8e14dc6a68dfe8117002403b802b000a3b2c04d81850115026e03b802b0012026c06681571dc1033600480770b9e3af204dc077001235ec76c8edb022e0e746ff40778136294404d802b000a00241e38ecd1a4201dc6be409b819a033c078809a819f3bac2e78ebe819b055c015409b83b2026a015c00901963ab40158eab00fe3aba015c0cb1d5e032c75880cb00123ab401580cb0012323a065c00d003600ba034c0690295012e123804a818b272401b40a18302052a034c54b00d102661368c3881073f3c0438f2680d30bcc0dc8234809709340dc403d8a96018c0f081b7007a1b940c2804b0166093408d80a080c7152c06c404d836a0262014c009003b00a400e8e4480530074014804d0282404a026c01d0052006c80d85cd203217240419016805300740068f7e803b00a4066804d00520334031837f092e10e42e9801b00d2007429a8120803b06ac87d801d179e28541ae84c105560314036c3d1084501a600d80691c8d018e01480cd00c6013685e90c1003601b48128e4703564554394804d1d7d01b600d806d019601a60348e5080db284c85490bd218214dc87b87050f2a072c8aa83c5224a1f3466a913f22222bdc59681a9034a011425b84e506ba0d6c169825b1892) (q (ReplayFast.packedGroup 5 0x740018043005500460088009003a000c7b88007009e17240414003802a011c2a58007002e018c0f081a300061f6428a86e9136200145478add1692017c8124003808e152c00b81e1034606140318557180a005400380c706be0acc0018004802f001c00c801702ae032200bc019002a005c6df4019802a0d845b38015008e001c08a809100cd005600a83c12016001c05880470012401c00d900d003205ac0c2802e80370f04023854b0aae0364802812d1b7500661e09007000e02c43e787c70faa203c805900f008e002480680e317ae18d459881f1000a110c11f801915f6058c054803d0dbe0a841c1803b00b20e045b085648033006c6dd4015802202440094011804a0f0409b804700023f047e3835f002238c400a87571a9a00aa00ac00707823f04027802d0cd643ec0154011826e011c0008fc70a6e1e240088137008e38c2008c3c1026e011c7e0810b005500360008096800f0f040088015007a00440068019092e001c000802b1f8e025c1af90fb1c610066008856d00d633b200ac0150112001c0048001016a006402b80a48033045403a801781a6370200ac0070ada00442a587e7001a00ac0008dad022a025a003c0890032008c0088a250a9600540048007004e000c0b5803100f600240008017200e00be07a8594804f001c00a802680470064008854b030a07840e180110032006e00381850a96000a00cc011001a00ba008c0250032011c0084019806e006c0118047003214d43fa841b092e285401540198112011c0118037003600645a4802a8033006c00c809a806f011c00d802f802a492a011c023004b000401440238046011c7104023802a011c00d80a11c1900662e585c71f99003e15089d300b9000e0a586db029a012c0b1800300a60262005d0910d2637b2001c1d503ae0a8a000c019000600340328051001e000404580611aae026a000c00f0012000c00c805100460094000802f0a6e1e540058036805f000c01280190002272400780650b96173c02b81c51d0a056482d400b80d2002c088824d2189003e00c800300a20194017802500820054002818b001d01060118003005e006401bc02500020ecc004838100a2078c18c8d2914620c2403e81810296081c102840c805f00640018065001a00240458fe11c6a026c2e5802f02aa3f8a017c003001a00640288061002a062c0274019810e016c0018019001a021c01780371e4e17445284037805e0064001800d010e03c405e809c805f000c011915f003e15f4017823b011900be00c8087025e2942012c185078e021200cc003001a021c0048f1b003e3d3c2e7805b00120f1c06a8f388007) (ReplayFast.packedGroup 4 0x1600581b10752001419587850df6430405d4005800e002c1d4800508361054221800f18060c9a007c00f075206c41ae80110fd6160400a86fd0eae2d1c14286f0802b01c401a4011836202fa007c3a90362171c59280e70a29002e005808f000600047e4400b8642000c005828b203e217c1e180ab204d002e0008047000e0c84001901f10be35343ab8b25033e40bc0d1854f03c22d046e140078016001c0ab8003000240c2005c0070642002c02381850109002e00783a9000e055c00180110eae1e2438a800a80230e9c6e3400f875206c434983610f0a0cb486080b8800f023c024839d076a000c7fd8fcd04821ba41d34005852200140d883a9168e1d4c3ab875122521bf43c487e5150a00cc01a8693064e0cac2c091530afe0fd4260835d0d1a108c3d8917713ce1f044fa83cb020a07440224005800600040148fc902ae40c42e68c4b204d000e001800d008e003c0028001000600240ab800720360044808400f80a2003a008c0212031003e003800900060004007815702c1003e0018009000e115c00f800f075e0012001c0010005003e034824d00a2003c08d80a88007002400e80030056001c004801d0006013c00883c11f82005400b8060802b001c004801d0006013c00a8bd71f99005e0288e31037a3c5a00ac0110012))) (q (ReplayFast.packedGroup 3 0x43043ed8767006a1b245a3858103d60fdc15c82d505261dbc59f89b100e6167c583400f8b9606c41d485d9083e00e42c087e90fd61bf43748035168e0aac16a918501ed001e0d883a9001627bc00287d90a2a085c5cc86ff0dd2107c34b80350d9203dc16a80070e39002e1d480050362003c00880350dfa1fa42c084bf0eae1b245a382d5055a00fc005869a8023003c1d48005002216043f487eb0f121ba41938b4706ba0aac00a401181860ae41d48011064e0d7400ac4c100d900461d48789007d003e0d883a9000a0cac3c287890df643043ed80350d922d1c2c082d5007e0ae4390800b9052001e3b580010525) (q (ReplayFast.packedGroup 2 0x6c40519004800f00040038025000a0f1c7e040078002009401580050006001c03f8fd6800f009401580131f8e01347184005800a001c0008e48800f001c00280011376391a003c0050006000472540058002001400190270642217c4f6901e800b06c400583a9000a27bc00385cb001e0cac5c087850df6) (ReplayFast.packedGroup 1 0x5001a002c00080050006002480a90031c8a404c0d883a902921fa46a69010800b0014003800b878e011a002c0050006000480490071c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37503 : (runProg 6 (evenMask 217) (s37503,get4 s37503 0) p37503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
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
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h101 h105 h116 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s37503 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3831,Z7632,(R u65 Z29 65)⟩,⟨(R u96 Z1236 96),Z5091,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z5870,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2997 u121 121),(R (R Z6893 u70 70) u101 101),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z403 u70 70),Z4110,(R (R Z7807 u101 101) u116 116),(R Z403 u70 70)⟩,⟨Z1463,Z5332,Z1463,Z1463⟩,⟨(R u48 Z2261 48),Z6152,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u121 121),(R Z7029 u70 70),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5534,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R (R Z6502 u89 89) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3384,Z7172,Z3384,Z3384⟩⟩,⟨⟨Z1016,Z4678,Z1016,Z1016⟩,⟨(R Z1867 u116 116),Z5746,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6743,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3632,(R (R Z7514 u89 89) u101 101),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3866,(R (R Z7709 u89 89) u101 101),(R (R Z191 u66 66) u67 67)⟩,⟨(R u9 Z1270 9),Z5164,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5990,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3033,(R Z6946 u70 70),Z3033,Z3033⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4178,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5405,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨Z3189,Z7090,Z3189,Z3189⟩⟩,⟨⟨Z777,Z4438,Z777,Z777⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u112 Z2476 112),Z6564,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,Z7418,Z3454,Z3454⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4774,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1934,Z5777,Z1934,Z1934⟩,⟨(R u55 Z2807 55),Z6797,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3663,Z7537,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3886,Z7739,(R (R Z321 u3 3) u5 5)⟩,⟨Z1362,Z5225,Z1362,Z1362⟩,⟨(R u74 Z2182 74),(R Z6048 u70 70),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3067,(R Z6970 u70 70),Z3067,Z3067⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5441,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z6361,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3249,(R (R Z7122 u89 89) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z920,Z4510,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z5621,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2514 113),(R Z6620 u101 101),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7450,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4859,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1988,Z5807,Z1988,Z1988⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z6833 u89 89) u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z3758,(R Z7578 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4034,(R (R Z7770 u101 101) u116 116),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5287,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2229 105),Z6111,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3112,(R (R Z7001 u70 70) u101 101),Z3112,Z3112⟩⟩,⟨⟨Z659,Z4310,Z659,Z659⟩,⟨(R u32 Z1582 32),Z5487,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6412,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨Z980,Z4582,Z980,Z980⟩,⟨Z1822,Z5709,Z1822,Z1822⟩,⟨Z2647,(R (R Z6720 u70 70) u89 89),Z2647,Z2647⟩,⟨Z3560,(R Z7477 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R Z1199 u119 119),Z5001,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5841,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2962,(R Z6858 u101 101),Z2962,Z2962⟩,⟨Z3799,(R Z7599 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3848,(R Z7692 u89 89),Z159⟩,⟨(R u96 Z1244 96),Z5101,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z5914,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R Z6899 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z497 74),Z4126,(R Z7815 u101 101),(R u74 Z497 74)⟩,⟨(R u21 Z1481 21),Z5362,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2275 112),Z6162,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3157 u121 121),Z7068,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z747 u11 11),Z4390,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1647 96),Z5541,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3392,Z7402,Z3392,Z3392⟩⟩,⟨⟨Z1023,Z4702,Z1023,Z1023⟩,⟨Z1873,Z5750,Z1873,Z1873⟩,⟨Z2775,Z6779,Z2775,Z2775⟩,⟨Z3639,(R Z7521 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z261,Z3873,(R (R Z7720 u89 89) u116 116),Z261⟩,⟨Z1312,Z5183,Z1312,Z1312⟩,⟨(R u105 Z2164 105),(R Z6000 u101 101),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3046 u121 121),(R (R Z6951 u70 70) u101 101),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4194,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5414,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2333 105),(R Z6328 u116 116),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3201,(R Z7096 u89 89),Z3201,Z3201⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4458,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5577,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6578 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,(R Z7434 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1100 21),Z4804,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1943,Z5786,Z1943,Z1943⟩,⟨(R u55 (R Z2811 u53 53) 55),Z6804,(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩,⟨Z3708,(R Z7543 u101 101),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z329,Z3986,(R Z7745 u101 101),Z329⟩,⟨Z1395,Z5237,Z1395,Z1395⟩,⟨(R (R Z2211 u11 11) u41 41),(R (R Z6059 u70 70) u89 89),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3081,(R (R (R Z6986 u70 70) u89 89) u116 116),Z3081,Z3081⟩⟩,⟨⟨Z628,Z4262,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5459,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6366,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,(R Z7127 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z930 u66 66),Z4526,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5648,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2554 113),(R Z6664 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,(R Z7455 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4874,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1993 55),Z5812,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u49 Z2898 49),(R Z6838 u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3762,(R Z7583 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z356,Z4050,(R Z7775 u101 101),Z356⟩,⟨(R u32 Z1431 32),Z5293,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2234 75),Z6120,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3121,(R Z7007 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R Z666 u73 73),Z4326,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z5501,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R Z6428 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3328,(R Z7149 u101 101),Z3328,Z3328⟩⟩,⟨⟨(R Z988 u67 67),Z4610,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1839,Z5723,Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6725 u70 70) u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3569,Z7482,Z3569,Z3569⟩⟩,⟨⟨(R u32 Z1206 32),Z5035,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z5850,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2970 u50 50),(R Z6869 u116 116),(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3816,Z7604,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3856,(R (R Z7697 u89 89) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z5117,Z1255,Z1255⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5946,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3018,(R Z6936 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4142,(R Z7835 u116 116),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u21 Z1486 21),Z5381,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2285 112),Z6298,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,(R Z7074 u101 101),Z3165,Z3165⟩⟩,⟨⟨(R u75 Z762 75),Z4406,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1651 96),Z5549,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z6532 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,Z7408,Z3397,Z3397⟩⟩,⟨⟨(R Z1038 u116 116),Z4722,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5758,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2782,Z6784,Z2782,Z2782⟩,⟨Z3645,Z7526,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3877,(R Z7725 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1333 u10 10),Z5189,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u105 Z2168 105),Z6020,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R Z3051 u121 121),(R (R Z6960 u70 70) u89 89),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4210,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z5422,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u101 101),Z6340,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3210,(R Z7101 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4474,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5583,Z1752,Z1752⟩,⟨(R u112 Z2484 112),Z6592,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,(R Z7439 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1105 21),Z4812,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5792,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u55 Z2843 55),Z6809,(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3715,(R Z7554 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z336,Z4002,(R Z7757 u116 116),Z336⟩,⟨(R u75 Z1405 75),Z5264,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 Z2218 105),(R Z6068 u70 70),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3101,(R (R Z6991 u70 70) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u9 Z637 9),Z4278,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1572,Z5473,Z1572,Z1572⟩,⟨(R u112 Z2385 112),Z6384,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7132,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z4542,Z936,Z936⟩,⟨(R (R Z1813 u67 67) u97 97),Z5662,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2558 113),Z6684,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,Z7460,Z3517,Z3517⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4892,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u55 Z1997 55),Z5816,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u49 Z2911 49),Z6845,(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3767,Z7588,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z377,Z4070,Z7788,Z377⟩,⟨(R u96 Z1445 96),Z5305,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z6128 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3131 u53 53),(R (R Z7013 u70 70) u101 101),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z671,Z4342,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5506,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z6444,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,(R Z7160 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z992,Z4630,Z992,Z992⟩,⟨Z1845,Z5730,Z1845,Z1845⟩,⟨Z2734,Z6733,Z2734,Z2734⟩,⟨Z3613,(R Z7490 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1215 32),Z5055,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z5861,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2986,Z6882,Z2986,Z2986⟩,⟨Z3821,(R Z7610 u101 101),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3861,(R Z7703 u89 89),Z187⟩,⟨Z1261,Z5147,Z1261,Z1261⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5959,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3025 u51 51),(R Z6941 u70 70),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 Z544 75),Z4158,(R Z7842 u116 116),(R u75 Z544 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5393,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2303,(R Z6308 u89 89),Z2303,Z2303⟩,⟨Z3179,Z7085,Z3179,Z3179⟩⟩,⟨⟨Z766,Z4422,Z766,Z766⟩,⟨(R u96 Z1655 96),Z5558,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R Z6546 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7413,Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1044 21),Z4754,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1929,Z5765,Z1929,Z1929⟩,⟨Z2786,Z6791,Z2786,Z2786⟩,⟨Z3656,(R Z7531 u101 101),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z308,Z3881,(R Z7733 u101 101),Z308⟩,⟨(R u74 Z1352 74),Z5211,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u105 (R u74 Z2172 74) 105),(R Z6042 u70 70),(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z3056,(R (R Z6965 u70 70) u116 116),Z3056,Z3056⟩⟩,⟨⟨(R u75 Z600 75),Z4226,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1535 32),Z5430,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z6346,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u55 Z3226 55),Z7106,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z894,Z4494,Z894,Z894⟩,⟨(R (R Z1762 u66 66) u97 97),Z5597,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2506 113),Z6600,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z7444,Z3491,Z3491⟩⟩,⟨⟨Z1139,Z4848,Z1139,Z1139⟩,⟨(R Z1976 u70 70),Z5798,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2853,Z6816,Z2853,Z2853⟩,⟨Z3733,Z7559,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z346,Z4018,Z7762,Z346⟩,⟨(R u32 Z1414 32),Z5272,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2225 75),(R Z6092 u70 70),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3106,(R Z6996 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z652,Z4294,Z652,Z652⟩,⟨(R u32 Z1576 32),Z5479,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z6396,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7137 u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4558,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6712,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,(R Z7466 u101 101),Z3525,Z3525⟩⟩,⟨⟨(R Z1195 u85 85),Z4903,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2025 u101 101),Z5833,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2952,(R Z6850 u116 116),Z2952,Z2952⟩,⟨Z3774,Z7594,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z389,Z4086,Z7796,Z389⟩,⟨(R u96 Z1452 96),Z5311,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6138 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3145,(R (R Z7024 u70 70) u116 116),Z3145,Z3145⟩⟩,⟨⟨Z695,Z4358,Z695,Z695⟩,⟨(R u32 Z1628 32),Z5528,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R Z6497 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩,⟨⟨Z1005,Z4646,Z1005,Z1005⟩,⟨Z1857,Z5739,Z1857,Z1857⟩,⟨Z2754,Z6738,Z2754,Z2754⟩,⟨Z3617,(R Z7495 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1221 32),Z5065,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z5866,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u121 121),(R Z6888 u70 70),(R Z2993 u121 121),(R Z2993 u121 121)⟩,⟨Z3826,(R Z7621 u116 116),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3832,(R Z7688 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u96 Z1238 96),Z5093,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z5871,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2998,(R (R Z6895 u70 70) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z404,Z4114,(R Z7809 u101 101),Z404⟩,⟨Z1466,Z5336,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z6157,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3154 u121 121),(R Z7030 u70 70),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z738,Z4378,Z738,Z738⟩,⟨(R u96 Z1644 96),Z5537,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R (R Z6504 u89 89) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3385,Z7398,Z3385,Z3385⟩⟩,⟨⟨Z1017,Z4682,Z1017,Z1017⟩,⟨(R Z1868 u116 116),Z5747,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2764,Z6745,Z2764,Z2764⟩,⟨Z3633,(R (R Z7516 u89 89) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3868,(R (R Z7710 u89 89) u101 101),(R Z193 u66 66)⟩,⟨(R u9 Z1273 9),Z5168,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5992,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3035,(R (R Z6948 u70 70) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4182,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5410,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u105 Z2327 105),(R Z6318 u101 101),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3190,Z7092,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4442,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5565,Z1723,Z1723⟩,⟨(R u112 Z2477 112),Z6568,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,Z7420,Z3455,Z3455⟩⟩,⟨⟨Z1095,Z4779,Z1095,Z1095⟩,⟨Z1936,Z5783,Z1936,Z1936⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6798 u101 101),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3665,Z7538,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3974,Z7740,(R (R Z323 u3 3) u5 5)⟩,⟨Z1371,Z5227,Z1371,Z1371⟩,⟨Z2189,(R Z6052 u70 70),Z2189,Z2189⟩,⟨Z3075,(R (R Z6982 u70 70) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z622,Z4250,Z622,Z622⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z6362,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3250,(R Z7123 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z922,Z4514,Z922,Z922⟩,⟨(R (R Z1787 u3 3) u33 33),Z5624,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2517 113),(R Z6624 u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7451,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4860,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u55 Z1989 55),Z5809,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6834 u89 89),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z3759,(R Z7579 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4038,(R Z7771 u101 101),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z5288,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6114,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3115,(R (R Z7003 u70 70) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z660,Z4314,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5491,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),Z6416,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨(R Z983 u67 67),Z4586,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1824,Z5716,Z1824,Z1824⟩,⟨Z2648,(R Z6721 u70 70),Z2648,Z2648⟩,⟨Z3561,(R Z7478 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5007,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨Z2965,(R Z6860 u101 101),Z2965,Z2965⟩,⟨Z3800,Z7600,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3852,(R Z7694 u89 89),Z160⟩,⟨(R u96 Z1245 96),Z5107,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R Z5922 u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R Z6932 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z498 74),Z4130,(R Z7816 u101 101),(R u74 Z498 74)⟩,⟨(R u21 Z1483 21),Z5368,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2279 112),Z6164,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z7069,Z3158,Z3158⟩⟩,⟨⟨Z748,Z4394,Z748,Z748⟩,⟨(R u96 Z1648 96),Z5543,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R Z6516 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3393,(R Z7403 u101 101),Z3393,Z3393⟩⟩,⟨⟨Z1029,Z4710,Z1029,Z1029⟩,⟨(R (R Z1892 u33 33) u53 53),Z5751,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2776,Z6780,Z2776,Z2776⟩,⟨Z3641,Z7522,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z262,Z3874,(R (R Z7721 u89 89) u116 116),Z262⟩,⟨Z1316,Z5184,Z1316,Z1316⟩,⟨(R u105 Z2165 105),(R Z6006 u116 116),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R Z3047 u121 121),(R (R Z6953 u70 70) u116 116),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z565,Z4198,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5415,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2334 105),Z6330,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3205,Z7097,Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4462,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5580,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6580 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,(R Z7435 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1101 21),Z4805,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1962,Z5787,Z1962,Z1962⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6805,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3710,(R Z7544 u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z330,Z3990,(R Z7746 u101 101),Z330⟩,⟨(R u75 Z1396 75),Z5242,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z6062 u70 70),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3094,(R (R Z6987 u70 70) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u9 Z630 9),Z4266,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1560 96),Z5464,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6368,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3261 u119 119),Z7128,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z932 u66 66),Z4530,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1796,Z5649,Z1796,Z1796⟩,⟨(R u113 Z2555 113),(R Z6668 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3510,Z7456,Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1160 21),Z4875,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 Z1994 55),Z5813,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u49 Z2902 49),Z6839,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3763,(R Z7585 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z357,Z4058,(R Z7782 u116 116),Z357⟩,⟨(R u32 Z1432 32),Z5298,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2235 75),(R Z6125 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3124,(R Z7008 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R Z667 u73 73),Z4330,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z5503,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z6432,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3331,(R Z7150 u101 101),Z3331,Z3331⟩⟩,⟨⟨Z989,Z4614,Z989,Z989⟩,⟨Z1840,Z5724,Z1840,Z1840⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6726 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3589,Z7486,Z3589,Z3589⟩⟩,⟨⟨(R u32 Z1209 32),Z5045,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z5852,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2971 u50 50),(R Z6871 u116 116),(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3817,(R (R Z7606 u101 101) u116 116),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3858,(R (R Z7699 u89 89) u116 116),Z184⟩,⟨(R u9 Z1257 9),Z5139,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z5955 u70 70),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R Z3020 u51 51),(R Z6937 u70 70),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4146,(R Z7836 u116 116),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1489,Z5386,Z1489,Z1489⟩,⟨(R u112 Z2286 112),Z6300,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3166,Z7081,Z3166,Z3166⟩⟩,⟨⟨(R u75 Z763 75),Z4410,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1652 96),Z5550,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),Z6534,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,Z7409,Z3399,Z3399⟩⟩,⟨⟨(R Z1039 u116 116),Z4726,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨Z2783,(R Z6785 u101 101),Z2783,Z2783⟩,⟨Z3647,Z7528,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3878,(R Z7730 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u74 Z1347 74),Z5191,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z6024,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z3052,(R Z6961 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4214,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1532 32),Z5423,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,Z6342,Z2348,Z2348⟩,⟨Z3211,Z7102,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4478,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z5584,Z1755,Z1755⟩,⟨(R u112 Z2485 112),Z6594,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,(R Z7441 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1113,Z4816,Z1113,Z1113⟩,⟨(R (R Z1973 u70 70) u101 101),Z5793,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u55 Z2844 55),(R Z6810 u101 101),(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3716,(R Z7555 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z340,Z4006,(R Z7758 u116 116),Z340⟩,⟨(R u75 Z1406 75),Z5266,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 (R u75 Z2219 75) 105),(R (R Z6072 u70 70) u101 101),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨(R Z3103 u116 116),(R Z6992 u70 70),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z646,Z4282,Z646,Z646⟩,⟨(R u32 Z1573 32),Z5476,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6389,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7134,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4546,Z941,Z941⟩,⟨(R (R Z1814 u67 67) u97 97),Z5671,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R Z2574 u116 116),Z6688,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3519,(R (R Z7462 u101 101) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u55 Z1167 55),Z4900,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2010,Z5830,Z2010,Z2010⟩,⟨Z2946,Z6846,Z2946,Z2946⟩,⟨Z3769,(R Z7589 u101 101),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z378,Z4074,Z7790,Z378⟩,⟨(R u96 Z1446 96),Z5306,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6130,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3134,(R (R Z7014 u70 70) u101 101),Z3134,Z3134⟩⟩,⟨⟨Z679,Z4346,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5508,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6448,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,(R Z7161 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z993,Z4634,Z993,Z993⟩,⟨Z1846,Z5731,Z1846,Z1846⟩,⟨Z2748,Z6734,Z2748,Z2748⟩,⟨Z3614,Z7491,Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1216 32),Z5056,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z5862,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,Z6883,Z2988,Z2988⟩,⟨Z3823,(R Z7611 u101 101),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3862,(R Z7704 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u9 Z1264 9),Z5160,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3030,(R Z6943 u70 70),Z3030,Z3030⟩⟩,⟨⟨(R u75 Z545 75),Z4166,Z7852,(R u75 Z545 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5394,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2309,Z6310,Z2309,Z2309⟩,⟨Z3181,Z7086,Z3181,Z3181⟩⟩,⟨⟨(R u75 Z767 75),Z4426,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1656 96),Z5561,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z6548 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7414,Z3437,Z3437⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4760,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1930,Z5766,Z1930,Z1930⟩,⟨(R u55 Z2795 55),Z6792,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3658,(R Z7533 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z309,Z3882,(R Z7735 u116 116),Z309⟩,⟨(R u74 Z1353 74),Z5213,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2177 74),(R Z6044 u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3060,(R Z6966 u70 70),Z3060,Z3060⟩⟩,⟨⟨(R u74 Z605 74),Z4230,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),Z5434,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z6347,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u55 Z3228 55),(R Z7118 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4498,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5603,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),(R (R Z6607 u101 101) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7445 u101 101),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4850,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1977,Z5801,Z1977,Z1977⟩,⟨Z2866,(R Z6829 u89 89),Z2866,Z2866⟩,⟨Z3735,Z7560,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4022,Z7766,(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z5280,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2226 105),(R Z6096 u70 70),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3108,(R Z6998 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z653,Z4298,Z653,Z653⟩,⟨(R u32 Z1578 32),Z5480,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2399,Z6398,Z2399,Z2399⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7139 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4566,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5704,Z1819,Z1819⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z6713 u70 70),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,⟨Z3553,(R Z7467 u101 101),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4916,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5835,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2953,Z6851,Z2953,Z2953⟩,⟨Z3793,Z7595,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z398,Z4090,(R (R Z7803 u101 101) u116 116),Z398⟩,⟨(R u96 Z1456 96),Z5312,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z6140 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,(R (R Z7025 u70 70) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R Z697 u10 10),Z4362,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z5529,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R Z6498 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩,⟨⟨Z1009,Z4650,Z1009,Z1009⟩,⟨Z1859,Z5743,Z1859,Z1859⟩,⟨(R (R Z2755 u50 50) u53 53),Z6739,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3618,Z7500,Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1229 96),Z5068,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z5867,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u121 121),(R (R Z6890 u70 70) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩,⟨Z3828,Z7625,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3842,(R (R Z7689 u89 89) u101 101),Z141⟩,⟨(R u96 Z1241 96),Z5098,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z5872,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R Z6896 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R Z405 u70 70),Z4118,(R Z7810 u101 101),(R Z405 u70 70)⟩,⟨(R u21 Z1474 21),Z5337,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2273 112),Z6159,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3155,(R Z7034 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z739,Z4382,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5538,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z6509 u89 89) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3388,(R Z7400 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z1018,Z4686,Z1018,Z1018⟩,⟨(R Z1869 u116 116),Z5748,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2770,Z6746,Z2770,Z2770⟩,⟨Z3635,(R Z7517 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3869,(R (R Z7711 u89 89) u101 101),(R u65 Z231 65)⟩,⟨(R Z1276 u17 17),Z5179,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R (R Z2161 u10 10) u41 41),Z5994,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨Z3042,(R Z6949 u70 70),Z3042,Z3042⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4186,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1519,Z5412,Z1519,Z1519⟩,⟨(R u105 Z2328 105),(R Z6320 u101 101),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3191,Z7093,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4450,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5574,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6570 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,Z7421,Z3456,Z3456⟩⟩,⟨⟨(R u21 Z1096 21),Z4780,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1937,Z5784,Z1937,Z1937⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6800 u116 116),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3668,(R (R Z7540 u101 101) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3978,(R (R Z7742 u101 101) u116 116),(R (R Z326 u3 3) u5 5)⟩,⟨Z1375,Z5230,Z1375,Z1375⟩,⟨Z2197,(R (R Z6057 u70 70) u89 89),Z2197,Z2197⟩,⟨Z3077,(R (R Z6983 u70 70) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u9 Z624 9),Z4254,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1557 96),Z5455,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6363,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3256,(R Z7125 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z924,Z4518,Z924,Z924⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5643,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u121 121),(R Z6628 u101 101),(R (R u113 (R Z2521 u97 97) 113) u121 121),(R (R u113 (R Z2521 u97 97) 113) u121 121)⟩,⟨Z3501,Z7452,Z3501,Z3501⟩⟩,⟨⟨(R Z1147 u70 70),Z4867,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1990,Z5810,Z1990,Z1990⟩,⟨(R Z2892 u116 116),(R Z6836 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3760,(R (R Z7580 u89 89) u101 101),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z353,Z4042,(R Z7773 u101 101),Z353⟩,⟨(R u32 Z1426 32),Z5291,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6115,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3117,(R Z7004 u70 70),Z3117,Z3117⟩⟩,⟨⟨Z664,Z4318,Z664,Z664⟩,⟨(R u96 Z1600 96),Z5492,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z6420 u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,(R (R Z7146 u101 101) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z985 u67 67),Z4590,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6722 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3564,Z7480,Z3564,Z3564⟩⟩,⟨⟨Z1201,Z5020,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z5848,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2967 u50 50),(R Z6861 u101 101),(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3810,Z7602,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3854,(R Z7695 u89 89),Z161⟩,⟨(R u96 Z1247 96),Z5111,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,(R Z5930 u116 116),Z2079,Z2079⟩,⟨Z3009,(R Z6933 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z501 74),Z4134,(R Z7817 u101 101),(R u74 Z501 74)⟩,⟨(R u21 Z1484 21),Z5371,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2280 112),Z6168,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,(R Z7071 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R Z749 u11 11),Z4398,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1649 96),Z5547,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R Z6524 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R Z7405 u116 116),Z3394,Z3394⟩⟩,⟨⟨Z1036,Z4714,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5752,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2780,(R Z6782 u89 89),Z2780,Z2780⟩,⟨Z3642,(R Z7523 u101 101),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z263,Z3875,(R (R Z7722 u89 89) u116 116),Z263⟩,⟨Z1325,Z5185,Z1325,Z1325⟩,⟨(R u105 (R u74 Z2166 74) 105),(R Z6008 u116 116),(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨(R Z3048 u121 121),(R Z6954 u70 70),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4202,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1523 32),Z5416,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,Z6332,Z2337,Z2337⟩,⟨Z3207,Z7098,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4466,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z5581,Z1749,Z1749⟩,⟨(R u112 Z2482 112),Z6582,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3463,(R (R Z7436 u89 89) u101 101),Z3463,Z3463⟩⟩,⟨⟨(R u21 Z1102 21),Z4808,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1967,Z5788,Z1967,Z1967⟩,⟨Z2840,(R Z6807 u89 89),Z2840,Z2840⟩,⟨Z3712,(R Z7545 u101 101),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z334,Z3994,(R Z7747 u101 101),Z334⟩,⟨(R u75 Z1403 75),Z5253,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2214 u11 11),(R Z6064 u70 70),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3099 u116 116),(R (R Z6989 u70 70) u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u9 Z631 9),Z4270,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1561 96),Z5469,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6372 u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3262 u119 119),(R Z7129 u101 101),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z933 u66 66),Z4534,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1797,Z5652,Z1797,Z1797⟩,⟨(R u113 Z2556 113),(R Z6672 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3512,Z7458,Z3512,Z3512⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4878,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1995,Z5814,Z1995,Z1995⟩,⟨(R u49 Z2904 49),(R Z6840 u101 101),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3764,(R Z7586 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z359,Z4062,(R Z7785 u116 116),Z359⟩,⟨(R u96 Z1440 96),Z5303,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R Z6126 u89 89),Z2242,Z2242⟩,⟨(R Z3126 u53 53),(R (R (R Z7010 u70 70) u101 101) u116 116),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨(R Z669 u73 73),Z4334,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z5504,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6437,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3333,(R Z7151 u101 101),Z3333,Z3333⟩⟩,⟨⟨Z990,Z4618,Z990,Z990⟩,⟨Z1843,Z5727,Z1843,Z1843⟩,⟨(R u113 Z2712 113),(R Z6728 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3591,Z7487,Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1210 32),Z5047,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),Z5858,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,(R Z6872 u116 116),Z2984,Z2984⟩,⟨Z3818,(R Z7607 u101 101),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3859,(R Z7700 u89 89),Z185⟩,⟨Z1258,Z5143,Z1258,Z1258⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z5956 u70 70),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3021 u51 51),(R (R Z6938 u70 70) u101 101),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4150,(R Z7840 u116 116),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1502,Z5388,Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R Z6306 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3167,Z7082,Z3167,Z3167⟩⟩,⟨⟨Z764,Z4414,Z764,Z764⟩,⟨(R u96 Z1653 96),Z5555,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),Z6536,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3433,Z7410,Z3433,Z3433⟩⟩,⟨⟨(R Z1040 u116 116),Z4730,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1925,Z5760,Z1925,Z1925⟩,⟨Z2784,(R Z6787 u116 116),Z2784,Z2784⟩,⟨Z3649,Z7529,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3879,(R Z7731 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u74 Z1350 74),Z5192,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u105 Z2170 105),Z6028,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3054,(R Z6962 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4218,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1533 32),Z5427,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z6344,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u55 Z3222 55),Z7104,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4482,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5585,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),Z6596,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,(R Z7442 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z1114,Z4818,Z1114,Z1114⟩,⟨(R (R Z1974 u70 70) u101 101),Z5794,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u55 Z2846 55),(R Z6812 u116 116),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3719,(R Z7556 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z341,Z4010,Z7760,Z341⟩,⟨(R Z1408 u89 89),Z5267,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2223,(R (R Z6080 u70 70) u116 116),Z2223,Z2223⟩,⟨(R Z3104 u116 116),(R (R Z6993 u70 70) u101 101),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z647,Z4286,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5477,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),Z6391,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7135,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4550,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5679,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3521,(R Z7463 u101 101),Z3521,Z3521⟩⟩,⟨⟨Z1180,Z4901,Z1180,Z1180⟩,⟨Z2021,Z5831,Z2021,Z2021⟩,⟨Z2947,Z6847,Z2947,Z2947⟩,⟨Z3771,(R Z7591 u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z379,Z4078,Z7794,Z379⟩,⟨(R u96 Z1450 96),Z5308,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6134,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,(R (R Z7015 u70 70) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z680,Z4350,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5524,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R Z6494 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3352,(R Z7162 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z999,Z4638,Z999,Z999⟩,⟨Z1848,Z5733,Z1848,Z1848⟩,⟨Z2749,Z6735,Z2749,Z2749⟩,⟨Z3615,Z7492,Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1218 32),Z5058,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z5864,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R Z6886 u70 70),Z2991,Z2991⟩,⟨Z3824,(R Z7618 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3863,(R (R (R Z7706 u89 89) u101 101) u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨(R u9 Z1266 9),Z5161,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2150,Z5980,Z2150,Z2150⟩,⟨Z3031,(R Z6944 u70 70),Z3031,Z3031⟩⟩,⟨⟨(R u75 Z548 75),Z4170,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1515 u89 89),Z5396,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2315,Z6312,Z2315,Z2315⟩,⟨Z3182,(R Z7087 u101 101),Z3182,Z3182⟩⟩,⟨⟨(R u75 Z768 75),Z4430,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1657 96),Z5562,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6552,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3451,(R Z7415 u101 101),Z3451,Z3451⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4767,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1931,Z5767,Z1931,Z1931⟩,⟨(R u55 Z2796 55),(R Z6795 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3660,Z7534,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z310,Z3883,Z7736,Z310⟩,⟨(R Z1355 u89 89),Z5217,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2178 74),(R Z6045 u70 70),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3061,(R Z6968 u70 70),Z3061,Z3061⟩⟩,⟨⟨Z618,Z4238,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5436,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z6348,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u55 Z3229 55),(R Z7119 u89 89),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4502,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5614,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R (R Z6608 u101 101) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R Z7447 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z1143 u85 85),Z4854,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1978,Z5803,Z1978,Z1978⟩,⟨Z2882,(R Z6830 u89 89),Z2882,Z2882⟩,⟨Z3741,Z7564,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4026,Z7767,(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5281,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2227 105),(R Z6100 u70 70),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3109,(R Z6999 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z654,Z4302,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5484,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7140,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z4574,Z967,Z967⟩,⟨Z1820,Z5706,Z1820,Z1820⟩,⟨Z2645,(R Z6717 u70 70),Z2645,Z2645⟩,⟨Z3557,(R Z7474 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4932,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5836,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2958,Z6855,Z2958,Z2958⟩,⟨Z3794,Z7596,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4098,(R (R Z7805 u101 101) u116 116),(R Z400 u70 70)⟩,⟨(R u96 Z1457 96),Z5323,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6146 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3151,(R (R Z7026 u70 70) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R u74 Z703 74),Z4366,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1634 32),Z5531,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),(R Z6499 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3378,Z7170,Z3378,Z3378⟩⟩,⟨⟨Z1014,Z4662,Z1014,Z1014⟩,⟨(R Z1865 u116 116),Z5744,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6740 u101 101),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3619,(R Z7512 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1232 96),Z5069,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z5868,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2995 u121 121),(R Z6891 u70 70),(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z3829,Z7630,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3847,(R (R Z7691 u89 89) u116 116),Z158⟩,⟨(R u96 Z1242 96),Z5100,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R Z5879 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3000,(R Z6898 u70 70),Z3000,Z3000⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4122,(R Z7811 u101 101),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u21 Z1480 21),Z5339,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2274 112),Z6160,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3156 u121 121),(R Z7035 u70 70),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z746 u11 11),Z4386,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1646 96),Z5540,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R (R Z6510 u89 89) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3390,Z7401,Z3390,Z3390⟩⟩,⟨⟨Z1021,Z4690,Z1021,Z1021⟩,⟨(R Z1870 u116 116),Z5749,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2774,Z6747,Z2774,Z2774⟩,⟨Z3637,(R Z7520 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u85 85) u101 101),Z3870,(R (R Z7718 u89 89) u116 116),(R (R (R Z244 u70 70) u85 85) u101 101)⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨(R Z2162 u10 10),Z5996,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,(R Z6950 u70 70),Z3044,Z3044⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4190,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5413,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,(R Z6326 u116 116),Z2331,Z2331⟩,⟨Z3193,Z7094,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4454,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5576,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z6572 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3458,Z7422,Z3458,Z3458⟩⟩,⟨⟨(R u21 Z1099 21),Z4799,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1941,Z5785,Z1941,Z1941⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6801,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3670,(R Z7541 u101 101),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z328,Z3982,(R Z7743 u101 101),Z328⟩,⟨(R u75 Z1394 75),Z5231,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2210 u41 41),(R (R Z6058 u70 70) u89 89),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3078,(R (R (R Z6984 u70 70) u89 89) u101 101),Z3078,Z3078⟩⟩,⟨⟨(R u9 Z625 9),Z4258,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1558 96),Z5456,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6364,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3258 u119 119),(R Z7126 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z927,Z4522,Z927,Z927⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5647,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2553 113),(R Z6656 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R Z7453 u101 101),Z3505,Z3505⟩⟩,⟨⟨Z1148,Z4871,Z1148,Z1148⟩,⟨(R u55 Z1991 55),Z5811,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u49 Z2895 49),(R Z6837 u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3761,(R (R Z7582 u89 89) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z354,Z4046,(R Z7774 u101 101),Z354⟩,⟨(R u32 Z1430 32),Z5292,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2233 75),Z6116,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3118,(R Z7006 u70 70),Z3118,Z3118⟩⟩,⟨⟨(R Z665 u73 73),Z4322,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z5497,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),(R Z6426 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R Z7147 u101 101),Z3326,Z3326⟩⟩,⟨⟨(R Z986 u67 67),Z4606,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1834,Z5721,Z1834,Z1834⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6723 u70 70) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3566,Z7481,Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1203 32),Z5028,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z5849,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2968 u50 50),(R Z6862 u101 101),(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3813,Z7603,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3855,(R Z7696 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1250,Z5114,Z1250,Z1250⟩,⟨(R u105 Z2110 105),Z5942,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3011,(R (R Z6935 u70 70) u89 89),Z3011,Z3011⟩⟩,⟨⟨(R u74 Z504 74),Z4138,(R Z7834 u116 116),(R u74 Z504 74)⟩,⟨Z1485,Z5374,Z1485,Z1485⟩,⟨(R u112 Z2281 112),Z6294,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3164,Z7073,Z3164,Z3164⟩⟩,⟨⟨(R u75 Z761 75),Z4402,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1650 96),Z5548,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R Z6528 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,Z7406,Z3395,Z3395⟩⟩,⟨⟨(R Z1037 u116 116),Z4718,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5757,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2781,Z6783,Z2781,Z2781⟩,⟨Z3644,(R Z7525 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z3876,(R Z7724 u89 89),Z267⟩,⟨(R Z1330 u10 10),Z5186,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u105 Z2167 105),Z6012,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3049 u121 121),(R Z6958 u70 70),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z4206,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1530 32),Z5417,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2340 105),Z6338,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3208,(R Z7099 u101 101),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4470,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1750,Z5582,Z1750,Z1750⟩,⟨(R u112 Z2483 112),Z6584,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3464,(R (R Z7438 u89 89) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u21 Z1104 21),Z4809,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1971 u101 101),Z5791,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u55 Z2841 55),Z6808,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3713,(R Z7552 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z335,Z3998,(R Z7754 u116 116),Z335⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨(R u105 Z2217 105),(R Z6066 u70 70),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3100 u116 116),(R (R Z6990 u70 70) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z634,Z4274,Z634,Z634⟩,⟨Z1570,Z5472,Z1570,Z1570⟩,⟨(R u112 Z2378 112),(R Z6380 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,(R Z7131 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z934 u66 66),Z4538,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3515,Z7459,Z3515,Z3515⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4882,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1996 55),Z5815,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u49 Z2908 49),(R Z6842 u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3765,(R Z7587 u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z360,Z4066,(R Z7786 u116 116),Z360⟩,⟨(R u96 Z1444 96),Z5304,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z6127 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3130 u53 53),(R (R Z7011 u70 70) u101 101),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R Z670 u73 73),Z4338,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z5505,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6440,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,(R Z7158 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z991,Z4626,Z991,Z991⟩,⟨Z1844,Z5728,Z1844,Z1844⟩,⟨(R (R (R Z2731 u85 85) u101 101) u119 119),(R Z6729 u70 70),(R (R (R Z2731 u85 85) u101 101) u119 119),(R (R (R Z2731 u85 85) u101 101) u119 119)⟩,⟨Z3595,Z7488,Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1212 32),Z5053,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z5859,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,(R Z6873 u116 116),Z2985,Z2985⟩,⟨Z3820,(R Z7609 u101 101),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3860,(R Z7702 u89 89),Z186⟩,⟨(R u9 Z1260 9),Z5146,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5957,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3023 u51 51),(R (R Z6940 u70 70) u116 116),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4154,(R Z7841 u116 116),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1508,Z5389,Z1508,Z1508⟩,⟨Z2295,(R Z6307 u89 89),Z2295,Z2295⟩,⟨Z3176,(R Z7084 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z765,Z4418,Z765,Z765⟩,⟨(R u96 Z1654 96),Z5557,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6540 u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,(R Z7412 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z1041 u116 116),Z4751,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1927,Z5764,Z1927,Z1927⟩,⟨Z2785,Z6790,Z2785,Z2785⟩,⟨Z3651,Z7530,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z300,Z3880,(R Z7732 u89 89),Z300⟩,⟨Z1351,Z5203,Z1351,Z1351⟩,⟨(R u105 (R u74 Z2171 74) 105),(R Z6032 u70 70),(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z3055,(R (R Z6963 u70 70) u101 101),Z3055,Z3055⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4222,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1534 32),Z5429,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z6345,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u55 Z3225 55),Z7105,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z883,Z4490,Z883,Z883⟩,⟨(R (R Z1761 u66 66) u97 97),Z5586,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6598,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3489,(R Z7443 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z1134,Z4821,Z1134,Z1134⟩,⟨(R (R Z1975 u70 70) u101 101),Z5795,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u55 Z2847 55),Z6813,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3724,Z7558,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z342,Z4014,Z7761,Z342⟩,⟨Z1413,Z5269,Z1413,Z1413⟩,⟨(R u75 Z2224 75),(R Z6084 u70 70),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3105,(R (R Z6995 u70 70) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z648,Z4290,Z648,Z648⟩,⟨(R u32 Z1575 32),Z5478,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),Z6392,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7136,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4554,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5692,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),Z6708,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R Z7465 u101 101),Z3524,Z3524⟩⟩,⟨⟨Z1191,Z4902,Z1191,Z1191⟩,⟨(R (R Z2024 u101 101) u119 119),Z5832,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2950,(R Z6848 u101 101),Z2950,Z2950⟩,⟨Z3773,Z7592,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z386,Z4082,Z7795,Z386⟩,⟨(R u96 Z1451 96),Z5309,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6136,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,(R (R Z7022 u70 70) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z694 u10 10),Z4354,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1624,Z5526,Z1624,Z1624⟩,⟨(R u112 Z2430 112),(R Z6496 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,Z7164,Z3357,Z3357⟩⟩,⟨⟨Z1002,Z4642,Z1002,Z1002⟩,⟨Z1851,Z5734,Z1851,Z1851⟩,⟨Z2750,(R Z6737 u89 89),Z2750,Z2750⟩,⟨Z3616,(R Z7493 u101 101),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1219 32),Z5062,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z5865,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2992,(R Z6887 u70 70),Z2992,Z2992⟩,⟨Z3825,(R Z7620 u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3864,(R (R Z7707 u89 89) u101 101),(R (R Z190 u66 66) u67 67)⟩,⟨Z1267,Z5163,Z1267,Z1267⟩,⟨Z2153,(R Z5986 u89 89),Z2153,Z2153⟩,⟨Z3032,(R Z6945 u70 70),Z3032,Z3032⟩⟩,⟨⟨(R u75 Z557 75),Z4174,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1516 u85 85),Z5399,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2318 u41 41),Z6314,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3184,(R Z7089 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z774,Z4434,Z774,Z774⟩,⟨(R u96 Z1658 96),Z5563,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6560,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R Z7417 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4769,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1932,Z5773,Z1932,Z1932⟩,⟨(R u55 Z2797 55),Z6796,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3661,Z7536,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z320,Z3885,Z7738,Z320⟩,⟨Z1360,Z5218,Z1360,Z1360⟩,⟨(R u74 Z2180 74),(R Z6046 u70 70),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3066,(R Z6969 u70 70),Z3066,Z3066⟩⟩,⟨⟨(R u9 Z619 9),Z4242,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1548 96),Z5440,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R Z6358 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,(R (R Z7120 u89 89) u101 101),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4506,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5616,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z6612 u101 101),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7448,Z3496,Z3496⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4857,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u55 Z1980 55),Z5805,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z6831 u89 89) u101 101),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z3756,Z7566,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4030,Z7768,(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5283,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6110,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3111,(R Z7000 u70 70),Z3111,Z3111⟩⟩,⟨⟨Z658,Z4306,Z658,Z658⟩,⟨(R u32 Z1581 32),Z5486,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R Z6406 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7142,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z971,Z4578,Z971,Z971⟩,⟨Z1821,Z5707,Z1821,Z1821⟩,⟨Z2646,(R Z6718 u70 70),Z2646,Z2646⟩,⟨Z3559,(R Z7476 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4971,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),Z5837,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2959,(R (R Z6857 u101 101) u116 116),Z2959,Z2959⟩,⟨Z3795,(R Z7597 u101 101),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z401 u70 70),Z4106,(R (R Z7806 u101 101) u116 116),(R Z401 u70 70)⟩,⟨(R u96 Z1458 96),Z5330,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6148 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u121 121),(R Z7028 u70 70),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4370,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1642 32),Z5533,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z6500 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3380,Z7171,Z3380,Z3380⟩⟩,⟨⟨Z1015,Z4666,Z1015,Z1015⟩,⟨Z1866,Z5745,Z1866,Z1866⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6742 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3620,(R Z7513 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1235 96),Z5072,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z5869,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2996 u121 121),(R Z6892 u70 70),(R Z2996 u121 121),(R Z2996 u121 121)⟩,⟨Z3830,Z7631,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37503 ok37503)
