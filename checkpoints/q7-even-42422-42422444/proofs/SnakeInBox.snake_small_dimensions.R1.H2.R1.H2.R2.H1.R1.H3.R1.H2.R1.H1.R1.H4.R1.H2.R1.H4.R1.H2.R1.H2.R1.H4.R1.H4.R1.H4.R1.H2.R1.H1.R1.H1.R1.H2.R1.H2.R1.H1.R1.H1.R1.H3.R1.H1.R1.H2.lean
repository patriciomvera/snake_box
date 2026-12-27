import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22066 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9372080982320913285148) (lf 548869) (lf 548869)) (node (lf 16711622809) (lf 141300532297764) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 130849265975310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359007)) (node (node (lf 14228553880) (lf 7896044228741662457902) (lf 14228553880) (lf 14228553880)) (node (lf 11953868501719538221060) (lf 1157555959272161348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129453998121) (lf 107756703236132) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 30239724216359) (lf 9150666036628746534988) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137731789) (lf 882780298318823432) (lf 129757137731789) (lf 129757137731789)) (node (lf 138555110105268) (lf 1126007667169984550) (lf 138555110105268) (lf 138555110105268)) (lf 3506557)) (node (node (lf 7583703085) (lf 97867339808780) (lf 7583703085) (lf 7583703085)) (node (lf 12544200349672429731908) (lf 882787994900283404) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827243729007) (lf 1071986461069115466) (lf 69827243729007) (lf 69827243729007)) (lf 7526956208386795044880))) (node (node (node (lf 9740205152083120300036) (lf 7600842277067709333544) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8389107741) (lf 141304022384676) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1044932977064558606) (lf 8389369933) (lf 8389369933)) (lf 3195179)) (node (node (lf 117659959279767) (lf 9371927869829187059758) (lf 117659959279767) (lf 117659959279767)) (node (lf 14362984647) (lf 1157562556476244038) (lf 14362984647) (lf 14362984647)) (node (lf 1941613) (lf 1071954575231434788) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 89464347826477860678565896) (lf 9372081014206750490710) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100949364644900102929465358) (lf 882780298319003656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654621749430) (lf 1099009158747635750) (lf 139654621749430) (lf 139654621749430)) (lf 981863889644314640)) (node (node (lf 102816619602099) (lf 137449758998540) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 108856349081612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105593) (lf 7600833256674315042832))) (node (node (node (lf 42334217805837) (lf 9150666016837537234984) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226783) (lf 130849265991713) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1062964968028782606) (lf 6375989279) (lf 6375989279)) (lf 3522875)) (node (node (lf 1794235) (lf 9298140897932261146678) (lf 1794235) (lf 1794235)) (node (lf 128107132035271) (lf 1157554860700041298) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856700463) (lf 1107994367903711268) (lf 62129856700463) (lf 62129856700463)) (lf 3244397)) (node (node (lf 7315234853) (lf 141303753916449) (lf 7315234853) (lf 7315234853)) (node (lf 7583965261) (lf 7748434226463977652232) (lf 7583965261) (lf 7583965261)) (node (lf 9445854497302812360920) (lf 9224263857341322543172) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 819750794189783086)) (node (node (lf 1098981675520925874) (lf 141303082745870) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804116164759) (lf 107757106135052) (lf 135804116164759) (lf 135804116164759)) (lf 3482023) (lf 9372062961325334003728))) (node (node (node (lf 44531361882121) (lf 9298077842039919706156) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105529) (lf 1062947379399721010) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1062931982679572502) (lf 2105567) (lf 2105567)) (lf 3342663)) (node (node (lf 270367) (lf 9298077857433082495048) (lf 270367) (lf 270367)) (node (lf 1486237360290619458) (lf 1157560360539963508) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 132507057856721) (lf 1108015258624950308) (lf 132507057856721) (lf 132507057856721)) (lf 3211639)) (node (node (lf 3154436111) (lf 1044923633363648520) (lf 3154436111) (lf 3154436111)) (node (lf 12470404365078758056002) (lf 9224443968341068857352) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727732084845) (lf 1107994367903744070) (lf 68727732084845) (lf 68727732084845)) (lf 1117005965339246659)) (node (node (lf 1107989974287310998) (lf 1157560354231730198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901657) (lf 1062977062656868364) (lf 8120901657) (lf 8120901657)) (lf 3244303) (lf 6346391615862070296604)))) (node (node (node (node (lf 4630585349) (lf 7600833264370896437278) (lf 4630585349) (lf 4630585349)) (node (lf 4228341811) (lf 17247584292) (lf 4228341811) (lf 4228341811)) (node (lf 14832853203) (lf 97859890626574) (lf 14832853203) (lf 14832853203)) (lf 3195173)) (node (node (lf 47830836387863) (lf 8855337970971087274030) (lf 47830836387863) (lf 47830836387863)) (node (lf 13691846853) (lf 1157562556342026308) (lf 13691846853) (lf 13691846853)) (node (lf 1621357445551554600) (lf 127550328455204) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342675)) (node (node (lf 161631833538599) (lf 9372081008709192351820) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535523139655) (lf 1044909887320080392) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 1071965570347876390) (lf 2023543) (lf 2023543)) (lf 3408255)) (node (node (lf 11879702697) (lf 141300532297740) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 107756703219724) (lf 121510330785989) (lf 121510330785989)) (node (lf 115457138711704186634616894) (lf 8781695129655400267858) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7600761199080276983824))) (node (node (node (lf 110512261243017) (lf 9371765736944066543656) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228341807) (lf 107762944606246) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 945863679390810126) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 84628054252200188107210760) (lf 9372080992216517935150) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57730333745223) (lf 141301337702474) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792233005) (lf 107757106135076) (lf 68726792233005) (lf 68726792233005)) (lf 3539297)) (node (node (lf 1044936280432255112) (lf 9298276025712291807322) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1071978771065200838) (lf 1062924286098178056) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2039929) (lf 8781532982476628590642) (lf 2039929) (lf 2039929)) (lf 1143997876692082712)) (node (node (lf 12483723443) (lf 10804838414) (lf 12483723443) (lf 12483723443)) (node (lf 52232641470535) (lf 130849265991692) (lf 52232641470535) (lf 52232641470535)) (lf 3195139) (lf 7527055287578597376016))) (node (node (node (lf 25840603766799) (lf 9372062974519473537064) (lf 25840603766799) (lf 25840603766799)) (node (lf 499745) (lf 134148203528225) (lf 499745) (lf 499745)) (node (lf 17114587355) (lf 1062977062656868366) (lf 17114587355) (lf 17114587355)) (lf 3440961)) (node (node (lf 10478164998020239958028) (lf 9372080996614564446262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128106595147913) (lf 1157554862176436328) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648386740299874350) (lf 129749620441124) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3260783)) (node (node (lf 59926403915789) (lf 74769005395976) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 945830694042025992) (lf 14027448525) (lf 14027448525)) (node (lf 2056315) (lf 1071964470836281412) (lf 2056315) (lf 2056315)) (lf 927841584031490102)) (node (node (lf 34638307680295) (lf 137449758998542) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 1126007667169984524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761) (lf 7526974227183351070744))) (node (node (node (lf 114910844559497) (lf 9150566939844758159404) (lf 114910844559497) (lf 114910844559497)) (node (lf 9445588753034933305504) (lf 1157560356110778418) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 882787994900414486) (lf 2105565) (lf 2105565)) (lf 3490121)) (node (node (lf 1319071) (lf 9298140907827865796680) (lf 1319071) (lf 1319071)) (node (lf 59928551710789) (lf 74769206706184) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445818464106941382832) (lf 1126035154961088548) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3408249)) (node (node (lf 7449468943) (lf 1157559253780561928) (lf 7449468943) (lf 7449468943)) (node (lf 120410953392339) (lf 97859890429964) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732019261) (lf 8707908146763358076998) (lf 68727732019261) (lf 68727732019261)) (lf 1135023662652096579)) (node (node (lf 3825639465) (lf 17247289380) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 882787994900283406) (lf 14564384921) (lf 14564384921)) (lf 3162391) (lf 7379472334386467536924)))) (node (node (node (node (lf 1122313) (lf 7600977379558972555294) (lf 1122313) (lf 1122313)) (node (lf 12685107379) (lf 127554154201124) (lf 12685107379) (lf 12685107379)) (node (lf 1126021967399051474) (lf 115454224154638) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162407)) (node (node (lf 100615985504407) (lf 8043708253324154880046) (lf 100615985504407) (lf 100615985504407)) (node (lf 12027664488512367419458) (lf 1157540566243360838) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136355549880488) (lf 135247849373732) (lf 136355549880488) (lf 136355549880488)) (lf 3391835)) (node (node (lf 22542605918217) (lf 9372081009808703979598) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 1107960283042791432) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826975031351) (lf 130849266286630) (lf 69826975031351) (lf 69826975031351)) (lf 711647910458277904)) (node (node (lf 11879653521) (lf 141301337702412) (lf 11879653521) (lf 11879653521)) (node (lf 14295916741) (lf 127550328438796) (lf 14295916741) (lf 14295916741)) (node (lf 9445881521099733975230) (lf 9003074085033454960744) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 6346391609265000529936))) (node (node (node (lf 109962438312073) (lf 7600959370658021179432) (lf 109962438312073) (lf 109962438312073)) (node (lf 8523341879) (lf 17247584294) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1126007667169984526) (lf 16980353181) (lf 16980353181)) (lf 3227955)) (node (node (lf 7969822190145161576584) (lf 9372080995515052818484) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729796874249) (lf 130852689133642) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639378441399271468) (lf 1071964470836232228) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3260771)) (node (node (lf 163831125229612) (lf 9372081028500401651824) (lf 163831125229612) (lf 163831125229612)) (node (lf 1071978771065200838) (lf 801715503818391560) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 66528440295513) (lf 945853783786209330) (lf 66528440295513) (lf 66528440295513)) (lf 774711499381112872)) (node (node (lf 64324987412517) (lf 108862456250382) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 882803388063301644) (lf 65426781003799) (lf 65426781003799)) (lf 3260675) (lf 7896044212248988041232))) (node (node (node (lf 1216014782356914191) (lf 8855220876281263800364) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1564833) (lf 882803394304573490) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1126029657402867726) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 52228882882575) (lf 8855419042361449857082) (lf 52228882882575) (lf 52228882882575)) (node (lf 128106595131529) (lf 1157562558757945448) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946257) (lf 137447141359652) (lf 62129856946257) (lf 62129856946257)) (lf 3375473)) (node (node (lf 129754989985965) (lf 141296371286024) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432137) (lf 8560235080896750436360) (lf 14027432137) (lf 14027432137)) (node (lf 69827243499579) (lf 9224317900536851087428) (lf 69827243499579) (lf 69827243499579)) (lf 954873077803057219)) (node (node (lf 65424633258007) (lf 1157532866440626198) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 1071965570347876364) (lf 1777753) (lf 1777753)) (lf 3326217) (lf 7527046284777389129752))) (node (node (node (lf 936845490254913672) (lf 9372062976718496792620) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 680003) (lf 107757106135073) (lf 680003) (lf 680003)) (node (lf 1777825) (lf 801723202010497046) (lf 1777825) (lf 1777825)) (lf 3260747)) (node (node (lf 24741763391493) (lf 9298276015816687157320) (lf 24741763391493) (lf 24741763391493)) (node (lf 59928551661581) (lf 891787497707765768) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 1071954575231434790) (lf 68727597867061) (lf 68727597867061)) (lf 3187075)) (node (node (lf 130854635831471) (lf 17247092748) (lf 130854635831471) (lf 130854635831471)) (node (lf 14631469267) (lf 115454223958028) (lf 14631469267) (lf 14631469267)) (node (lf 114852675792886373586534460) (lf 9224444002425929318470) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1135039055815114819)) (node (node (lf 12416639157) (lf 141299189956644) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 2550431758) (lf 14564270233) (lf 14564270233)) (lf 3408153) (lf 9371765730346996776988)))) (node (node (node (node (lf 22541666230281) (lf 9372080983420424912926) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094124085) (lf 130852689133604) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 137447141064718) (lf 8389369947) (lf 8389369947)) (lf 3309863)) (node (node (lf 100066162573463) (lf 9371873826633658515502) (lf 100066162573463) (lf 100066162573463)) (node (lf 118211393167559) (lf 1071965573770756166) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958125) (lf 97861501337636) (lf 1958125) (lf 1958125)) (lf 3539291)) (node (node (lf 57727112241161) (lf 8855419057754612645974) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556239) (lf 6567716504954852261896) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684415537855774774) (lf 1044950569250865190) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 918813493921603600)) (node (node (lf 32439284441139) (lf 130852689133580) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 135247849357324) (lf 134705007206597) (lf 134705007206597)) (lf 1056889) (lf 6420223621556246741008))) (node (node (node (lf 42333143965709) (lf 9150512894450206359592) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325111) (lf 127554154201126) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 127550328750094) (lf 6376087583) (lf 6376087583)) (lf 3375413)) (node (node (lf 1794205) (lf 9371846809433940754486) (lf 1794205) (lf 1794205)) (node (lf 114912455614661) (lf 141303753916490) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135039063399170220) (lf 945864778902454308) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3211625)) (node (node (lf 1417261) (lf 17247584289) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1071931485487153160) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 8707809056576439468082) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116985074618228776)) (node (node (lf 11363716799950966136868) (lf 115459526115342) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 1044932977064558604) (lf 135804250415303) (lf 135804250415303)) (lf 3326211) (lf 7896125277042280857616))) (node (node (node (lf 26939175854093) (lf 7527109346167288709164) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548449) (lf 97867340005426) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 891795194289356822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162439)) (node (node (lf 86441664369572614550765582) (lf 9372026955618059157562) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443753096) (lf 1157562559026380908) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722695729) (lf 1126015363751493668) (lf 62129722695729) (lf 62129722695729)) (lf 3482023)) (node (node (lf 3288719399) (lf 891801246032773128) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 8707908112678497615880) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936633724986) (lf 1044943972181033030) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1080976068271767619)) (node (node (lf 855785096552530070) (lf 1044923634303172630) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120901717) (lf 1044950569250865164) (lf 8120901717) (lf 8120901717)) (lf 3293453) (lf 9372026936926361485336))) (node (node (node (lf 14295670937) (lf 8855256906177794457646) (lf 14295670937) (lf 14295670937)) (node (lf 46734143692805) (lf 1044942876494856260) (lf 46734143692805) (lf 46734143692805)) (node (lf 2900034) (lf 9224254824853300346902) (lf 2900034) (lf 2900034)) (lf 3457357)) (node (node (lf 1315079681447624741) (lf 8855365009061525962828) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130306960629957) (lf 1125974681820692488) (lf 130306960629957) (lf 130306960629957)) (node (lf 1675405039931916340) (lf 1062957271447273510) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3309947)) (node (node (lf 15973466287) (lf 10804822028) (lf 15973466287) (lf 15973466287)) (node (lf 51132995625029) (lf 134148203331596) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445872513900345131196) (lf 1098993765584617546) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 5756068777307456864272)) (node (node (lf 12416622761) (lf 141300398063652) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 4966350862) (lf 52232909905995) (lf 52232909905995)) (lf 3375389) (lf 8855401011470265925660))))) (node (node (node (node (node (lf 17314627588) (lf 6346436652957855711262) (lf 17314627588) (lf 17314627588)) (node (lf 1531963) (lf 4966350881) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625001034) (lf 134148203511822) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3408159)) (node (node (lf 14228553884) (lf 8855274920576303972398) (lf 14228553884) (lf 14228553884)) (node (lf 11953868503918561476612) (lf 1157559257807093828) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500509225) (lf 108856349081636) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 1324087980348211239) (lf 9298239989218691383372) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129757137707204) (lf 891787497707782152) (lf 129757137707204) (lf 129757137707204)) (node (lf 136355885252788) (lf 945864778902454310) (lf 136355885252788) (lf 136355885252788)) (lf 3539325)) (node (node (lf 3288670225) (lf 107762944606220) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262711230532) (lf 82468338319372) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827243728991) (lf 1108015258624950346) (lf 69827243728991) (lf 69827243728991)) (lf 5829873768000938803216))) (node (node (node (lf 92919001391241) (lf 8855220874082240544808) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685058221) (lf 97859890626593) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1062947375842476046) (lf 8389369885) (lf 8389369885)) (lf 3244331)) (node (node (lf 1253401) (lf 9150666020136072118318) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 115454224449569) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 1107983372787269668) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)) (node (node (lf 128104984289417) (lf 9150666044325327929434) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929432590) (lf 891787497707962376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136356019486902) (lf 882803388466102322) (lf 136356019486902) (lf 136356019486902)) (lf 1080943082922860560)) (node (node (lf 102266796671155) (lf 141304022384652) (lf 102266796671155) (lf 102266796671155)) (node (lf 1761367) (lf 4966367244) (lf 1761367) (lf 1761367)) (lf 2105585) (lf 7895981161854204739600))) (node (node (node (lf 9887797112474236461060) (lf 9298239969427482083368) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 17114325151) (lf 130852689133606) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1071972167417741326) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 119859250970780) (lf 9298239977124063477814) (lf 119859250970780) (lf 119859250970780)) (node (lf 114912455614601) (lf 1157555960211685458) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438094895) (lf 1126008766681628708) (lf 69826438094895) (lf 69826438094895)) (lf 3309933)) (node (node (lf 4094009357) (lf 141304022384673) (lf 4094009357) (lf 4094009357)) (node (lf 7583965257) (lf 882780298721918984) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302812229816) (lf 945863679390859332) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116988373153112110)) (node (node (lf 1499191) (lf 130852689133582) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 945863679390810124) (lf 135804653068487) (lf 135804653068487)) (lf 3514795) (lf 9372080975723843518480))) (node (node (node (lf 82209907429036952849072140) (lf 9371864818334892130348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1450145) (lf 1157554858552557618) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 1071939182068531222) (lf 1826977) (lf 1826977)) (lf 3375433)) (node (node (lf 270365) (lf 8855365006862502707272) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 1157562559563251828) (lf 1679437) (lf 1679437)) (node (lf 9445818464107210014928) (lf 1126029657402867748) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3252619)) (node (node (lf 7449468967) (lf 1157552656710696968) (lf 7449468967) (lf 7449468967)) (node (lf 1522263958689046594) (lf 82464848592908) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727732084829) (lf 1126008766681661510) (lf 68727732084829) (lf 68727732084829)) (lf 1135020364117164099)) (node (node (lf 1107989974220161174) (lf 2550431777) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 1071984262045827084) (lf 14564384981) (lf 14564384981)) (lf 3293455) (lf 7526983236581629083676)))) (node (node (node (node (lf 2483134469) (lf 7379481342685233922078) (lf 2483134469) (lf 2483134469)) (node (lf 8254906427) (lf 115459526115364) (lf 8254906427) (lf 8254906427)) (node (lf 138003676356819) (lf 107756703236110) (lf 138003676356819) (lf 138003676356819)) (lf 3227941)) (node (node (lf 47832447000599) (lf 9150485876150976970798) (lf 47832447000599) (lf 47832447000599)) (node (lf 14228717765) (lf 108862456283206) (lf 14228717765) (lf 14228717765)) (node (lf 1621361843598065704) (lf 129749620146212) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375445)) (node (node (lf 1384489) (lf 9150666037728258162766) (lf 1384489) (lf 1384489)) (node (lf 61028331806795) (lf 1062924286097997832) (lf 61028331806795) (lf 61028331806795)) (node (lf 69827109511255) (lf 115454224449574) (lf 69827109511255) (lf 69827109511255)) (lf 3506559)) (node (node (lf 11879702673) (lf 10805133324) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 108856349065228) (lf 134705007206611) (lf 134705007206611)) (node (lf 115457138711704186097745982) (lf 9003056058540317540434) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7895909104260166680592))) (node (node (node (lf 92369178460297) (lf 8043618178033072422952) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228341791) (lf 141300398063654) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1044942872669356046) (lf 16980353237) (lf 16980353237)) (lf 3359023)) (node (node (lf 10330573028833030774792) (lf 9371765743541136310324) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259986953) (lf 127554154201162) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441600868428) (lf 945863679390810148) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3162467)) (node (node (lf 1044936280432255112) (lf 9372063002007264231514) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 122059751022790) (lf 1071931485487136776) (lf 122059751022790) (lf 122059751022790)) (node (lf 66528440393833) (lf 9224254840246463135794) (lf 66528440393833) (lf 66528440393833)) (lf 756691603313459230)) (node (node (lf 12483739827) (lf 17247289358) (lf 12483739827) (lf 12483739827)) (node (lf 65427317907539) (lf 134148203528204) (lf 65427317907539) (lf 65427317907539)) (lf 3219847) (lf 7600842263873569800208))) (node (node (node (lf 43432789811215) (lf 9372080988917983051816) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 141303619682342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 1071984262045827086) (lf 14967038159) (lf 14967038159)) (lf 3473729)) (node (node (lf 1810589) (lf 8043681238323460374586) (lf 1810589) (lf 1810589)) (node (lf 128107132035269) (lf 1157555961688080488) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144046262788145326) (lf 130849266286628) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3285391)) (node (node (lf 12617908397) (lf 88519812956168) (lf 12617908397) (lf 12617908397)) (node (lf 14027448521) (lf 1044909887320571912) (lf 14027448521) (lf 14027448521)) (node (lf 69827377979483) (lf 1098986069003157572) (lf 69827377979483) (lf 69827377979483)) (lf 1116992771199623222)) (node (node (lf 65425170161715) (lf 141304022384654) (lf 65425170161715) (lf 65425170161715)) (node (lf 8191327264458147414166) (lf 108856617779212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529) (lf 6198817661073102192664))) (node (node (node (lf 96767761850504) (lf 9150666019036560490540) (lf 96767761850504) (lf 96767761850504)) (node (lf 565315) (lf 1157562555134066738) (lf 565315) (lf 565315)) (node (lf 1810593) (lf 82468338450454) (lf 1810593) (lf 1810593)) (lf 3162443)) (node (node (lf 1319069) (lf 9371927884122838220872) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 74769340923912) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818463007429755056) (lf 882803388063301670) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3424633)) (node (node (lf 61026049777679) (lf 1157560353292206088) (lf 61026049777679) (lf 61026049777679)) (node (lf 119861130461395) (lf 107756703039500) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329366109) (lf 9003056051943247773766) (lf 68727329366109) (lf 68727329366109)) (lf 1117012562409111619)) (node (node (lf 8120639541) (lf 97859890610209) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 1062931982679457806) (lf 14564368585) (lf 14564368585)) (lf 3211543) (lf 7600833263271384809500)))) (node (node (node (node (lf 22541129293829) (lf 7896134291938117009438) (lf 22541129293829) (lf 22541129293829)) (node (lf 12819325107) (lf 141302814277668) (lf 12819325107) (lf 12819325107)) (node (lf 1810525) (lf 127550328455182) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 118208171548823) (lf 8855364992568851546158) (lf 118208171548823) (lf 118208171548823)) (node (lf 1468216364308684866) (lf 1044943976006484038) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 131957033337000) (lf 137447141064740) (lf 131957033337000) (lf 131957033337000)) (lf 3440987)) (node (node (lf 57727112241189) (lf 9298239993616737894484) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 1125974681820708872) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537923154006) (lf 134148203823142) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 756683906732064784)) (node (node (lf 16174686377) (lf 141302814277644) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 129749620129804) (lf 16443416787) (lf 16443416787)) (node (lf 2105473) (lf 9224435013918372233320) (lf 2105473) (lf 2105473)) (lf 7379409277394614468624))) (node (node (node (lf 24740152582149) (lf 8855337967672552390696) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243487) (lf 115459526115366) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1062958370958917646) (lf 1826911) (lf 1826911)) (lf 3277107)) (node (node (lf 1302685) (lf 8043618185729653817398) (lf 1302685) (lf 1302685)) (node (lf 99135754527527676485877828) (lf 141303216980042) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177933) (lf 1107993268392067108) (lf 16175177933) (lf 16175177933)) (lf 3309923)) (node (node (lf 19998818348) (lf 9372081032898448162936) (lf 19998818348) (lf 19998818348)) (node (lf 130856783569094) (lf 882780298319020040) (lf 130856783569094) (lf 130856783569094)) (node (lf 66528440295481) (lf 1044932977064755250) (lf 66528440295481) (lf 66528440295481)) (lf 918826688061136936)) (node (node (lf 64325255864357) (lf 141300532297742) (lf 64325255864357) (lf 64325255864357)) (node (lf 65427317907479) (lf 891810587452260364) (lf 65427317907479) (lf 65427317907479)) (lf 3285391) (lf 7527172381168909221904))) (node (node (node (lf 1216014783430656015) (lf 9297942734051098345516) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 2105535) (lf 1157532868319674418) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 82465922514966) (lf 778329) (lf 778329)) (lf 3178821)) (node (node (lf 10551960966121102950414) (lf 9150566947541339553850) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 8560262142083443769540) (lf 1157555961956515948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856913489) (lf 1044950569250865188) (lf 62129856913489) (lf 62129856913489)) (lf 3408241)) (node (node (lf 15839232173) (lf 801729253485199368) (lf 15839232173) (lf 15839232173)) (node (lf 16174948557) (lf 8707809033486695284744) (lf 16174948557) (lf 16174948557)) (node (lf 1702429936701104218) (lf 8781695121958818873412) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 1117002666804314179)) (node (node (lf 65425170161703) (lf 88520752971798) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401685) (lf 1126008766681628684) (lf 5973401685) (lf 5973401685)) (lf 3178765) (lf 7600842268271616311320))) (node (node (node (lf 936845490254913672) (lf 9372080991117006307372) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1613893) (lf 107762944655428) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 882787995303313430) (lf 2105553) (lf 2105553)) (lf 3293515)) (node (node (lf 29139809902597) (lf 9372062992111659581512) (lf 29139809902597) (lf 29139809902597)) (node (lf 59929625468941) (lf 74771756843016) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528305913909) (lf 891820483057057830) (lf 66528305913909) (lf 66528305913909)) (lf 3219847)) (node (node (lf 15973351599) (lf 88520752545804) (lf 15973351599) (lf 15973351599)) (node (lf 14631485651) (lf 127550328258572) (lf 14631485651) (lf 14631485651)) (node (lf 139105067245789) (lf 1044950569250865226) (lf 139105067245789) (lf 139105067245789)) (lf 1144046255204073539)) (node (node (lf 12416639145) (lf 107756703219745) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 97859890610190) (lf 16711884953) (lf 16711884953)) (lf 3424537) (lf 7527109337371195686940)))) (node (node (node (node (lf 40133852274697) (lf 7527046293573482151976) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107771) (lf 130850541649956) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 882803388063301646) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 117658348617879) (lf 9150548926545760272430) (lf 117658348617879) (lf 117658348617879)) (node (lf 117661570236615) (lf 1157555959406379078) (lf 117661570236615) (lf 117661570236615)) (node (lf 2056429) (lf 945853783786012708) (lf 2056429) (lf 2056429)) (lf 3318163)) (node (node (lf 57727112224777) (lf 9298239994716249522262) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 9076473698983914684424) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672215) (lf 1071972167417741350) (lf 140204444672215) (lf 140204444672215)) (lf 927820693310562320)) (node (node (lf 168228903354419) (lf 141303216979980) (lf 168228903354419) (lf 168228903354419)) (node (lf 14832804037) (lf 137447141048332) (lf 14832804037) (lf 14832804037)) (lf 1056881) (lf 6420241635954756255760))) (node (node (node (lf 42334217707533) (lf 9371873823335123632168) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292335) (lf 127552006717478) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 129749620441102) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 1532063) (lf 9371864823832450269238) (lf 1532063) (lf 1532063)) (node (lf 119310502125765) (lf 137449758998602) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1044943972181000228) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 3288702989) (lf 141302814277665) (lf 3288702989) (lf 3288702989)) (node (lf 7583965263) (lf 1125974681820905480) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 8707908135768241799218) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134999473396146216)) (node (node (lf 12416622771) (lf 127550328414222) (lf 12416622771) (lf 12416622771)) (node (lf 122609976631495) (lf 1062947375842476044) (lf 122609976631495) (lf 122609976631495)) (lf 3350935) (lf 7896134284241535614992))) (node (node (node (lf 44531361898509) (lf 7527172396562072010796) (lf 44531361898509) (lf 44531361898509)) (node (lf 2105533) (lf 141299190153266) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 82468338434070) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 14966579351) (lf 9298276008120105762874) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 1157559260625666158) (lf 50033081294923) (lf 50033081294923)) (node (lf 111225898279995991998988336) (lf 1071984262045827108) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3506545)) (node (node (lf 3288719375) (lf 88519813447688) (lf 3288719375) (lf 3288719375)) (node (lf 16174948497) (lf 8781695088973470040072) (lf 16174948497) (lf 16174948497)) (node (lf 17114833147) (lf 1062958370958950470) (lf 17114833147) (lf 17114833147)) (lf 1117004865827602499)) (node (node (lf 1107989974287311026) (lf 1157552657650221078) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5973385241) (lf 1062964968028782604) (lf 5973385241) (lf 5973385241)) (lf 3326221) (lf 9372062965723380514840))) (node (node (node (lf 14295670941) (lf 9150404811357684154414) (lf 14295670941) (lf 14295670941)) (node (lf 46734412128261) (lf 1062957275004371012) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 945838390623420438) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 1315075283132653572) (lf 9298086866831360507980) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1062970472298815684) (lf 74769206722568) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1675407238955171892) (lf 1071964470836232230) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3391869)) (node (node (lf 3288719405) (lf 17247272972) (lf 3288719405) (lf 3288719405)) (node (lf 64327672045651) (lf 137447140868108) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445872513900345000124) (lf 1108000964973576266) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6198790635077291409424)) (node (node (lf 12416622745) (lf 108856349065249) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195859) (lf 115454224138254) (lf 67626341195859) (lf 67626341195859)) (lf 3391773) (lf 8855419025868775440412))))) (node (node (node (node (node (lf 872488965) (lf 6420241643651337650206) (lf 872488965) (lf 872488965)) (node (lf 4094124083) (lf 10805133348) (lf 4094124083) (lf 4094124083)) (node (lf 12765696389844770185298) (lf 135247849357326) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3522847)) (node (node (lf 116560313417880) (lf 9371783754641110941742) (lf 116560313417880) (lf 116560313417880)) (node (lf 117111747322053) (lf 1157560357318737988) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098120) (lf 4966367268) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277139)) (node (node (lf 161631296618535) (lf 9372026965513663807564) (lf 161631296618535) (lf 161631296618535)) (node (lf 1062970472298815684) (lf 74771756859400) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 138554908508340) (lf 1044943972181000230) (lf 138554908508340) (lf 138554908508340)) (lf 3359103)) (node (node (lf 7583703081) (lf 141300398063628) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 2550431756) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975227967) (lf 1126029657402867786) (lf 69826975227967) (lf 69826975227967)) (lf 6420169578360718196752))) (node (node (node (lf 110511187435657) (lf 9150368779262130241576) (lf 110511187435657) (lf 110511187435657)) (node (lf 16980091061) (lf 97865192325158) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 891820483057057806) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 48929945346057) (lf 9298239972726016966702) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259987013) (lf 115459526115402) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 1125997771565187108) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)) (node (node (lf 101166882300040) (lf 9298239996915272777818) (lf 101166882300040) (lf 101166882300040)) (node (lf 131405666967751) (lf 74771757039624) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144050661371592886) (lf 7748515314347014651954) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1116971880478695440)) (node (node (lf 102266796671155) (lf 10804822030) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426915254355) (lf 115454224154636) (lf 65426915254355) (lf 65426915254355)) (lf 3162371) (lf 8043555114444149587984))) (node (node (node (lf 9887797121270329483268) (lf 9372026945722454507560) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 516153) (lf 130850541649958) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 1098993765584617486) (lf 14967070935) (lf 14967070935)) (lf 3375425)) (node (node (lf 1286173) (lf 9372026953419035902006) (lf 1286173) (lf 1286173)) (node (lf 128107668906183) (lf 1157560358258262098) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648386740367253550) (lf 115454224449572) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3211631)) (node (node (lf 7315365933) (lf 88519812939784) (lf 7315365933) (lf 7315365933)) (node (lf 5436416017) (lf 7748524298456525225992) (lf 5436416017) (lf 5436416017)) (node (lf 9445854497302006923448) (lf 1044942872669405252) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1080962874132160564)) (node (node (lf 65424767508531) (lf 141303216979982) (lf 65424767508531) (lf 65424767508531)) (node (lf 122609976533143) (lf 1044942872669356044) (lf 122609976533143) (lf 122609976533143)) (lf 3547567) (lf 6198808653873847435288))) (node (node (node (lf 82209907429036952849072136) (lf 8855364991469339918380) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105521) (lf 1157555958064201778) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1107967979624366102) (lf 1810649) (lf 1810649)) (lf 3424585)) (node (node (lf 270361) (lf 9150512912042392404040) (lf 270361) (lf 270361)) (node (lf 59928820162635) (lf 1157562559697469558) (lf 59928820162635) (lf 59928820162635)) (node (lf 9445818464107210014896) (lf 1108016358136594468) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3277175)) (node (node (lf 4228243471) (lf 1157554855733985288) (lf 4228243471) (lf 4228243471)) (node (lf 1522266157712302146) (lf 2416033804) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727732084797) (lf 8707809067571555745862) (lf 68727732084797) (lf 68727732084797)) (lf 1080980466318344259)) (node (node (lf 3825655861) (lf 10804838436) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1126029657402867724) (lf 14564384969) (lf 14564384969)) (lf 3440913) (lf 7600770212876601507868)))) (node (node (node (node (lf 4630618117) (lf 7896044219945569435678) (lf 4630618117) (lf 4630618117)) (node (lf 8254873651) (lf 141301337702436) (lf 8254873651) (lf 8254873651)) (node (lf 14967070931) (lf 108856349081614) (lf 14967070931) (lf 14967070931)) (lf 3309861)) (node (node (lf 1252047979033067543) (lf 9371846805035894243374) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 14228750533) (lf 141300532330566) (lf 14228750533) (lf 14228750533)) (node (lf 132506789159081) (lf 130849265991716) (lf 132506789159081) (lf 132506789159081)) (lf 3391829)) (node (node (lf 26940786663461) (lf 9298239990318203011150) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523139599) (lf 1071931485486956552) (lf 44535523139599) (lf 44535523139599)) (node (lf 69827109511223) (lf 127550328750118) (lf 69827109511223) (lf 69827109511223)) (lf 3539327)) (node (node (lf 16174686383) (lf 17247584268) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 4966350860) (lf 14832804051) (lf 14832804051)) (node (lf 115457138711701987074490430) (lf 9224416987425234813010) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9371648630159615164432))) (node (node (node (lf 109961364504713) (lf 9297996775047603634216) (lf 109961364504713) (lf 109961364504713)) (node (lf 8523341883) (lf 141300532297766) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1062957271447273486) (lf 16980353229) (lf 16980353229)) (lf 3162419)) (node (node (lf 10268893321) (lf 9372026952319524274228) (lf 10268893321) (lf 10268893321)) (node (lf 57730333745221) (lf 141302814277706) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639378441600868396) (lf 1044942872669356068) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3195235)) (node (node (lf 3959808045) (lf 9298276037806919712880) (lf 3959808045) (lf 3959808045)) (node (lf 130855844044998) (lf 1107960283042971656) (lf 130855844044998) (lf 130855844044998)) (node (lf 66528440393817) (lf 891810587720859698) (lf 66528440393817) (lf 66528440393817)) (lf 819741998096760862)) (node (node (lf 1482805) (lf 97867339808782) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 135247849373708) (lf 65426781003847) (lf 65426781003847)) (lf 3227907) (lf 9371765723749927010320))) (node (node (node (lf 43433863553039) (lf 7527055302971760164908) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 141303753916454) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1099005860212703246) (lf 17114587351) (lf 17114587351)) (lf 3506497)) (node (node (lf 1302559) (lf 8855392020763685584954) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 1157559260223012968) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 134148203823140) (lf 1974385) (lf 1974385)) (lf 3309935)) (node (node (lf 129754989985965) (lf 88519813136392) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948559) (lf 1062924286098489352) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979451) (lf 1107993268392116292) (lf 69827377979451) (lf 69827377979451)) (lf 1144014369366499382)) (node (node (lf 30239992635415) (lf 88520752660502) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 945864778902454284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913) (lf 6346436649659320827928))) (node (node (node (lf 114359947894920) (lf 9372026947921477763116) (lf 114359947894920) (lf 114359947894920)) (node (lf 581699) (lf 891820489163980868) (lf 581699) (lf 581699)) (node (lf 1777873) (lf 1071939182068547606) (lf 1777873) (lf 1777873)) (lf 3195211)) (node (node (lf 1319065) (lf 9298239987019668127816) (lf 1319065) (lf 1319065)) (node (lf 59929625469003) (lf 801715503818178568) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007157) (lf 891810587452260390) (lf 2007157) (lf 2007157)) (lf 3449251)) (node (node (lf 91277957943850287122137102) (lf 1157562552315494408) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119861130461395) (lf 108856348885004) (lf 119861130461395) (lf 119861130461395)) (node (lf 114852675792889672658288700) (lf 9224416980828165046342) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1135026961187029059)) (node (node (lf 8120639529) (lf 97867339808804) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 1071939182068416526) (lf 16711885013) (lf 16711885013)) (lf 3277079) (lf 7527055294175667142684)))) (node (node (node (node (lf 40133315338245) (lf 9372026940224896368670) (lf 40133315338245) (lf 40133315338245)) (node (lf 16845856947) (lf 141303082745892) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 129749620146190) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 118209782161559) (lf 9150512897748741242926) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762355195970) (lf 1157552660871446598) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136355079848104) (lf 882803388063301668) (lf 136355079848104) (lf 136355079848104)) (lf 3473755)) (node (node (lf 26940786663433) (lf 9372026969911710318676) (lf 26940786663433) (lf 26940786663433)) (node (lf 61029271330891) (lf 675614713312362504) (lf 61029271330891) (lf 61029271330891)) (node (lf 1684415537923153974) (lf 135247849668646) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 819734301515366416)) (node (node (lf 16174686353) (lf 129753177489420) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771141) (lf 130849265975308) (lf 134704738771141) (lf 134704738771141)) (lf 1056895) (lf 7526983229984559317008))) (node (node (node (lf 42332338626565) (lf 9371846801737359360040) (lf 42332338626565) (lf 42332338626565)) (node (lf 8523341871) (lf 141301337702438) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 1071965570347876366) (lf 6376087631) (lf 6376087631)) (lf 3309875)) (node (node (lf 12550660253) (lf 9150422830154240180278) (lf 12550660253) (lf 12550660253)) (node (lf 99135164195684672269221896) (lf 141303619682378) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980484301) (lf 1126007667169984548) (lf 16980484301) (lf 16980484301)) (lf 3342691)) (node (node (lf 19998916652) (lf 10805583886) (lf 19998916652) (lf 19998916652)) (node (lf 1712209) (lf 945830694041731080) (lf 1712209) (lf 1712209)) (node (lf 66528306077785) (lf 1062947375842672690) (lf 66528306077785) (lf 66528306077785)) (lf 927833887450095656)) (node (node (lf 64325524299813) (lf 10805133326) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426780905495) (lf 97861501337612) (lf 65426780905495) (lf 65426780905495)) (lf 3293443) (lf 7600959357463881646096))) (node (node (node (lf 1216014783430770703) (lf 9371729710346070769708) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548473) (lf 891810593559330866) (lf 1548473) (lf 1548473)) (node (lf 778273) (lf 801723200399769622) (lf 778273) (lf 778273)) (lf 3293509)) (node (node (lf 10551960982613844549654) (lf 9371927876426256826426) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 7969930299079227113608) (lf 1157559260491448428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856913457) (lf 1062964968028782628) (lf 62129856913457) (lf 62129856913457)) (lf 3441009)) (node (node (lf 129754989985965) (lf 882794046778015752) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432081) (lf 8781596009781667708936) (lf 14027432081) (lf 14027432081)) (node (lf 1702429936701104186) (lf 9224480030123436720196) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 1135017065582231619)) (node (node (lf 65424633159703) (lf 141297311105046) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 115454224449548) (lf 8120901719) (lf 8120901719)) (lf 3195149) (lf 9371765728147973521432))) (node (node (node (lf 12147990681) (lf 7600878309163263246382) (lf 12147990681) (lf 12147990681)) (node (lf 46734412161093) (lf 107760797171780) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 8781532967083465801750) (lf 1712289) (lf 1712289)) (lf 3342667)) (node (node (lf 29140078338053) (lf 9372081006510169096264) (lf 29140078338053) (lf 29140078338053)) (node (lf 100344827939109294114947140) (lf 945830694041518088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329169461) (lf 107757106135078) (lf 68727329169461) (lf 68727329169461)) (lf 3244411)) (node (node (lf 130854635831471) (lf 141297310679052) (lf 130854635831471) (lf 130854635831471)) (node (lf 1744981) (lf 129749619949580) (lf 1744981) (lf 1744981)) (node (lf 139104664527069) (lf 1062964968028782666) (lf 139104664527069) (lf 139104664527069)) (lf 1135043453861691459)) (node (node (lf 12416639129) (lf 107762944606244) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 107756703219726) (lf 1794139) (lf 1794139)) (lf 3473689) (lf 7527172387765978988572)))) (node (node (node (node (lf 40134926016521) (lf 6715398561528040243240) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107765) (lf 141303216980004) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 97861501337614) (lf 8389369941) (lf 8389369941)) (lf 3424553)) (node (node (lf 117659959230615) (lf 9371909855430677545006) (lf 117659959230615) (lf 117659959230615)) (node (lf 13826064583) (lf 1157559257941311558) (lf 13826064583) (lf 13826064583)) (node (lf 2056431) (lf 1044932977064558628) (lf 2056431) (lf 2056431)) (lf 3375457)) (node (node (lf 57728185999369) (lf 9372026971011221946454) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465414) (lf 74769341120520) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140204310192311) (lf 1071984262045827110) (lf 140204310192311) (lf 140204310192311)) (lf 954842291477438480)) (node (node (lf 168229171789875) (lf 141303619682316) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443482325) (lf 97859890626572) (lf 16443482325) (lf 16443482325)) (lf 2105599) (lf 7379472327789397770256))) (node (node (node (lf 42333143932933) (lf 9298140890235679752232) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819292319) (lf 141302814277670) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 130849266286606) (lf 6376054815) (lf 6376054815)) (lf 3359035)) (node (node (lf 1794207) (lf 9371900852629469298742) (lf 1794207) (lf 1794207)) (node (lf 128106595147973) (lf 141304022384714) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574799) (lf 1062958370958917668) (lf 69826572574799) (lf 69826572574799)) (lf 3342697)) (node (node (lf 7315267629) (lf 141303082745889) (lf 7315267629) (lf 7315267629)) (node (lf 5436465169) (lf 7231925392399170682888) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 891820483325509700) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1116987273641484332)) (node (node (lf 12685058227) (lf 127554154201102) (lf 12685058227) (lf 12685058227)) (node (lf 135804116164807) (lf 1125997771565187084) (lf 135804116164807) (lf 135804116164807)) (lf 3416479) (lf 9371873810140984098832))) (node (node (node (lf 26939175854089) (lf 7600977387255553949740) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515697) (lf 1157540564901183538) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 945838390623109142) (lf 1827033) (lf 1827033)) (lf 3227975)) (node (node (lf 999903581619609750) (lf 9372062984415078187066) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1486230763086635074) (lf 1157560360137310318) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 111225898279995991730552880) (lf 1126027458379579428) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178869)) (node (node (lf 7449485359) (lf 945844441561317384) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 9003056017858387312648) (lf 1728595) (lf 1728595)) (node (lf 1144052860663316666) (lf 1071965570347909190) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 1135019264605519939)) (node (node (lf 9076653869361651925142) (lf 1157555956185153558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 1071972167417741324) (lf 8120901705) (lf 8120901705)) (lf 3162383) (lf 9372080980121890029592))) (node (node (node (lf 12080873624) (lf 9371765740242601426990) (lf 12080873624) (lf 12080873624)) (node (lf 11953868503918762827842) (lf 1157554859760517188) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 66528037642313) (lf 1071939182068842518) (lf 66528037642313) (lf 66528037642313)) (lf 3408207)) (node (node (lf 1315079681179164676) (lf 8855401037858544992332) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 120960239378628) (lf 74769340940296) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104664330421) (lf 1098986069003108390) (lf 139104664330421) (lf 139104664330421)) (lf 3416479)) (node (node (lf 3288719401) (lf 10804838412) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158341) (lf 82465788182540) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513899808129212) (lf 1126015363751493706) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 6346364587667236257808)) (node (node (lf 16711622837) (lf 108862456250404) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195851) (lf 127550328438798) (lf 67626341195851) (lf 67626341195851)) (lf 3440925) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 2483101701) (lf 7527046288075924013086) (lf 2483101701) (lf 2483101701)) (node (lf 8254890043) (lf 8657649700) (lf 8254890043) (lf 8254890043)) (node (lf 138003542139091) (lf 137447141048334) (lf 138003542139091) (lf 138003542139091)) (lf 3178789)) (node (node (lf 1237015) (lf 7600959373956556062766) (lf 1237015) (lf 1237015)) (node (lf 116561924391109) (lf 1126007669787672644) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621361844068098088) (lf 115454224154660) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293523)) (node (node (lf 161631833489447) (lf 9298276018015710412876) (lf 161631833489447) (lf 161631833489447)) (node (lf 1695823) (lf 945830694041534472) (lf 1695823) (lf 1695823)) (node (lf 1135043461982617780) (lf 1062958370958917670) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3383707)) (node (node (lf 7583703057) (lf 108862456250380) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 97859890610188) (lf 14564368595) (lf 14564368595)) (node (lf 115457138711704186634747998) (lf 8707908153360427843666) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 7379400270195359711248))) (node (node (node (lf 110512261177481) (lf 9371729708147047514152) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091053) (lf 107756703236129) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 107757106135054) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 10330573028833030774806) (lf 9372062977818008420398) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 40136939708425) (lf 115457378631754) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 891820483057057828) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)) (node (node (lf 127555698294953) (lf 9372026973210245202010) (lf 127555698294953) (lf 127555698294953)) (node (lf 131406606491847) (lf 945830694041714696) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654554370230) (lf 8560172053591711318066) (lf 139654554370230) (lf 139654554370230)) (lf 1143993478645571600)) (node (node (lf 12215287987) (lf 17247272974) (lf 12215287987) (lf 12215287987)) (node (lf 48934106488855) (lf 129749620146188) (lf 48934106488855) (lf 48934106488855)) (lf 3187075) (lf 7379481334988652527632))) (node (node (node (lf 9887797121271134789636) (lf 9298275998224501112872) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 516145) (lf 141303216980006) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 1126015363751493646) (lf 14967070927) (lf 14967070927)) (lf 3408193)) (node (node (lf 1279072875734892573) (lf 9372062982216054931510) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 119310502125705) (lf 1157562557281550418) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648379043718479918) (lf 127550328750116) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3244399)) (node (node (lf 7315234829) (lf 141296371073032) (lf 7315234829) (lf 7315234829)) (node (lf 7583965201) (lf 8781541966586139164680) (lf 7583965201) (lf 7583965201)) (node (lf 9445854496202495295672) (lf 1062957271447322692) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1135006070465912884)) (node (node (lf 65424767508519) (lf 141303619682318) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1071964470836232204) (lf 135804116066455) (lf 135804116066455)) (lf 3383707) (lf 6346382606463792283672))) (node (node (node (lf 82209907429036952849055752) (lf 9371873825534146887724) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105505) (lf 1157559256599134258) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 1125982378402283542) (lf 1810641) (lf 1810641)) (lf 3457353)) (node (node (lf 270353) (lf 9371873840927309676616) (lf 270353) (lf 270353)) (node (lf 51132458688581) (lf 74767730311176) (lf 51132458688581) (lf 51132458688581)) (node (lf 9445818464107209818288) (lf 1126030756914511908) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342711)) (node (node (lf 7449600047) (lf 1157555955245629448) (lf 7449600047) (lf 7449600047)) (node (lf 1522266157846519874) (lf 2550251532) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727732019293) (lf 8781596043866528170054) (lf 68727732019293) (lf 68727732019293)) (lf 1117009263874179139)) (node (node (lf 8120639543) (lf 8657354788) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 82465788182542) (lf 16711885015) (lf 16711885015)) (lf 3490065) (lf 6420241642551826022428)))) (node (node (node (node (lf 4630814725) (lf 7600959365160463040542) (lf 4630814725) (lf 4630814725)) (node (lf 11585104751533025091634) (lf 127550328438817) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119123) (lf 4966367246) (lf 16846119123) (lf 16846119123)) (lf 3326245)) (node (node (lf 1252047979033116695) (lf 7896134300734210031662) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1630279) (lf 945864784204152902) (lf 1630279) (lf 1630279)) (node (lf 136355549880520) (lf 134148203528228) (lf 136355549880520) (lf 136355549880520)) (lf 3424597)) (node (node (lf 31338833174565) (lf 9372062995410194464846) (lf 31338833174565) (lf 31338833174565)) (node (lf 52232104534087) (lf 1098953083653832712) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528440148023) (lf 129749620441126) (lf 66528440148023) (lf 66528440148023)) (lf 684626312694005776)) (node (node (lf 11879686313) (lf 115459526115340) (lf 11879686313) (lf 11879686313)) (node (lf 134704470319301) (lf 115454224138252) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445881521099734106334) (lf 9224435001823744327762) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 6198817656675055681552))) (node (node (node (lf 109962438246537) (lf 9371783751342576058408) (lf 109962438246537) (lf 109962438246537)) (node (lf 4228309023) (lf 10805133350) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1071964470836232206) (lf 14832738461) (lf 14832738461)) (lf 3195187)) (node (node (lf 12416393353) (lf 9372062981116543303732) (lf 12416393353) (lf 12416393353)) (node (lf 57729259970569) (lf 141303082745930) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639371844329504812) (lf 1062957271447273508) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3228003)) (node (node (lf 163831125229612) (lf 9372063014101892137072) (lf 163831125229612) (lf 163831125229612)) (node (lf 130856783577295) (lf 1125974681820889096) (lf 130856783577295) (lf 130856783577295)) (node (lf 66528440393785) (lf 8707755013380910923826) (lf 66528440393785) (lf 66528440393785)) (lf 1116979577060089886)) (node (node (lf 31339638579237) (lf 107762944606222) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 137447141064716) (lf 47834326425623) (lf 47834326425623)) (lf 3252619) (lf 7527109330774125920272))) (node (node (node (lf 43433863667727) (lf 7600842279266732589100) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 141304022384678) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 1126027458379579406) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 34636696838159) (lf 8855401027962940342330) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107668906181) (lf 1157560359734657128) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946281) (lf 135247849668644) (lf 62129856946281) (lf 62129856946281)) (lf 3342703)) (node (node (lf 15839133869) (lf 88519813152776) (lf 15839133869) (lf 15839133869)) (node (lf 14027448465) (lf 1071931485487448072) (lf 14027448465) (lf 14027448465)) (node (lf 68727731871803) (lf 1126007667170033732) (lf 68727731871803) (lf 68727731871803)) (lf 1144016568389754938)) (node (node (lf 65424633258023) (lf 882794047717539862) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 1044943972181000204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449) (lf 6420223625954293252120))) (node (node (node (lf 114361021759633) (lf 9298276000423524368428) (lf 114361021759633) (lf 114361021759633)) (node (lf 614467) (lf 1157533969039278148) (lf 614467) (lf 614467)) (node (lf 2105561) (lf 7231925400095752077334) (lf 2105561) (lf 2105561)) (lf 3244363)) (node (node (lf 1319057) (lf 9372026963314640552008) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 882780298318807048) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 945853783786012710) (lf 68727597867093) (lf 68727597867093)) (lf 3506553)) (node (node (lf 12752126127) (lf 10804641804) (lf 12752126127) (lf 12752126127)) (node (lf 14363033811) (lf 4966170636) (lf 14363033811) (lf 14363033811)) (node (lf 114852675792889672121417788) (lf 9224434995226674561094) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1117024657037197379)) (node (node (lf 8120639513) (lf 97865192325156) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 1125982378402168846) (lf 16711885001) (lf 16711885001)) (lf 3326231) (lf 7600842270470639566876)))) (node (node (node (node (lf 40134925950981) (lf 9372062969021915398174) (lf 40134925950981) (lf 40134925950981)) (node (lf 1126004373065261234) (lf 130849265975329) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869901) (lf 130849265991694) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 118209782210711) (lf 9298086850338686091310) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468220762757849154) (lf 1157554859894734918) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1117024664621220008) (lf 891810587452260388) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490139)) (node (node (lf 31338833174537) (lf 9372081013107238862932) (lf 31338833174537) (lf 31338833174537)) (node (lf 52232104534031) (lf 675614713446580232) (lf 52232104534031) (lf 52232104534031)) (node (lf 1684412239320891446) (lf 137447141359654) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 900799095143686160)) (node (node (lf 1466419) (lf 141303082745868) (lf 1466419) (lf 1466419)) (node (lf 14564368581) (lf 134148203511820) (lf 14564368581) (lf 14564368581)) (lf 1056893) (lf 6346436645261274316816))) (node (node (node (lf 24740957921293) (lf 8855364989270316662824) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341855) (lf 127550328455201) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 115454224449550) (lf 8523604059) (lf 8523604059)) (lf 3326259)) (node (node (lf 1532061) (lf 9297996782744185028662) (lf 1532061) (lf 1532061)) (node (lf 99135754527527676485877768) (lf 135250735710282) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906480301) (lf 108856617779236) (lf 15906480301) (lf 15906480301)) (lf 3178857)) (node (node (lf 19998916654) (lf 141300398063649) (lf 19998916654) (lf 19998916654)) (node (lf 5436465229) (lf 1062924286098194440) (lf 5436465229) (lf 5436465229)) (node (lf 66528306077753) (lf 8560235103986494619698) (lf 66528306077753) (lf 66528306077753)) (lf 981877083783847976)) (node (node (lf 11363716799950966136882) (lf 17247584270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 945853783786012684) (lf 119311441748167) (lf 119311441748167)) (lf 3318163) (lf 7600977371862391160848))) (node (node (node (lf 9346855575561) (lf 9371765739143089799212) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548465) (lf 1157533967831318578) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 882787994900398102) (lf 729169) (lf 729169)) (lf 3342661)) (node (node (lf 10551960982613844549646) (lf 9298239979323086733370) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8560262142083443769480) (lf 1157560360003092588) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722695761) (lf 1071972167417741348) (lf 62129722695761) (lf 62129722695761)) (lf 3457393)) (node (node (lf 1433647) (lf 1157532865501102088) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 9224317867551502254088) (lf 16174948553) (lf 16174948553)) (node (lf 1702428837122097210) (lf 945864778902487110) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1144024264971190339)) (node (node (lf 135801968418967) (lf 945844442500841494) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385289) (lf 129749620441100) (lf 5973385289) (lf 5973385289)) (lf 3244301) (lf 9371873814539030609944))) (node (node (node (lf 14295474329) (lf 7896026214343152943150) (lf 14295474329) (lf 14295474329)) (node (lf 42336097181701) (lf 141300398112836) (lf 42336097181701) (lf 42336097181701)) (node (lf 9445732885817342951584) (lf 9076680872263355498518) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440973)) (node (node (lf 10773132750418941878276) (lf 7896134317226884448332) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 130306155323589) (lf 1062924286097981448) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675407239156768852) (lf 945863679390810150) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3277179)) (node (node (lf 130854635831471) (lf 2416189452) (lf 130854635831471) (lf 130854635831471)) (node (lf 48933972369477) (lf 130849265795084) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445872513900345131228) (lf 1071972167417741386) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1144050653250650179)) (node (node (lf 16711622839) (lf 107760797122596) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 108856349065230) (lf 51133398278219) (lf 51133398278219)) (lf 3490073) (lf 7600977378459460927516)))) (node (node (node (node (lf 40134926082057) (lf 7379481348182792060968) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009373) (lf 141303753916452) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 945853783786012686) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 963870386419859607) (lf 8855419035764380090414) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14362935495) (lf 1126008769299300422) (lf 14362935495) (lf 14362935495)) (node (lf 16779165932) (lf 1062947375842476068) (lf 16779165932) (lf 16779165932)) (lf 3408225)) (node (node (lf 89464347826477860678582280) (lf 9372062999808240975958) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100948774286038799349235726) (lf 801715503818375176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654621749462) (lf 1071986461069115430) (lf 139654621749462) (lf 139654621749462)) (lf 963849490866397200)) (node (node (lf 168229171806259) (lf 141303753916428) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443416773) (lf 107756703236108) (lf 16443416773) (lf 16443416773)) (lf 2105597) (lf 7527046280379342618640))) (node (node (node (lf 42334217674757) (lf 9371927866530652176424) (lf 42334217674757) (lf 42334217674757)) (node (lf 17114325175) (lf 141303082745894) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 1044950569250865166) (lf 8523604047) (lf 8523604047)) (lf 3391803)) (node (node (lf 14698373279) (lf 9371909859828724056118) (lf 14698373279) (lf 14698373279)) (node (lf 110514274869385) (lf 1157552661676752978) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 1071965570347876388) (lf 69826572574767) (lf 69826572574767)) (lf 3178861)) (node (node (lf 3020201997) (lf 141303216980001) (lf 3020201997) (lf 3020201997)) (node (lf 5436448841) (lf 801715505429102600) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554793) (lf 8781541999571487998020) (lf 136905775554793) (lf 136905775554793)) (lf 1135001672419401772)) (node (node (lf 16443154611) (lf 141302814277646) (lf 16443154611) (lf 16443154611)) (node (lf 118211661586583) (lf 891820483057057804) (lf 118211661586583) (lf 118211661586583)) (lf 3449251) (lf 9372026932528314974224))) (node (node (node (lf 44531361898505) (lf 9150503889449974857772) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515681) (lf 1157552659529269298) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1044917583901655062) (lf 1827025) (lf 1827025)) (lf 3293511)) (node (node (lf 1318945) (lf 8855355999663247949896) (lf 1318945) (lf 1318945)) (node (lf 1486237360156401730) (lf 1157562559160598638) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 111225898279994892218925104) (lf 1071986461069115428) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3162487)) (node (node (lf 4228243495) (lf 1157540562082611208) (lf 4228243495) (lf 4228243495)) (node (lf 50033618231379) (lf 9224416946743304585224) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 1098987168514785350) (lf 2072701) (lf 2072701)) (lf 1144026463994478659)) (node (node (lf 1107986675685277846) (lf 1157559254720086038) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 5973286937) (lf 1126015363751493644) (lf 5973286937) (lf 5973286937)) (lf 3211535) (lf 6198817663272125448220))) (node (node (node (lf 14228357272) (lf 7600896323561772761134) (lf 14228357272) (lf 14228357272)) (node (lf 11953832472922519257092) (lf 1071964470836232225) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 97859890626596) (lf 66528037642281) (lf 66528037642281)) (lf 3457359)) (node (node (lf 1315079681447600132) (lf 8855419052257054507084) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 129756332400836) (lf 801715503818194952) (lf 129756332400836) (lf 129756332400836)) (node (lf 138555110105300) (lf 1107993268392067110) (lf 138555110105300) (lf 138555110105300)) (lf 3441021)) (node (node (lf 7583703087) (lf 17247289356) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400632900) (lf 82465922400268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089087) (lf 1062977062656868426) (lf 2089087) (lf 2089087)) (lf 6420151563962208682000)) (node (node (lf 16711622825) (lf 108860308766756) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694859) (lf 129749620129806) (lf 67626072694859) (lf 67626072694859)) (lf 3490077) (lf 9372062967922403770396))))))
set_option maxRecDepth 524288 in
private def p22066 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168c2d0848e8a77128c13a8a7c8153167429d88bb01520044239826704ca01cc3a687ac8a7714ec3f8882915aa11cc23486eb117f16842cf84fe90531fc42ce85a1118e167c464847308d213bc45e86eb850a0c12054c59d0b42231c2d188c504ca0984054847b08fe20a4095859d0b4623142d088c7015211fc41480270f5a1bac45d874d8b3a168c462859f1192128c3f8826504b6265c01d815110ad1bae3f8847308d20c02033c0670cb317942df85f3015514ee2ce85a3118a167c29d88c8815316742cf88c90b462314054853b894a215c1e7c7f10243099412d815481531fc42ce85a1118e168c462859f1192164c4b28ac905a222fc74c86d50b7e1bac1e780a9117a13bc1ec853c815316742d088c70fe225941e78ac905920b442d188c5117e3a6436a85bf0c3a29f454b82a30e9a0dd405483d507c21f5401488290242003c14a82811b8a19621e7c1ed03de20a401487d481531fc44b28ac905a216742d188c5117e3a6436a85bf0dd617cc49e85a1118e167c46485930a7a14ec27883cf115602a47464e998fe216742d188c50b2611cc23484df06823a5e18288ba917f06140c38829004e1eb21e7c0870a121fc42ce846f08c22b241648a97079e0ed445f4e95815617c42de85fb018d3a4e0c3834709bd3a4611084230a7a15c43748e8f8dfa1bea746c0790fa93a2e239826704ca01ca743c5a10b46124271bce37020d21f630686558d3619523f8c5a30b42167c239846904ca096c0a584b905fa1fc41cf84fe8fe321f42ce85a1118e167c464847304ce099413084ef09e222f4455807900f61f543f880e503de0f842118221018e17ec2de85f101560044743807302561eb400c88289d1309fc329c4790ca61bc43554e878b3a1684463859f1192168c239846904ca096c0a584b9091e0bf414284ff117a13bc43e4e85932e04fc50a487d949616741328253138e05bc0b0887c9d0708540d54e8184de0b7273fcad302c628fa73ecaa106222b7a701c20d1c051a1600186850d9616c273dc2eb027e015c3cf45c98de21722714ce090211186e30d8e29052916ae0e685aa9b7b0efc15045af8c4616bc3578dbc9cf311841954e6b88b239ac1c14e7388b21624382869c831308ec0c4816e9cdb111c7398e6c89d7168c1ab84ea930b260c4c282689cef0a1421482fc9ceb168c2754e73884a109c1464da388f2368c0994e71899e131a736c34b1cda11da737c1a1042d203e14f832a9017203c026804b1015203e4078049110d39b615d832a8d5317143544e6b8d3e39a637e868c8d4b170c35284589ccf0794288824b0b1a1914382c7070e0939861cf81c08bd739842f5463b92f625e41344223831e088c0a545fd81da398c2378268837303240dc85fd0dda18ea3e5c0e901da1f2a732c6cb0c49374e16e8dd302690fc607683f10161398e07680b09cc31bcc33646818d02184a72fc66f0d05397602a85e10cb9396e6ce866c8bc31b8c2f04e598e0e18f22c6c5950b19395e37e85fa8c97166c26e824b0dae1b643254e558b2e166c2564e5387220dc2728c6e30de9393e15e829a9c9b1b4433dc7070cf5392e30f86bf8de21afa724cdd31ba9391e70481049c8b1ab423c45ed8d9617b2721c5a30b3e167448884bf12193906239826704ca01ba71fce230525197e34d865e9c7b377417045ad8b5a000a71dc2e11ba604da2ddc61b06ce16ec3444e3982c204da71bcdef0c2138d61838dbe8c5316ec3144e338c4e38c600185b78b6e16d2717cdc7052538b62dd861a9c57186c14b8e298b761982710c2711c41177e37985de9c4f09b41898dbe8b5716ac0844e2584da168c2d0848f09220a8c0858293020a388e32f869b0c31388614b83671c3f196c340c6f30d0119be371866e9c3b0a0c32985a70b4b16940014e1b801e03fa70cc00b01fd182e31180fb0b5e182a70bc27106fa381a307c5bb0c1d385613883649c2737bc30f4db3800636cc07f45b3833e16cc3194e118d361a1a707c6cb0d0938360b181328b6716cc358827108f1382e0818e0988f2184c37986ac9c0f0d94702c6850b6637c2701c27106ce067c700c6870d3618d26ffc16b021137f60e78df29bf7044c0834df9839e378623c8de1033d16ae30985ab0c5e067a6fbcd9d0c5d37d60cd862f0b56184c0834df3839a27826f8c6b108f118b63168def8de2181a6f6cdeb1bc211e26f5c1b10339174e37885d29bd309bc6e64de79b4219ba6f2c5a10b3e0e4c27f4de388f206746f0c6b11bbf1b2c31942df85be3776001866f0dc616b26edc3910519376613782e31b99375e28888a69bab09bc16f4dbf9b960b82429c5a30b3e36fc4294dd38c4e374634d86729b9f09bc1748dcd9b960b7a424c6210b56184c08248418b4616842ce8849108212fc4124dcb9b5219ba6e4c1c30211371e6d7866c9b8b1bc43294dc38b4216741de851e9b8311cc23083bf065e0a826dfc5a30b3e129c25488a490a7214c25188509b7b09bc23c4dbb84de168c2ce889f114212f41704db98b42167c6dbc1bf0a0136d60018db38c0e1bc42d24db18d5a36be379865a9b5b11e46d181369b571b8c3114da98b5e369e35784789b4b147c0eb83ca9b47188c6d0c6e30d5d367e3108d9d8de6184a6cdc26d04de2a326ccc16315950d8613883609b2f0d0c0c2848109b936561328261024d) (ReplayFast.packedGroup 6 0x3141ee88ef07aa247422985f10fb61f640f586470c06167c498822101c6164c4ba8093012a2054054822f049603640c1805d108a00a44a341b98d3e180c2cf859d0b4624c421180e30b4224bc2c9847304ce099428780a90122205421e845901a6016c03787be818b16742d085a3125e07ac2cf893109e2164c374853d0be21f6c3ec81b90b3e16742d189310b4224bc27881ad018a277c28387ff81ee0f6e1cf80b4818b11ec2ce85a10b4624bc0d680c508e6099c1328261015a01cc3df803910c60f6c239846f05b20a1404141b988f616742d085a3125e07ac2cf893109e20884211826504c225d40dc80ad128e04ac08d88448fb707ac07183e1014d1f062d0859f071e13fa37fc5a30b3a11cc73c84ca80cf0394033469d922a01ec456468d8b3e16742d189310b4224bc27784f1122a01e4456460182d2291a2dfc5bf0b8e0a942fccd991479171e5168163153516fe540816314550f6e09583da8adf0bf425c44df890237ca22bca95155a0c44565441d8b8603942fb80aa87b7168c2ce83db08fa3a5a1edc5a30b3a3984477424986ea01fa012c025016a274205ec5c50d3102d6239846905f900961ba85a10b3a11cc13382650516092405a80e501ce1f6c3e0802500e502d62d0859d04920dd4145841d08e611bc2308261016a114c22b83d307b6247c3ed84df0796398c01283710f8202f405c80c1102e1ffc46e832b04560884063890f0bf2012c2e3860101ad137e2ce85a10b4624bc2c9847308de099c1328087015a0254049807305ae02a440b87c108f608bc0c384df01aa0fee36882dd8e0e180205ac5a10b3a09242d1892f04e610742c9847308c20b7405a83fb0ade11621fdc2490b42167423984610b7e24ac05e881708820fea2dfc5a10b3a11cc230843507f515be19d83fb8656243a05ac41d0b4216742c9846f08d2118434e869f0d42171c2de85bf0c0217ec34686fb0be60e0c1c0856f09ea0d742a488af082224ac2a7835f07f62374063891f0ffe02d41e58075102e021c3ed80d5048a029a16ec5a10b3a088410d87ff016e2372124c37505160a8c4e8827305c610742d0859f0b2613bc1ec83830d1a1a3c2de85bf0d3e1bfc2b8824909fe366c2c98a9d156a27c471782dc93e30c24187845893a30dd414689d08b4f169c30349d181ee167c2d184b910c616842ce847308c2126419489f109de13d448788af149627445378a81062229da525c5a30b42088c24849f188e61184194859d08de2a745418adb156a09d418888e705a6292c0b18e2493a316842ce847308de09cc13a82d311e518be31789658de61b8207bc0f7117d2416329800d132d23162d0859f0b3a147c29085010746070c0d683630fe338040cd46538ca60a022d3c5a70fa905562d0859d02a9170634283628b6316c400140f79b7203dc2e087f110db16842ce85208fe3218c36b8e9b0fe117062d0859d04c2094c0ec81db02ab0f1c28f40f7872622f443185a30b42167c2ce847308de11844b282a305a636e407b851f0a42140448284910796070c04b81ad02160554090878d147e37d4531415588d2118412d82530936085c20880c281ef36e445e815507260dd443185a30b42167c237846104c2094c1e481db01522854462886d13a21fc425c85c1027206b4248810b01ee27c46fe89e8942b02b404e49d18b4616842ce8de692cb22f40aa89650b8121b6529886d150925962d185a104ca098403c8031091e049a463ca9715820eb456b486d83a227420aac86312ca168c2d08491091e0a8c36b81551d3629f23c6c5a30b3e167443688c712610556132810b10c616842cf859d08e6099c28084ff120a06b41ba807302aa28544cb80f7008200ec3c6487d87fe380a07bc26b001e03dc43e82808fe3298c56b826104a61fc24b2c8630dae3a3474d896482ab3a6425181549d37167c2ce8e990946129c09088729d33168c2cf859d12620484436496588e611bc16c85a30b4216744b28ac9125e23bc74bc48310893a36132826102552596239846f05b216842ce8ac914fa25941578e6111e53a2e54282e91571398623f883480ef16842cf807700ea141a6f9c01d12c5379e4e384a3125e143c48e49c78b42167c2ce89330a1e2482482c5a10b3e140403d84fe918f129c43941558b3e16742d1893108e6099c132825b00e605543e188730076129c4cb486d8b46167443648c594d237cc526486d894612a443648bd873e0a3245dc26104b6398245cc2d10511218e132859d0dae167c48485a3120a096c0aa8863094a3a12455c1111479215e6d884788373038c0dc482987c202aa3f8ca3f03b6073c05447d58d5611e23d6c4791bce0b723a6c057138d1b5e2cf85a3079e12e236ac87d01f517062d0859f0a0114ee2e086d6879f099412d814a860b1b6433340a98b4616842cf859d0b26232446288c7015222e41a183dd08fa0c143ea80e503de0f3c42b8181094a137c36a85bf0be602ac2ce83050faa02a445c801100363a2c3d643058fe2099412d8155060a14ec2ce85a3118a168446387f10b3e232442b84a515aa13c441443058b461684054848f0b3a168c46285a1118e02a445c847d0fe2167c464847308d22b2425188bb0e9a0c12414c07911551d361cf853b81520a2c2ce88bd08d211cc3f8859d0b3e23242d188c5015222e429d8e968dd7)) (q (ReplayFast.packedGroup 6 0x1d416480710f861184130825301ba20640258911053206e404581e1119101d62cf859d0b4224cc00d807508fe365442540758b3e16741328261142601d44b1812b1156212a03ac01d0046167c2d1847308d2099412d82bf018a052c17e84b915910076011828f0b3e16742d08933003623d41a1847d07ba007415b86670db217d4375893b00ea1f740f780aa80eb16742cf80cf1162006c2d0893311ea11f400e86eb1276258c1a183dd00460a3c15b86650dda1a842c9826708c2094c056807900ea03744ed891710022064068841f08b1033e00e801b0b3e16742d0893311ea11f43758963127601645668a1306860f74011828f056e199c36c85f50cd21a9c326859304ce11cc230826504a607ac0da80ab0fba02b406e89db1032033c037824b030e1f0a00ec59f0b3a23d42d085a304ce11cc1328261002201c43e1801d1096123c09540e5857a1baa069ce09020d032635a847880cf255c02c89690b3e1674237846912be0e841be8916804716742cf847304ca099c01180710f8603242d185a104c2049424840238b3e16742d0893300360044011847d08fe23d442580f70052009c3ee87c303de0f841a38067003616742cf85a11266008c23e88f508fe212c01387c3068e00a43ee83e103de0394239846f08f60b4c07b801108c202ac2f986ed0bca01940c1807f065602cc06989108307167c2ce826504b60a14484803b029621ca011c59f0b3a168449980230306008c111859d0b3e39043e180e70022061435385f70b4224cc0f6884b005220a43ee41ed82163a1a0c2c59d0b3e39043e18023030a03dc00d85930db6137425d81ec830b167c2ce801b04ce11cc132834700de1f0a07bc01b0b3e16740c281871096009c3e140238b3e1674011824701ed07b6239846104ca094c0f642478146091a011c023048f390401640238b3e1674230825304ce037440c80e1003623d41a180110b4616842c98223092e008c3e18187048e01942f386a70db60cc42508e928663269c2cf859d024221cc0a089c0848f167c2ce826504a608be024816f1151088e2cf859d08c211cc4df8223152907b6198817703d9088e556832b062624420f6c59f0b3a244400d88a90982167c2ce89110b4622a4265804d1389079e36d86a70bcd06e62d0859d0a3d060e0f681ef109600a43ee40f7815a1f7206cc39f0515034e02588188193006c2cf859d08e611bc132826102560b5c42584df11e9031e1df809a81730afc144408b8b3e16744e3808b124102d635385fe812b0afc018408b8116278203bc5c50c0900be15f802e80bb006c2d0859d11ba11fc417405988e611a407b82fd004b0e7c45f401b8b461674239826704ca006c3fe805900ba01dc07b8025016a01bc039c2bf00590096234859d0b46017407b859f126211cc06280b506020e7c012891480bb16742d1801b0ffa01742cf8931016e031405c88d915aa249c2a7849b15c5016602e805900e6267202cc0590b3e168404a83db0a0d02562ce85a300361ff403d88be80e716742d1847304ca099c03987bf00ba1d344b440598b3a168c239826504ce01cc3df805d01ee016202ec59d0b46006c3fe859f1262168449784ef09e21a7202cc9690e9a267200dc59f0b3a168c49885a1125e11cc133826504c2096c1298059010e025403985fd0f7e1f6400d88630072251c00c884501ee267427888ad044612e43c68996803716742d085a3125e0994129825b04c2016404380950bfa1f640f783e108e6099c03987bf0b3e24c4110842300ba13bc48a8e7711de006c063405d819211cc2348301094216742d085a3125e0994129825b04c2016404380950bfa1f640f783e104ce01cc3df859f1262164c4b48e9100320172064c47308d20bf418084a10b3a16842d1892f04ca094c12d826100b2021c04a85fd0fb207bc1f0826700e61efc2cf89310442108c071859308de118427687c10ae21bec2de869f0dd214e428483cd123a0ec41d9899112be018422c40958b3e16742d189310442108c2d0892f002202543ec83e10191031e0718e94812b167c2ce85a31262088421180e30b2611cc234826504b61a3406385ff0b861c042b884a10129032607181ef1d290316250847308d2099412d809582a20c043c6886280b301642de85fb0b3a168c2cf89310442108c02fc0e3018d016e07180c880b316742d180e30b4224bc2f880590fb20f840f780a680b316742d18059115a16842cf805b0d1a01e427f89de80b716742d1847304ce099402d87bf015a01ca02dc59d0b42168c4978095123a0f5434f86030b3e24c421180e30b26031412281e7015202440568815087a116406c805f00b6251a062c6e90b3a168c2d0892f012a24741ea869f0c06167c498842301c6164c34680ad0a72143c0548091102a10f422c81b901a6017c4a340958b3a168c02c88ad0dd2191c2cf89310442038c2d0892f0b2611cc13382650126025440a80a903ce08bc125868d015a01e403989150f7e0f640c1853d00bb211423d8e8c80b3191c30185f10b3e16742d189310442038c2d0892f0b2611cc133826509e207ac3ed87d9018a114c1ea83d907ba247448a88ef048e024c04a8815015208bc125806f0f7e016402e42478ffe277a02cc5a30b3a11bc13082470306016442280d9005220540498e6280bb16742d185a1125e) (q (ReplayFast.packedGroup 6 0x151e2d085468a8b16842a245438b42150a2a0c5a10a8116462ce85908b1f16742c7457d8b3e15f22bcc59f0af115de2cf85768b6b31b450a8b38823f28dc51d811f04961924376861c86cb067c33d813486670bb42da41af828209bc23c86b10d9618cc0cd81af0362127413784790d621b2c319819b035a1abc37186c10d661a6c34386730d5a1bcc3708de104120814690833306c6145c1ba85290a050cce5228a4107560e9419983f7182e056c12585b50c9e12c432887030ad90cce13783651baa0ccc20d815b0b6b0b8c17282e90b6a17d612584590d52193a2daca27117a29221c1c147170906de24e8c8c82070bbc5c2409d836e040c6988d33193234d41388113028211e435686b30d561bcc34d86f10c261a1c3038dfb01f603e40e181d5000e06b46388b3f015a027404083a306ea0d8a081c1cf070616d42fa8d751ae60504089880102060004308c6590c2116d61c181cf0bea33121c1c1cf0b6a0e0c6ba8d730282044c36380011c6e03ea1c1c1cf04e20e0a2dac16117f106de137812d036e34ec64f81131c8e058461141b784de06dc69b8c9b0226050423c86ab0de2181c07d800b176d06de13781b70b6a05046d145b584de27ac4f784790d5e1b8c3118133026e04f40a285b503a6071c32245b584de38a20dbc26f02be205c0a084790d5a1acc35786ab0de61a6c37186f10c261ae437085b50d0e188c30381351032071c08080fb01f2003c005800717720864137866306ce0fe410786410c7a1944383870d0c7206dc29584870a26166c2c54663875a0e94287848b090e0d0c15a86630e0e18f410748199bf6206400146458496083c72c86449033002c5dc481782c22fca40ac645049520060898e0a8fff092c328864e8d8f073c08980d28d17067c09b867b9cca18ca096c26f08f21ab43798613039e37e433d812d021119ee13781cf08f21abc37186230cf604cc0b0849d180119ee137838388f21ab435986b10de61a6c36586130b6a18cc083819b01e6000a199c26f1baa0d9c1708333066e0eac1d683230cf61a2a199c26f1baa0d9c1b282ed05d20e941c1432d88f23684363424f9a0a133c68341798666117c196417382e6093c0bc407584da01d2315c6d10e0e18aa3e1c5a10b3a11bc23087c28ffb16842ce801b121e11f447347dd84da215a3edca65039e2b723ecc5a10b3a148428f81c3074613f22f1c69b0bc51f0e6d285208f7f2a6c2678a968f6b14ac28b45bd8b4616f43da848308fe238a3dac5a30b42242c24088e48f1b21d42d0859d1132143444a46e58d961b9237bc6cb0ded1d362d185a11042225423f88928df7006c487847f107517c62d085f08b7b168c2d085bc8d8b2a843628ae48d6b1ba435a8a9a8be317c42f9882508fa207a37ac5a30b3e224c25288968c03058430046eb84da0a5c6d786208dd30c6418d8a8c8d8b0eb456346b586262aca32dc6f30cb60a4e13682928d4f16842ce801b125611fc41f44dd89ba116c2cf80a909ba153446046a18b46167c00d89250a9a234234ec6670cb91a5e34b86a70e1513f613684fc8d1b168c2ce81ea8cd309b471f81088c07180c32e46678dc61b1a32cc6f10c0e03ea323c5591b521bd22f8c5a30b4217c230dca4714ca07344ee4605821216de00185b70c31180e37186c7099117fe23c80030b6e1aca2fec90f112a12fc48545fb860e17de0ab84ca89df168c2d0859f09dd17d61388e288be711fc240888a8be3228c41184831111179e13682970bcb000c32d86f30b51171670283668b8709bc2cf859d1132225c2a6854b1c7516f641b883908fa20c22bdc163149d15c62c084c8830b16842ce81848adf168c2d08895112611f44434185830a15bc286850b10ed15be2ce85a1030a02a4287889c8a7b38cc09b45078de61b1227ece2b021113c65708ac50f822a12277c92d1086120c47644df947e2b5c0e78a6289bb167c05488b30a9622da22dc5510a9e0072229cad306222a5a21ec5af02690f6e2ce801d1142153c44243d990a212f442743d58b3a219c23984690602168c42e8865109e12fc1d043cd85de051c15b43b39336051c56943a193360bbc569433193460bbc56c42b79c9204d2133c4c30982006a123c26f1b9508be3d487b7009e1e52111c4791b620a4a0f6c8630b46167c47c84bd10ba129447d41eb910e239c25f88e28373202c3da418590f6375c44d418386920caa07bc351084e11da067c59b09b903161ac806e817b13f4215857a8163116c22f830081570f94225834b08ed029e06a8405017a1812049c39306e102460af864a80eb186c083402381ce07bc1f0865900c900762cf859d0b4224cc00d826504c2008c00e807501ca26fc23e847f11ea212c045c2bf025501d600e80c51382019e2d1859f08e611a4132825b029615ba00ec0230b3e16742d0826708e611bc1328261003a01d416480710f86019c058808b012602444648525138e25ac02b899e8117008c00e80750592099c2ce859f08e6099403887c304a608bc40c40678b3a167c239826504ce008c00e8075059201c43e182bd04c21f74045806700320494425408b8b3e16742d089330fba0f840f78023003a01d4164801b08e6099413380710f860d1c0c380e708f6164c230808b010e36f405385f70d4e1b6c26e84bb065d022e2ce859f08e609941338023003a) (ReplayFast.packedGroup 6 0x9bc23c8dd1061609bc6d386411b5639144b284a10a92336c04e812d1d06070c5ca814705de1a4409a84d908a90b960e5826f074611e46e8868f1729072e1ae826f0a92050472284791b4e1f546d789651c2236ac3208def026604d40b1815f02b20f5c1fb853305ca11ec29d8295052e0a8c19c830f039612bc25880cf04361b443828e590b16083c0e785188a772d1c16888308a67050413783d71b4e36ac099816302c20eb461a43f782221b621ebc26f08f237441ae82e506170af414e8307060b072c74042e5828209bc6d38dab0266058c3ea8def1c8a36742508549013a20dc35c853a82db05a4099411d893a05b4646811d19060c4413784791ba2040c74042b586920a2208ec49d02da3234182828f04e609bc23c811d0e06322208ec49d191a09bc23c8dd10a6638446d386411b563914283863d13ce278c26782e507ae0ad4127813d028a3a046ea830b07ee0472299c3f9062a0b821ebc531090a0f5c1b14305851e279c4f1827304de0e8c1d283ab10f6322472284791b4e18f42838dd11b561904176824f899e0ad4172813d028a093a176ce8106322fc2127c2ed049d0b960b3858509890ad62678135026612b4257822902ba108410d824f85ca04762fa84590a660c142428487023a0ad20b6c26f028218ac72284791b4e36bc6e88e111b56190409a81330452093c23d816d02660eb468481691819093e0a0826f1b4e36ac099864108f237447228daf0942025412788b105de22fc5d0424f894202541d6824e8c5709bc45688b282db22bc684836711823a042578801061205fc067862b02d923060e582db05460a4245fc311052d22de1888290916711e44598703857a0a741838702916705041378da71b5604cc32084791ba2128404a88af915e22c674084c1095d22be13784791c22207a34dc0071c61093e0a0826f1b4e1904250824f0d3612ba456c3a302821284137887b053e025415f8da70faa36ac6f7813302d2304c3788afc91570fdc445810891530754084489d9b8e0b8244dc1610211045e17682e511160424083815f022e17d2445c1d3038e17d2443c65108b121ee15e829e84f3391423c8daf1c220d8c7188279052921de42b829490e70b6c1b347ad84de0ba43d6485184de1c0c23c484b8926123c0ff884587ce150a37ec2a305921bf458e47039ba2384474082e30e060a1a369c6070ada3a3c3694843801e001c599483f854620ee1ba828a9073080c0e181aa906f044c0a08dfb01f204d40e181a5835a080c0d248318e060a2a29dc53b0cf120be0b08132905302b4018482585c6208e1ba828c90430bbc1748bc688ab086c22a481f85c61c0c146481985d2261240bc67308f120061898e811b8e0a5a3f8c289051a0a8c384c375052a1c1e70f83628e070dd41b146fd85d2002413f46f380ae0112378c1410db91bb60a38b948dc706fc33c463f8cfe0a7222ac5190a2e16541168533041e396431f88150e1211542c546e186fa2e2236ec11b0db3001c07d46cb83863a0a1afc2e9001e0a0c1af8dd48d830e8c34f46b980162f8a2d2c5ad0b4a36ac6f7813501fe080c19946b78bb2189a359c7f106c51ac6183829c8c5b066c31680fe8d5f002c07d46ad8a5639144b2851689b3136409e84ae8d571a9438546a985460a72351c55f099a12aa34fc30705411a6e1778ba08d23051c17784b0812b02540db468f85de1a1e150867f860e3a0233cc215035119ce70883628ccb371c74046639d0216d615181cb85c60a2208fc2ef1d0102560e5811f012a070c24e8e8319e102560a0811f04e239146d389651b5604d410185b5012a145c295849d19e2348432cc1bf035102560a082711b4e36ac09a82030faa37bc1d683b10cb212746368cf1035206b46d980f9001e001c0858cfb012a2ce232ccced035206b46d9800b174116d624e8d1c8a7706b407f4333835a06a2102cdd105c1047e08f81cb893a347a0e2c313052d06be29d8458823f09c40a0811f1b4502560568094823f06bc0e281cb03a205041388e4508f2369c3ea89651c2236ac3208def026a066410280f901fe05f4003811f0b6a0d9c1fc86590666144a32cce550a92162c24e870d14821ffa199ce5508fe14ac2988333095d16d60e183a3093a16d20d7c14104e215240d78da28b7709c42dd42318462399a053c0e1014d190e13888c48b3309bc6e9459783e6076213ec26b04f90a0e13582828b1316542c4458b8b2a162a2c3c5950b0d0a06135828084ff09ac13f45398b3214e2148c26d05210a56136829480c7039c031456d8b2e15b2170c26f05c1136e2cd84da8007190c00146378c8618da2f7c6430bdd176e32185da8ba3190c2e845d98d3617622e7c69b0b9d194636c867e8c9f1b6433c464d8dda1a3a324c6ed0cc9191637e86908c7f1bf431f46418dc61b022ebc6e30bad18f637986b88b971bcc2e546398de21b72319c6f10d6d11e6359847888b31a8c22c45b98d3e1162125c64d0495000e2dc80028b5316a4001436384e20d8a1b3c27106cd035607080d481af038406b406581ce019214bc26d052d060e2238182817b167c05e40c581de0312311c59b1d2518761a88e768c27099c721406d81de01b2035c0ef00d501c6077807080df03bc03740dd81d20372274c5a309d1139e2d184e689cb168c27244e38b46138a303c59b1b2d)))) (q (q (ReplayFast.packedGroup 6 0x14c2127c09d04de39146ce8da70cde36ac10e8103026e080c1278e810b0a0c1c2688c890212070c0e781ab1939093e04e826f1b4e36ac0818133028e199c25384c7098a0c1c18a859509a208745c8821d012a25ec4bb897904e60274147824f07a2136433d83890c0d040e04e826f1b4e1904337821d02c6040c126c3831161025610e8095049a321a298c29d049e0a8c2988484849b087404a809d02c616bc0998147171d087604e821d04de369c33781410c8236ac09988b105d20bbc0b18b9e843b1b6404e821d04de369c337864108f2197c0a08dab049a04ca185c39106dd09360a088b105de058c5d0831105c20fd41b983a3117d087636c809d04de369c33781410c8236ac09988b105c6058c3ea8def06160874378839106e20dbc1268287080e0edc4a8894f0572181a10eca3d1472087236cc09d04de369c33781410c8236ac09988b105de058c04a8ba48dab0b4414546d38d620b821bbc3bf1b7a0a7c1a583768d8f0ba414146b982ae04da1bbc29f06e60b141bb46a98b5a3a2433782e48d1f377c2d8467b86e20dbc1db83768cc70c9426c460786ee11dc1dd837283ef07dc2a143ab8daa09fa0acc31302b1093615f829d060e3a04171828683c704d433d819c83bf0afc14f41b783c609340ef41598cc60a4a04ec607036e02741d5849d197e285c50d826f1c8a259423c865f1b4e19043378dab172a051c1778691026a04cc7408dd50abe106410d820302b20c2418783f50aba0dcc2bf83a30a260a5428c83dd1115181e04e86068d0f0e8c14a463f881e0dca1d5c09d012a09bc31f82e90f5a369c23c83070cde19546ea83f5093a335c35483aa8c7f06dc04e860704de369c722866f1b3a12746588687053a36f415e82bf18c6336c31f8b2a8d0f287450c83071d020b8c10e40a78872029a31fc1d50c5704640834607812a166e24e8cd6836f02740db43ab84fa0dd41b84385871a0dc210ec39106de0dc414383b705720dda04ec5490282087404e42e5854618fa10ec00f05d209bc6d384790faa19bc32086551bde375425884af04fe0a0c07f80fb082a087427a86d284530fd472940e387220a2a04ec26f0b4e025404e82e5028209bc28483ab1b4e175c6d5866f0c8204d4099822902b2038c1c2849d178d162e1d1840b87ea0dca1ebc40f06e10e160a08ddb05c6375425783f5099a0dc41428385071e124c24781ff0a850eae04a82e5074a127467d43a584de0e446d3866f06e20fd46ea837985c60a32172c14104de369c6d58135026608a43ea8def0c8219bc2eb849d1a3605640718bdc813b09bc04e8da71c8a1f546d58d9d1bde1274172833d881e394a071c14105de002c02380450d221abc74084af01c6088419e8113021e192a1bbc407081611da04ec49d01390dae15e8288813b09bc6d38e450faa36ac6ce8def01390d7e35f87d485db0e441b542e584de33ec6a988371a5233ec3638d52813b025425085491a36362441b809c848f00340048ae883a70c4c0e5c65f052d071e13785fe835f0c1c0bec2471d0105162678488827b001c577412d8bc6189a08bc543092104561ba8e14812b045404a812d0a9212740be8163022e09bc72284791b4e141c4b28dd11b5619046ea8e81026604dc1fa813d028e051410184550b3612f428c81cf03a6071c1078e5912ee205208bc3a304de11e42c58dd10d0d045604a849d022e04b40be83d705d227cc4fb816307460eb41d283ab194e093c656829f05920454590417d84de369c6d5817d0dda04ca0bec161180104b604a8117093a09bc2a481411c8a11e46d387d512ca37446d586411bde04cc09a8e5502c6057c0ac8203025a375425883f50abe086c2ae857f02fa14640e781c70202083c07d8e59001e29fc40a417d812a09bc23c8dd1025a3a046d38141060e36ac09981630caa045c24e83a3075a0d7c1508d3e825b050404a826f1b4e36ac0998163022e12744104095822e12741378095191a320417484791ba20bb204ac117093a09bc0a0809508f2369c6e88dab0c8204cc458811d85d20bbc5cf4095828212841378a45012a290467d847b05d205f40968133023a1f52096c00f05d2189c30f86551ba237bc35f828304fe04b4740417d801e0ba40a081350b32189c30f86551ba237bc35f828304fe04b66ea80fb095e0ddc1bc83390c0e0fe40d7411d8452003c6f78dc50d7e03fc07d827f095e08640f4817d0686192a08bc49d023a072c09682e5022e0f5c2c5c26f08f2374474083110b15045e17283ad022e162e13784791ba23a0418c8bf68b0b09bc2678e4508f2369c2838dd11b5619042628dd5026e12ac2bf83f50406157c2ae4117875a27fc4fd83ab074a058c13982e3049e32ec45c8b23022b09bc7228da71c8e36746d581150266051408b424f84de39146d3863d0a0e36ac320824e8a7718a40994533857e0a2a26cc2b905390b96172816304de391423c8da70a0e37446d58641026e080c1eb8e811baa0c1c18c83f508aa133c5fe84d1857a0a7222ac4ab098a157c2bf855c87af058c1378da71b5604cc23c8e111c8a141c2538873098d0b961d1816304de391423c8da71b3a141c6e88dab026604f40a2887b07560e94172859b099e13442538a0f11563752172c4c50a220422096c1cb025a32fc1d6826f1c8a36bc14b8313180104b617281cb06ba) (q (ReplayFast.packedGroup 6 0x82c5658aad159e2b4451e85f90b0202a40ea888b1b82104455f83ff1141082e01181670b421674290849b0b46167c10584d515722b94526826f02c6022c29780c9097a18a4452854d026d1356105802302ce126c072826504c213540458581149e288409381131082143440e44d58416134e24d826702c61352081c5a10b3a1484011849b0a56228c0ae8515020639143a184d30eed040e25f80e504ca098408181850532049c2f8410392ca18f426981010a26040c245451589361356527852f1461134e2c0857a897f228c2d185a10b3a17f21c4c8a30b4211cc230832f07c22252105c4990b4216740b385210046126c5598adf15ba09bc6dc8adb0a563914297863d060e0a7407282a3057e238c24541678046126c24c85a10b3a059c6e1851f0746070c1058389155228c413883da871309bc1c48a4f07b7058c714438984de03246f88e2d1c1e093451a831582c60422126c3ff06cd082e5598adf158609bc1ff85c482cf070c011849b01ca12640b38ab315962b7c56e826f1b722b6c295852f1be20c1c37283890a2d059e0e1815d093616842cf81671b6e2b8a0b3c49b038605740b382730b42167c234846104162b8427885010f820ffc29781a108221a8413384bd07b5082e2c0826f004614bc6f883070dca09320b3c5a10b3e36dc55a415d8046126c07285a10b3a05741058ab9157a14ac2c0877702cd082e24d85a30b3e09bc1058ae50a5603246f887d5114618a4372863302fa145417184b9027204cc25f848505460a22105c26f0b46167c0b38941019218a4297826711460c5409b85370a6a082c269854d097a2292269c5930036007426a84d30ac615942fa452f84de11e46e880c90c52168c2cf817d05c20b8c22d85310971059e29585810a2a1b946f8415d8b2624ec5568acf15a209bc2c08df10036007437285630aca145428c852f0a5a0e8c34f826f1b4e199c23c8dd102fa0b842b8834107fa059c0ae85f48d1b116c09a408b81ca16842ce88a700360994130847f08fa209c045888c8cb709c430dce0506c1171e2d1859d0b8e2212309c00f01f5171e25e88828b8708341b242838506195413584788a4b291c0e185a10b3a1f6c30d83c70a490f66722863d0915008e24c83d9004612de35a89c4804712641ec8023143a2acc2d085a30922042c132825b0296168c2cf84b905c63a044cd866b027e37bc35743d98046168c2d0848f054611cc24c84610652167c132825b07b2052c25c824b05c612dc2b7c311083912de500813f13111076740865b0cd90f860b4816313550f66132825b02962824239849908c20ca4125813f1319092e2d1859d10a907be0b18da281cf04fc504402388e61264230832900462acc4c686d7096e168c2ce8a311412058c09f83d88047126401189c509321ad423984610652126c56f86010b8500a61fa82030ab9008e011802786320c444d940238936039c0b1847309321184194861308de15bc34682d71b3616842ce80230bf2293c47a86fa804705a40ae84730932118419486130022366c013802903de23d42d0859d0036243c3de87d7068e008a0f7c59d04ca096c43284bf1346052c510813f10cd039e239846f09321184194856f0d1a0b5c00885a30b42167c2ce85931132224c44b88950b8e1d3426a802700521eac3e980e703de0f8424d87fd11f621fc10d822d083a092a47dc203026e02dc31387ef1ba2268c01c8e808ffb167c44b859d113215342a5887f018222422e3c4730932118419488fa8adf11cc24c846106520a8c2e383110ffa15bc47dc5c309362b423fec4990bf211cc24c84610652184c2e383110546366c3fe84bf0936219447ac54b1b7d21962d1826504b6268c0a58a21027e21922e3c2a308e612642308329152a23d42e3856e91eb366c2d1859f04ce228c23e801b114a126c550854d1b59228e13385a30b42167445184bd114d23be5568a8d054a29da473caa115120a94568485591120f661ec88549113099c2d1859d10ca12fc433468d8b4616743468267111212f444648e5827e032430786ae91c7259c5658119148d062e0c5806e91b301bc0368191006123461ca88c985760a2a462c4cf06be12ba460c319116705a41bb45e58bca0a4a458c2a309250dde1378da71b5619bc3338376915f062c03848ad86223a02455c2a3053d222e4ed89d904d121ce333866f1b560c640b4837786ee04ca41bc2e905063754418c37507ea0dc2410ce33026910f60a3843c8e0b0754083470383a2067a354c26f0d511bf64c8898f04d11bb671981328db3051c6d146078792026a2d7c6e50c2d14ee08581c3020d14c609c8134898b02b40164455875a0a521e8c34d05390e261d182a0849f051c022421d86c6040e15183a3053d027629d8674812b02741378da70cce19bc6d58095043a040c0998147049e0dde74084a7098d093e1888b8a849b0a841d18518812b025410e809d04de369c23c8e451b5619bc32086670caa259412783771d02375418383f5049a04dc2c2820308aa12f41c4837307460efc28c81c303aa073c0d58c548713320464486fd053909361378da70cde19040b1824c8707002458e4377849e02741378e451b3a369c3338dab012a08741748c8113ea27e40b18133094e131c1838315070632b41bb88a918ad0e0e17489f313ee09bc722863d051e) (ReplayFast.packedGroup 6 0xd84033837509dd016e15185a10b3e1524073801b06860ff42a5856100b60f3c210843f1bd213be27f8ab4887f168c239846900460bec47f801b0b4216742b2851f11fa142c6f48ab888431454145842108f2374421f8dd5156910fe28a84791ba237c4707837504e61f0421f83a306c23754554443f8036168c2d0859d1232142c28f8e1509e110862a4846908c210443e08de915690f3e01185a30b4211cc23484611246240420880e305f5016e1a183fd01ce168c2d084a900b60f3c435405b8546039c17183fd0512006c02d843f0842006c53b826f11e910861a182e9048b0bc44c6405b86860a8c17183fd051210841ee833f0ace164c2dc82451cae016a210c93705d224e202dc5490546039c1a1801b07fa152c2b385690842158423d85a10b3e016c17488ef156a13fc2b2829e80b7006c2d185a10b3e167453b8a8305de13fc02d85650a3e1fe42858e8a88430b8c2d187fb0512016c17882ef14ed09161a183fd0ace0f742c9833f0d4a15840738245016e0b8c1a183fd0ac2039c00d854b0a9a152415185a30b42167c35082891d16142c467856509fe233413a8a82848b1bbc385801b0a92008c2848539048a1ad42c643fd81ce0a8c2bd84ee8687039c2a480230b46167c557826f06860ff449283ff08b6032423c8ac111ae18a46e8842115ae370c54b868d093e0b8c35344218b3e16842d1892d00361524011825b04a614ac2868ad5118639bc28043fd8b3e16842d180e7068624b400d854900460ff456b852b0a162b5448d856509fd0ff6234846108220a8c01185a10b3a370c54b851f054a15941458a7c8687008c55780e702ba006a156c3a306cd05762a5854d04de008c2d1859d11ea03246d383070c52057409b85f715a5039e07382a309ee008c2fe893d04de0d0c2c984791ba21a7c17184210d722b4c2fa818109b61b6c3468a97051229f415686a507fa1b4a346c2a300460a9434646b98046152435ac4bb093d1a7e13784791ba20324314802302fa1a9c183829d08a517f623e84cf094a1584251869f0a9617f42a480230b4211cc234846104ca096c0a6886910be0bec3e084108d3f008c2d0859d04ca096c0a688708bfb17d456d44f781ce09bc23e85490546008c2d0859f08e611a423085fd0d3e133c253890705f60a2c27b841112520ffc0648da7158618a433786a689ef0dd423984690046167c2d0890705f609bc3e080c90faa369c31c86290cde13dc56d86a78b4616747408dd5060e116c35c84ca8d3f11f407382a3004616842cf847308d20c044cb890705d61a361448a7c8bfb152401185f5093d0d7e1af84b08beb09bc0648da70c5219bc34685a78b46167409985fb05c1048618384ca822b18e43ea40e788fa120401185a10b3e11cc2348aaf01ce29dc17d826b022a241c25385a6822b008c55785a1094a128c090885e81cf008c55782a308e611a407384a3022a0c0443140e780462abc23e82a30b42167c3ba87d50d7e0a2417180e7096117c60a08a08822b008c557854b0ac2145455a87c1155237c470781150515039e073898c8b8f044c08245c5854616842cf84ef090211f442343ab801e0eaa2d3ca090b4e184a2d9ce0f1c2915ee23d8d948acb11a423083690821158e563864314d514c6197829c8a5f0414289ce2d0d79008e01184990a2514960e181ad034d027604e8e808a2b09c41378aa90f822ad223fc52b1569017623f805d08b61a9a23fc5a30b42167c28a845b0a96235c46d847f105914562cf86a10a2a11fc41e854d105514562d0859f12521534469451384ca094c0b844dd8b3e167446588eb0a9a23a226ac707052d134e56582a5153512e615282228417197c14941dd82d60412033c37d06c1008e011806682cf058c082415d9b5619bc09b826705c1022e2a6808a8273016409b41039ba23752045c1370a96016610286268047096c129849b02ce085c09c81030116070c011858102ba016453385810b3a08343a78de08047059c12982610272142404581dd0386040c10580230936096c10b84990b42167c2ce846908c22acc532820d0972237446d854b11a610446de83070a5d12e61068ab30b3a11a4230852b15b61f042088ac307fe380c28588d48117040c09c820b0046126c12d825302ce085c24c85a108d21184045852514ca13741068411116a1f042958ada811704e4081820b00461604269808a820704e41058167093612642d0859f15be12e40818ae309fe22ec28044b98046126c24c8adf038612e40ae8ae30f8213520aec1390a12057226acabd04de11cc2308ac7065e11e415083a306c912e655e8319139504e60b3802309360984129813915ca21b40aa81d886cb3744708881f1d0104e624d825b04a6059c10b849902722b745348ab9041a29340b185c70a5d04e60b38023093611a42308dc30822008c43681c31b8604e452d8aa9041a16ca09cc02310da16742d0851f0746070c6e184990b46167c26a8ac314ba08343458365033e099c09c8635097237441718e8089ab0ffc7018a6506ce1a0c33782e104ce36ea105c0230936096c1298167042e03942d0859d155a297c568820b159e370c436851f157e070c1d1887c8417008c0728a5f15a208345568499159616742c0888504ce14ba0b3c0230936039424c85a10b3a11a4230826504c2096c12981670a42))) (q (ReplayFast.packedGroup 6 0x152c44f40a9936e28c42cf859d01520854741855d0386103c24e8aa9156609c409640a994b628c44db816104ca094c0b7847308c2098424e8ab3065e02a40ed81d902aa2a3437487d8815316842ce80a90a422ae2054c5a3039e1e3405484bd10f109f61e381da84eb17c40994245848a24020b8c26504c2096c129817105de26141748171804605c453e426785d20eaa125c47308c20994129832f02ea092a122c5a10b3e241c252885e8447003c13f41ed865a15c20d7cdf11bbe066a0b8c2eb132d05361378478826337bc07f401d8036128c00e412d9c1237fa080c12d00a9039e011826504b605441ea86f5028e05a44cd405b84ca096c011815106320ecc3cf804d109900a61898222804b0094014805b1b36039c183817d05de040424e89a28203008c08040e78046168c2ce84cb02ae12740738331020310fc2fa40e78db2268c6d38de91b56116c09b4025804a00a402d8d9b004611cc234846106520c04073810105de2622073c26504b6008c0a881310622039c0f6413184ca096c01181510b42167c2c9899b074224fc0be814710c60c24187886110be15842b5852b0a6a1aac2c340e78b46167c2678311121a12a46d3866701ce39c2080c0230b46167c3df8a9b120623e42b082670b0a39f2012c05b004a040402d802500520bbc4ce4101953a366c6d3817d1b5619bc1888adb0d4e127457140299b3600a4080846f08e611ec09882d30046009456a805b1b3600a42d0859f0b3a11841d1851f15ae14ac47988f11c8a057431e8ad909161274229810b065216f2098c0231b3600a42d0859d02020e8c0b8802308e611a41c88301051904060118877152d00960118025152e04043e08131029a008c2d0859d074605c628f88c6829b008c3e08ac10b42167c3f8828509fd04c601281010f82366c145837500462b040a68a630f8604c20a6c0231582190c098c479118e19ca080c0250052008c53e8d9b0b42167c27f837512090096014847b0046168c2cf847308de11a401281010f820bec1698131094e12a447641318b46167c46f84a511c104062d0859f005213fc1ba8d9b0b3a040428f83a310ae1f0c0988643052a2a42098c29514ad040601285a10b3e13fc1ba81411b36280450f8a0d075a205a012cde50b42167c27f837500b6366c01485a30b3a00946d38e450bea36ac3378daf026604d42d3815704060fd4265855d060e2a840be82910686091436240258b42167c27f837500b6366c014847308c20ca408084790caa009454082e904f904066d38dab0266039e011826504b60544444405b9b36008c5578a8d01ce2ae42d0859f04ca096c7228daf0c7a05c4559849d157a016c55a85610a560534504814110dd016e0148a8d01ce2ae40118aaf1b3639146d78d9d0c7a016c18381711566168c2ce84cb0202127455e815708f219546d38dab0b42167c234846109fe0dd40d7801d0946129413e8863026229dc142820308b61f0420884dc835f055c55c8a8d14620424288829482e3008c5578029099e040600d84850a160a52073ca8d0052039c2d0859d0d0e147a073cd9b10ad016e0148a8d1b36088a014c101093a016c033847308c20ca40b880230202366c23d846901ce12fc0ab80230b4616842cf802908a6133c4968da70b0a36ac2548132805300a425f417188e6016c151847b004611a42698275150104061e7805b8546016c0808171035e2af20b8c02315b20b8c14483428203127408083dd15860e240b882a3053a0c1c14f83a304de11e43d6836515010f761c4817105461ac41378da70cde199c73881631d020bbc4bf438985462acc0808aa904e21ac40b88da70cce39c40b18a30820312740b8806705460e240808095156504062d185a1099e1ac43b78da71c8a199c31e8965053e39c424383a30a2e040404a8a30871305c46e18ab904de369c33382a3093a2b743588e7102c62932158c601138900a60ab826f0b3e167406484790c52374409b802905c108d62cf859d019237c43148e0f026e00a41b3417180ce008c1328253093a05c41c48ad280cf016c15180230842019c1ee8ad880cf108423e801b00ce10dc02d82a308f6164c132826107ba2af44a18a4f04de0ac4094896d0b8a106411a42b1957a0ac40d7c1af05390f762398461053a127419742b185c602e41a14235819238b41ee848305621a9472381070e1608d42868588887f3a140a0814712f510861e7859d0b3e019c1fa849d0aba080c6cd847b0546008c2398469019218a413a85bf026d039e18080e687fb0c440be43cf88f6016c151802308e611a4473827586020a22122c7c10f86158a073c2a3051223ba033c02300ce2abc13782a301ce11e46e886d281cf008c54b8dd90d19019e23e82a30b46167c132826104b6094c07387711be21f5470786bf095612b41718289028e206423d82a305c60a242d1859f124a23bc53b827512260a7c1d1836900ce2aa2073c2a301ce0b8c2548289079e091453b43cf84de0ba406484790c52374409982e10b4e099c5404343957a0ba454440e79bd20a8c011847308d2039c17d828b06ea0d0c55a85150f8237c42d98aa886870dd42d0859d0a562ae428f83a30722196c55440e788fa0a8c23d85a30b42167c3ac88ff1be20a2470788ef14ee0a7c1d180671552370c1b484ff08fe2ae2033c5a10b3e) (q (ReplayFast.packedGroup 6 0x41e0e68106875700b401582a302160eaa111c4791b4e1f5432a86411bde088c25784810c25151e30680fe8a730a9c149451f875e0a5a14ac3af0529145630682e58caa374417282228a270efc14f406380c61222288c11302222c22287c26b0ca514360fe85468a17075c7414501858600b227bc2e907f909061068bee81bb090406e44f181da03ac03e42c5876e0b1414f44ef8afe1552275c1ff0a8d137e161829c89bb0eb411844db8ba21af2269c30702a512fe1d18230896f0b2414f4275836209d2255c00f095309ac2ff44a5875e0e62234c3ff0831116e0a0845b08d112462bf852687d3398c1f883e905350f6639c83d884c30014130423184e2205a073c5950461038607080e68507003c1414063830e018a228c17f092103ee00580fa87a30014379438988460f4211dc23b0b2d090e121845086b709b41c4419586b60652129c2530915128e1a7806e890b0c6c0b584fc80c70d1c03181e7090902ee05680bb0131127e0eb81a6819f05fc06744918982033a243c857117d12160c384da8907160428c447f806e1fca23bc0e901d6030a239c53f091d11be188828b051a0a8c1718665116d084610881a881f704fc07d432d88c20cb21ccc26d054a21da1cac3950732019a234c1410269118614f834b0541116e70980fe8203040409b44578c7a1822229c6310d06067470a81ad06ea020a228c4510b2110fe27f81fd0a0907c60d481f1035510f6216828c8843369c3338e70883309c470343ed857a124a1f5c1490d5d09f612f80e904a203b404c827d01350f8607780ed00590f767118292818f03a407680c687ab15841af43d1844215b21e7c68f033d0abe024896e84af0abc152895882a70b2414e414f829e095c0a943b38626179a1d0c187068e033a1c4c26b04de34f21bcc3eb07c60a7a05ec225017902ae14c80ab051210a4145436589d60f4473a435787ce15021a1c3af06c50cc61a684e2865b0b6414f432987de0fb414540ab8156112c14583e300cd0c3e14e82a101ef111407b430387fe385217fc42900cd0bee1a4832e85a70c0c23382fe856300842e485dc85230ffc14840f787ca03da156c31905c10a461708e5f06cd09a637286c8812f08f404b844f01b9099e07580ed00fd09961ab84e284c3011401085cb0ba9096e1378dbe84a736746d782950a1e041a127c3e70a89092e1e0836e847f113411f851d0b210916122803900821e72122c7e900761e1a0cac19500e108de08c848b0a26041a11ac3c7054107660a3824f0d6e04ca0c2c225093a15f20aac42708520dc20a8c38d010601fc0fd8e628037006c33d40f7803603da055c01b0155039600d8e6c80cf006c23b405b803609a2012c51106cd008e19684c8803b0a64144401b88e611a4011830100b60074012801b00460cc2012c05b003a009454480e500ce007402d801b04de1f546e2827f001a268a072c1550046099412d81510309009602d801d02aa00940a389a2804b016c00e802502aa0394568801b04de168c2ce87d50d7e12bc2678adf08f203246e88629026617ec740406780b600742d185a10546019c2478ad0830b168c2d0824480b7127402d4171828e04ca02dc26504a605d40aa801b0046096c720815100b60bbc42983a102d225c2073c443046e39ca02dc26504b6008c0a8815508e61184129832f02ea016c4b889c5028e092a02dc02308e611a418081550036016c073415d828e166205ac04b0092027202fc701016a017a0aac02302ba007456c81551582008c24e859f0b3a39fc20781710aba298c26f82030d1505c62cf859d081e08542ae4155803a008c56c849d003a008c56c81710036008c0aa41718046007456c849d004a0e8c150847308c20cba0aec023004a370c560801d15b2006c2ce85a10a3e0e8c24e815584de39fc11a401d8b42168c00e849104ca123c01282c904c2049202ec1190209007600d801d08b609bc6d38dab026a008c21f401d803605540b8801d0a92009400d826f02aa369c33782e1060e0a842b28378803b006c137801d1b99009e1378da708f219bc70882e1060e0ab4150401d803605c40aa82e31bb6006c012826f00460b8c013801d15820a346d3847906ea19bc70882e10d820d82013c02505c602e401388230309009e013801b04ca09840ae8203025601720aec26f1b4e05747288556830b006c132826104b6094c17786fd003600941378e0506c20e8c71a82a0804f006c0118ac90522009c0aacde90035009e0118ac90036116c21e8992804b099c00d85a30b3a11cc230826504a60cac0b784cb004a009c132825302de008c2d1859f02aa38944498897152e12940c240278036009c25b402584ca094c0b7847308c20cac012801b00462b2422b85f90dea0762148c2ef1325099e01282671479076656580231592099412989bf02ea05a40ec42678036008c51f85a30b42123c15184910216099413089e9024a05041688267145509d60e6819a83b3168c2cf8897030b0274251889282ab0f84158412d8c5204d2054c52b099e1dba00dc0a9136e28c40b08023155e0994129816f0b46167424f86ff0996006c554812d021218546d58274825b370c55c81c303aa06141df89d480372af42d185a108d21184138835d0822006c71481c310da2ae40c28299091e2ab42f98e468037168c2cf801b114a) (ReplayFast.packedGroup 6 0x26d4502813f001605bc5178161038215ac4ad8aab05a20f8204dc14b008a11dc10180ef08ea11ac131825105fa05bc04d82d5009a0c1c2438361145e256c1d58a0486c30bac1b0448781de28a44aa89f5075705840e0436181de0d844f2894d02c2015c3d44361827e166216ac26304be0494235847505fa052c4a589a5135226d44d7813f02220bac40d409b813626944da89af027e0bac1d5409b81da03a404d826304a205bc235847505fa052c231804d06560a641f0427d8626058471c85f30c4109ce12b86b114710686022847701d203b404c81a109e1095e0888119142108be07780e91102203402487b08383015c09f879a83071e2c3d180410f71013607780e901d61b24117804d109a00dc3f6404d809201344084045808a0fd423180e908d603b40a581c108221ad474181c301360e8c0c1826706ea09cc12b424987ea0922139c37507ea09cc4c7896f06c21a0444d427387ea186c4dc86d7027e282a12bc26304a205bc51989a912fa0d84341866f0493375417083070d91060e5528a2f136a16ec44d40c78da638e2022c3f500ea03a40768a59008a26b4063809a808b1b1403a824914a229640a5807513da2604005813f008a0bbc24d8a60808b0fd403a8dd50cd6174c02283f51baa19d431481330cd6174c07780e901da26b41e880b512a60134403807303062022124c075130209cc077847508d6052c52c82fd05d626b44f6813f1cf60eac4a940c7874601d406385a114a90916342836083d703bc07582450fea1ecc01b885a838303a407580ed0d6d01d6074807501da065c12f809904a2026c1e081da837303ac076839100fd01d60cb825f04b201d40e041778492385203ac27d051e181c0cb86c501d203b404c81c304fa09b403a8a330de625742fc8a0a80eb03a40768099013614741d181c3051e118c23a846b04c61274195849b09ce0c040bb82a300ea1c241464075851e11c423a82d500ea28a45218487145d05de07780ed08e600b4144825708ea098c274825f025209440bb81b91352270c4a589bd03d6046441984bd1069181e238846301d203b4303427d84fa03ac076807f09e20dd40d680e901da026404d81c307461aca352c6a50c191bd615e828a84fb2a3c0cb827c8de703a407680990136070c1d183c714662a3c03ac0ef01da00ac016810b054601d2377c26b04de29ca374c1611c8d1b2607780e90d921ba437780410f22013c3cd46ef81de03a40758785009e1e0a374c0e901d600ec02580390fc11b2637280390d911b9607780eb0f4201043c446db84be09641318251128a261c15389848db30c640b485708d83118c23a832b01de03a4131825102ea1b0440987bb0092223a12bc6d904ae29b236cc25714f20aac4aa46c18db22a2c3608a988db30c4c18d8ab08daf20bc369cd9f113517ce07480ed1b5e367414b8109074617ca364c0e901d61fbc02487e48d8b118c12c846b04a2085c20884768d830c4418c89b080b3016409946b986260a4a35bc09b06d201fa0a5c26304b2052a35ac27104de2a920e0c1c109e11ac608d811913c906e607780e903711abe0b0810484af095c4b082a7152506e640581b90f4e013c3c941b981de03a40dc45459bba3a021d5c0ef01da0eaa1cbc3970736019a194c3290a89112622483728a1b0e4c28143e787ce1432355c19100e11a9e6078c1706223032318c23903c1025e11e863080f706841b9837100f6025c06144b984da12e206bc23301ad1a961388e308b8b171409945278596124a125c1d70a4d027e12583c103ae127c03c809e8d4319b434fc5070ae11a3e056809a87df0fbc2a0468d884a0f8c2228066887710ec145455387fe154a21dc28d01ee0dc217fc28b05120f8c17f40e78876039a345c26f019117961368e308b2b09b42f240e18b2a0382228c33b08a119ee2d48d9d1135066e046867b03351a1e0c983648cf706b405180808ce736d41fb464180122cba243c26b090d184e30986408ccf073c44d46419b5e36741498641020918be28284ff035a14a40cd862f0a2d19960b181050902131a24ac4950cb7064c2734653875a0d8a327c53f09fd17466ef86f7033a17442ab4573875e0ffc1888e208abb15cc2ae4643889a163a320c10b116118c60f981da8c27133426346118b6e37fa302c1cf1bfd18061758ba68bfb384412645fb82d204da2fcc11101a508761be821c8bef0ffc106813885e3083417845f587fe385a2f9c1c3013d12b635f84ac8be3344424e8d1680ef01dc38645dd8a7e140a11ac3070469175618c8e808ba3157c0d685048b97073430242f19c6638e2111c26b05e2052411145c7801a2e3a1e7c1cd079d171672584ae88af0504099414588ae05122dfce09113516f618c825a8b670f0c19382a08a9b38c42a645ab841a067a2d3c3b9058e0a7a10ec21d0501168e0e68dfe863b221c18e45a1862622740e2459f87fe319a2cec64f08b1165e32486768b27083409b4591801e16360068b8c8b0f003c2aa4585828e04d22bdc00b027e36ca2b6c11301f515ae08986110b8d15a600685548947064425140c580560314018454784da11e213ac1b10a8d041e13a8df7020d159e72e82928acb05842d5452f823214bc24445638c66122a2aac26d0bfd1536313882e8a97178402a41078226041a28fc7dd0a3d09e61d7826d04f1))))) (q (q (q (ReplayFast.packedGroup 6 0xc9402d41318776016a094c13f00161bb2092c0cb010503de21a833705b60c82077cb8905d22e3205fc20d170d01960c38064803f0e4400f407b881e3a0c03d8678813f027c1e0803d017e0dca076c3190d420b82075c34905960a22074c44b05120d2406b40e78c1604d2072c3ff04b5037e0b08100803f0dbc00f843a81af007c17f40c3803e0e5a05ac01f0d1902ae00f83948113007c1874075803e03da039c01f0155006e00f801a80cf007c072405b803e019a026c01f00b5010641d8230807b075c0d54039875a200201bc2bf0a25007e01e80b5024a03ac07681b900fe1ad41ba80030d1200dc1a18037008200f405a81b90d6a000c33a801f05c6099c4dc4037809a00e4020803d016a06e435a8e310c6a03b4075807d035a03a401b83f50186080c54783ff153e067410a8a54809b010401e80b503721ad40018675003e0b8c33f4039816a007c07680eb007201fa020c03d016a06e435a80030d1203b4075807f003e0a141ba812508c611d4552834306c62a2c1d1880f053500e6142829c803f00f4020801f0aaa26c200fc041007a049400f898704ae263c1d783b31315007e02080b5003e11c4231847502960cac0988039009601d4092813101be022407780eb0305010601e80e901d60a3c01b83f50186080c03980d704e2039c29e814b026200f41388125000619d4718862702ae0124027804d01be022407480eb051e00dc1fa80c3040604d409f8a05016a03bc0758e81008200743c540e784e200f4718862701d203ac147803707ea030c1018e3912f9035e03980b50372035a06fc0ef01da07040ba80e681af0a3c01b83f501d203ac0618203007a1ad429e8161146501ce147803712de01cc12b89b880e709c401e8e310c6a189c49a80e901d60fd4061820301be26d40a583ff07f204c44e4853d026a08540bd823301ae050c4d682dd102a06740f2819e807303ac0f586e5007600e43f54037807a091401b82730006091401b8689016a03ac07681b902ee2a3a01bc14b016a0e8c43d80ed01de01cc12f80eb04c609440b7812904b20a841838037029600f409280ef01d203ac044878f0e561f7c13e8802806f1f143bd87cd0f9e1f2c01b82ae84fb000c01b867505c2262a122c2570d6a03ac076807d00fe06b41ba8245131e15ec5054245807a0912139c0b504e206e4547426786263a0212cc27312c22534089894e84af06e405a407583720f2a01ec0ed016a03bc01e800b000e2514039825104be096413180b503721bf40928075075e11c423180ed003e0f2c075896f00fe262c1ba84690d8212744d0403d816a049400f847108c6097c077825904c60944076863b000a25340dc807314160f2c03a83af007a02d41f080ed01de01cc12b403d81de03ac01e80350f15095e05a81b9141604941d7847108c603b400f83cb01d611d44d2807f140a0cac142831311ed02d605a847508d60bf2124c161109220ba117c2710bfd05d6020877c81cf03bc07580ed03821f1c01d8778816b052c1178a73130605d409880e701de126c53d82ef0f3e02d44d7417582ea08be254800f001a25e210bcdc9035504c60988216838303ac07687c901de03b43e880370f0104c607780e901d604c43f180370f2904c607780e901d6010401d878281cf04c44c186ef0262095c07381c0842f03bc07480eb100e1f8401c8790838320840bac13f13e904c6073813102ea003413581c1104107ae07780eb0f6e217401b87f682eb052c098800d04d6039c0ba815702c201341838a2f05d615120e0c13f134905d6006826b0a7904c60f5896f04d6000c098413b82d214f2098c6751342262c0988dd505c20ba418c899509322662098c98b0cae19d423180ef08ea03b41fa83ff131e0dc441b8375132a0a04151802d0db6126429840e781ce25e4101847707ea039c4fa86ef001a04ec50240e781ce080c23b83f50382052c37781a904c6094410b8983135e29cc005813f0262375412482ef02ea126453d4131835a04c4335421787ea03ac0768217131625bc03f836904b60c1c18982a1130d085e007813f0b49070623b846308d61042073c6c504b2094410b847707ea1bbc0e0826701ce294409d8a5881cf052c377847707ea039c5438abb02770bac16f40e78dde03bc075820d01ce26bc4da82eb10b211fc3d740e7841a049423b83f508c6037c23a8e310b5a189c31a86f90cde04d409b85ab0e0606742ac813b0286055c0b480e7049201341178ab7077a0caa133c00d04af002c4fa41c18dde26044c189a1038207ae00789788383083409283cf12f9068609f8132824b007c4b981a1024a007c0e089cf04d6387417589d2838313c40d6801f0372275c138857b1399068600f800b139904961ba82668137044c07c4075930e002c4fe40458b6e041200fc075003e06844c0401f808a11dc10182d504de0d8400f894b134a001409f8820803f098c12f8361024a09440b782d50136052c0228477040603bc07681c113ca253413e816100ae27f43cc877f003e095c15e87a6838303bc07480eb027e04d4313861f0bb237bc0e0894f02c21e6c40287e7007202d20e0c13f08c603bc074847501da015c0e083d10dba1e443be8797009e058417186e51472007c19582bd03d50d8604d825f01de098c07683e100560b4409342d58136052c077826304a2) (ReplayFast.packedGroup 6 0xd3c08b8c270ede1c94047874b0902012439c874300f608ea038c26f007609ac167845f077a00ac0c58d45093200ec137826b1a9e352c167845f077a35341f18d490c861604038418b89c2212a038c47b0a5615043bb404f84d600ec22f80a309360204025c03b04de09ac6a78d23009609ac01d845f07c60b3c1dd805b04de0ef46a68307064a309c6a4820d066d012e167829d005700ec135826f059e117c1de8d4d077e31cc1dd83e30746045c015804b04d6117c139808d0a52013c02d838b0aea13fa027c5ed0c2e09bc13582c1058635145a1862b19e9012e135803b04de2f0401582cf08be0efc63983bd1a9a045c05180810936348c6a785c3027e32a2015c2cf007609ac137845f077e31cc1de8d4d022e0a6415183a31a96012c5a18153058635141f7852b011e1ed43b082730dbe028c319848b021600ac038804f03161d0a038c26f04d6309a025c26b04de00ec167845f077e31cc1de8d4d022e0e8c025801984d609bc6a582a31a9a0b041ac8d4507de14ac3da82730e4a1b7c00c8562809709ac01d826f17820044167845f077e31cc1de8d4d022e0f8c16c804b00e1045e135826f03aa33d2038c03b04de09ac24d807100ae309a038c03b04de09ac6a782cf08be0ef46a68715047e1264030c7270b023522025c0710d56065412e811680770b3c1f1826f04e209b401d82f905ee0d8c02d84330786112c226844f091e0eec5ea83c51af20a7415e82bf0c3a35cc1f78b490a561d843b587770e5e08dc3b384bd082a1d0c20088af0d2a1c94328806100960c7a1e2c0d904de09c416783e300760bdc17c805b07760f1463d83c304da123c15e82bf0c3a2d240b783d909fd0eae1d58cc487b312d401d423784de09c43bb8581093235da0b7c26f04e235cc15185291a16075411b403b851a0e7c167828905720af4151849501720f8c137827104da030c1e1848f077605bc5ea8cc5169235cc6bc811b0a56122c3ad83d90d7a1aac307803b0e4912f613782710932130c6bb449588960c8a222c26f04e22f545a48057186d0b3e137827104da355c135826d04de34f41f1844507220b3c14642cd85ee0b34144444584d609b41378d3d088a394a139c08d04e6145a1f1c3e507c60a2c137826b04e20d6c1db8d42891f35ec1dd8d60812b126c04a8ba6891b22b46e388be884319d4210448784de19ea23fce2d03f718a41084083857e036203fc08303f601fa0cdc375033511de246868688eb003c2e344739c261b72238c20d0ac911b60ea87050b5e146209ec13d00160014590413d827a2e221f4cc1b02c233aa0fdc1fb07d111ae3708b968847001c2114463852a20fc1a140f581ea378a22fc27104de350a09ccd0107fe33da026c139009903e60a080f887cf0f9c290445182261ba2034c02d006201a409340b384de38c203ec0ad098a00c40c8812703f202cc03e40c584ba0312223c16100b902de0df80b6842338e441c889a837b06f4108444386361bac2fd40c7839e0834063443b882e029a0f1c1b103c51096066809881f70bac28a80fa884704fc33944218cae20da16ac29d05a910261068c2287f331446b783131b0904e60f981f9034d01b61aa806c808b05840224123863205a409c404d824601321f9c1cd03a23242198c00700162bb20a6c26f0d360532132c26506620a720c6c18d09c9078e0a081e287c3168c716868a87a3141c26343cb80162daa195c14706550f2608c81dc86c31254247427f85d21b1c13f837505460d82129c2ab023218f412943b396e204fc5fd43ab8236001c07e429b84da0a6a1d0c26f0a8902de1cf80b6825707e409543978a7e13fc11285dc872b09bc71e416d819218a40b6410582c20c4c0828e5b1d010e3e13885c087130d6403642218772016a0c7c141171d017e11083890846017a095c18f02550de60e8862e86c7109c222805a86c3193c35184728697103402d43478622227445f433b88120e341b64081837e0e4c04043378bf605a434f8620865709bc17788c4843b1954708821c86470a34144834b018503a615f80e8861f31a417fc00d16fd098e131857085bf0ed40ea848485bb0ffc71341938326049a16dcbd702822e3216bc42d096a15f216ac45f08da0f2a167c2f905ee016a165c16b08410abe1c78370853711e418d81ca813302b404c4143864e050a074c1df01d20a7214bc1bf034d0a060df827d8352069c10181c3018d023e3da808f04e717bc3734247801e091a014c0010051099e18988b283c708340f142638d3a0a5a12fc65f1ba20562050c0cd0746028212cc3bd04af0dcc1b782a108c2111c212837900b503ae25b86d50172054c1f18429089603ac02d419b8bda377c0cd425190f61344122c2bd01d102de0d480b7010508c60d8800b027e18b2035c19100d5085614e82a105760f1402d41d980ae0bbc0ec406f832201ba105c31104160532100c4090709045608a84f883d70e4c1eb41e785d637a201dc03b0db9079613782ef07a9070619d84c108a2393419141b9857e0a720cfc04f00961d040c5871480cb0e840f38064833b0b3c145418787e608042a14065868e01920c1c3ff1bd105ee6ef8e0f0dee067470a84f50aad051608d81450de105de1888163027105d6136885708a905be2a082d707860a820a5c44f079101de1048443041a035403b85888287)) (q (ReplayFast.packedGroup 6 0x1ce024826b04de00741ad83bd1a9a2f040158d4702160e8c28c86df00e337bc1f58ca880c301ac024826b04de00741ad83bd1a9a2f0461380191a9e00ac6a380710c86352432d80610b021dcc02b84cf1686054c6a24071809201ac03883a30056012400e835b07760ef4135826f077e31cc039857f1a9a309c23b8117099603740c4872d033e1d22039c26b04de3534085846d19e901ae024826b04de00741ad83bd1a9a0efc6398bc100560b4c61380191a9e351c5388a75066a01cc5a1806b00ae1c3c38c80a505e6018425d83250e3601fc2c184410e4e090c388407f84de09b418e406184d609bc6a680191a9e190c030407386b60b0c038834f0a0101c614e835a809f10bc03f4049803e007201dc26b08be09bc136827104a2355a00ec26f04e209ac22f826d1aae0074268826b08be09bc13682711aae091400ec26b08be013c1cf826f04e235cc00e802b04da355c02484770076013c135845f057e2d2415c82991af601c410a8c7b02de140c0c284fe80e309ac22f828d085a13fc21f8328807709c41378d7b005635d400c803b1af9013e137827104d6117c00e8d7b1ae600ac6ba80191afa35e41ab85610a561dd42bb842b08790126138826f003a35ec6b9826b08be00ac6ba80191afa01246bc83570ac214ac3ba85770856013a024c26b01b2117a01dcd770c86133c2c08772803b09ac22f826f04da09c46ab801d010609bc138801d1ae609ac22f810b16920364135845f04de09c41368d5707860a8c15c80ab011e0a3421684ff0a0a14a40d6848b0d7a183c1d5401d80560064137826d04e2355c1e183b909d600ec6ba8d7d1af215846b9801d1aee0994267876f0ee215dc2bc8467044a01243a2401d80560064137826d04e2355c1e183b909d600ec0c9826f04da09c46ab826b08be198c04783b909d600ac6ba80191afa35e42b0801d0ede1dd421685790eb6089c253873c803b09bc13682711aae09ac22f8663011e00ac00c83c3077213ac01d8d751afa35e42b08d73154e2a8c29a8049003a0a6415f80c3082610f413582710ee21da43b1874709ae04ac39f8381094e39a43ae85b9011210d43b6401d84de09b41388d5704d6117c331801c809f10b4143404984de09b41388d57011e00ac6ba80191afa15840d684f30092013c23e877108561d92027c75508561d42024c26f04da09c46ab808f078e0f0c135845f057e0fc4061808508621da201dc26f04e235d46be8d790ac235cc135845f04da355c12e825503f215e43a3877509e61da41b28771099e35dc33180c2803b01cc14e4019893a0124027826b0032117c01d801d005602a403882bd108a09740ff84e7092502a6138826f003235ec6bb802b1aea00746bc8d7306ae138c054404f84e209bc00c8d77003209c4137826b08be00ec027801904de09c401d80d107860124685826b08be00ac6ba84cf01ae0a8c15f852f16910346138826f02c6342a024c01904e209bc685803b00920f1c135801908be0ae415a82d4809f09446b9404984d6006422f803b0cc6013c128827104de00646bb8d7b005635d400e8d791ae60d5c267852b0091013e138826f003200ec135845f0cc6058c6bb4019807600741d183b7077e0eec1de80d1009e016c192826f04d60a7433182c31a9a31cc08b801881a3013c19e803b076e0eec02d83bd077e09bc1358c7304d609bc6a6803b003a0e8c08b80d10586006600c8b4281a300ec00e802b053a0d34425835701a1012e15c804b050d0346137826b1a8a35246a58d4d0152351a047c3c3044101c615e836080931d0c0c6876e807709bc135827104da355c69e839104da09bc13883d71aad00760f5801d04e209bc135845f04da355c226855b007602ac0258048807713fc21f851b049e0af406c401d83d6127400e826f04da09c46ab401d84d60074468845e803b09bc13582711a860074225802b04de09c414e82bf169209bc1388d771aea094414e8d7305460514662401d803a00ec024804b00b60d8c2ae404b86921362024c28d01560ae4144403b84de09ac1388d42803b00741718203005609bc1358271000235d422f8d771a1633140b1814101ce17142b5810b099a0fb46b9401d84d6117c00e826b08be1364055828c805700ec16783e3094209bc135826d08be0eec1de8d4d005601240258d4b0936353c038805b0826023c6a284991096352432184b30b021d7c3ab8729067e0bd40c386770eee192429682b2811f0e8c167803b04d609bc22f83bf18e60ef46a680490096352c295811704e5012e24d826b0076117c024826f059e0ef46a683bf18e60e8c047826b0076117c13782cf077a35341df8c730746348c025838b0aea0de2047c297037e070c13985290a19012601d826b04de0b3c22f83bd1a9a0efc63983a30092023c1c5857506f214140df8d22811f0124209802b007609ac13782cf08be0ef46a684a104da023c6a2849b1a9e12644258d490c8612cc2c0875f0eae0cfc1ef82f50b2e0aca047c26b04de00ec6a582cf08be0ef41f1847b0a8209ac137803b00560b3c613845f077a3534295875307be012420983bf18e629c453a84a10746055408b875b011e0cfc068859d05e9013e2038384809300ac01d826b04de0b3c22f83bd1a9a0efc63983bb07c60e8c02d804f1a96062c6a285410a561d4c038829d069a) (q (ReplayFast.packedGroup 6 0x96e1b7825b06e10b2e18982ca83fb0c640e041f78a8607dc0fe81a684530c4c1144149875e0522165c39f01b20a3415182e30839096e1d183f5068d08a6114825a85830c4426a82bb86ea11ba15cc20d01e9074e0e98546856b04fc70c42b38016039a158c2eb0d5103d607180e70c5203d409a42af86260a6c14cc58b04b50a1e2f3858b072909b613688be850b083411041a3835a068a013c3ff004d0a0e18880e484df001c07341df83be0afc1d1829d060e09ba139c16304e30c441bb426f857e2142136cdaf031509ae10184ee84cb162c0e2402f8daa00bc45c42618cde065212ec141025b04b40714255917a0e7c1cb82d70c9d093e188816f0cda0b82125c3110a3d092631480e2848b091418142178406085a122ce0f0325090e0018420847f062430c423d8622058c0a5818a847705040d7423982c60882000c00111c908de000845081eb000407a404580020112119c0010595089e0008e08844b0004211416d800205b2110c0011b59087e0008646825300040944215800214f20ffc0010b9507e600083ce83e700042a641ef80020bc20f6c00107a9076e000835e838300040f641b980021a6a0d7c0010b49067e00085a8832b00042d64193800216c20c8c0010fa9063e0008da6831b000423c418b800239120c4c0011c61000e0008002830f00046d94185800237820c0c0011bf105be0b183110295055624f81d707ce092a0a5c5070c25026604c8a1500fa0f940a540fd8306209423440d185c622e2064c0010192183c088800701a2149407e41498bfa151a0a2c4b707460932056c0ad11b2131209dc311004700040b18dad04b61544011412b800237b2093c4350381045e1758de910620a0a08ac11301a503de00083d50ac20b8c41184fa81cf00042ff40e38002032206ec2bf00f9035e41f845480fb1314414807d032207cc093407d80fa0262069c00101a5034600085f8818b1a3c0568a15047a03140ed40b980020f6a05ac001035d02ae00086108063069c0d4823903c207cc0fa8030815300040f7408f917e0c44301408980020eb4356407f80b6050c26f4073800237c2033c2e3054615ba028c31102c6010a027c0011c8d010e15583dd00b900ee000813a805f0b8c1ba8dd51cbe0c0a015c0010b7d007609f8248803300041be8114800309ac00c826f003a0004015804f1a8d007600e800184de09ac13680191a7a095c000401d808604cc3108d9d04de09ac13680191a7a00041de83bf1a9a31cc4548cf480330144000c26f04e200ec662800104de09c4135845f04da355c00c801d03720afc0ef828708960d3c061401d84de09c46b98b49003a04fc5ea401d808611cc099400184de09c4135845f04da355c00c8001005e2d240338d75003a0dac6b9401d84de09c4021801d1989019e137827104d6117c1368d57000200bc5a4802b10f601fc6b9401d88ae384c378400184de09c41368d5704d6117c00e81df1692019c151810b186e0a84183844500860004158805280cf09bc138826d00ce355a038cb3516a2044c593406187ea1742021c06100320a341c880d100850186135826f0086058c67a404384de09ac0218c2702c233d2027c1471781010e0388051008609bc1388d770032013a021c01901720074021805101120064137827100c201cc14c8d0b1692046439987370e6a058420b80f7086a19f4322840280c301cc00c82b900c1022613782711ae501461c8805080e700641444067803a0a7a028c0190519013e15083270645010e1b5801984de09c413680191aae010c044804f10f5010e027826f04e200641368d570112077c137827100322d246b9804f04da355c036844500a2042c02184cd1156000424484db004101461378271003201ca021c06d009e0064222871f0112023c142871d07a60a8c391826f04e22f545a48d73186e2a9c551826d1aae0b8c13580010216008413085cd0b9e06042eb85e10d76010c245841f043e0a84183806700a2014c39084390466100c34c86930ffe193429b837e811f00641378271009e09b414f8d56809f09bc138826d0032355c044801d009e0d4c1aa83ed005e35cc5a4807f888a01ce03f871280330064044807300ea023a052c29f00eb02941a8828505760d2c1b6407380320224054804b009f022402782bd00e50066044826f04da01d41578d5f015600ac00c801d1ab6358c2b0837102aa0a142bb80730eaa1cec1a987710902149c6ac40ab811201d417640a98722022203ac0890616022403a83690515023e071808984de09ac1388d43011e02241a482fd014b109c214836c81130224047c02b05a50226137826b04da0a8469e4085988e1584622404f809e01c6137827104da007c6ab404f80e60a141f28533053201c41dd83bf009e016a03fc11b198901c600e802b00e101ce145842900560c02038c26f04e233146ba8d731a162f540898149029e1cc2037c06b17b604fc66a406b828e063a030c0b5051901261c88532803b0074085802b04de09ac1d1804906b6351c5e083bf077a31cc6a680610146045c04680710bd10186035806f003a01241ad83bb076e01ac02d826b04de0ef46a683bf18e62f0401582d3184e00646a780610532045c039858300fe00b45a1407f882609bc1358a7114ea09c402b870f0e321c5c052833f0b720e3473483810e39) (ReplayFast.packedGroup 6 0x25604a8bac8273006c03a8ba4823b302c08e8c0b173e006c09c8d01041a048c1e68cfb093233e208ec49d19f6230406d4119827e04d206ec20d0259036e24d8cf88197169c5cd8b6507fe08342de8b950b6601fc06584530cde37540778499172503161598bc88183039c057c31902da00fc0be402580e6383c0c28025043d00a6014808319a5029623a80e681470474300409d97220464574408d8f5a322a040c147015101d600682b08097091c073401b803601d4025407983023202034c6430892163a026c1fb1909006e00d80e7009316445e0800b195100de607808317f100c60048b24805b32140078cf480370e940e3813d0036095c1db83bb040201fa00dc01b038e04f412c830b014a06f401884b70592054c07882c507460eec183832f069a0d3c040803703ee125c016804d01460124109837103560fd40e182e10bd60232018c201027a00c41b9836f081a03041c3805b035207c4161807900d100c609e825904020e8c1db83bb077e016c01b8259058600c40dd8069014601241b880c10356070c04e40a580f6006a04bcb3b000e324a024c0af00f2069c31881a8806f0c3c0a1800f01ba319200dc259003500d665880091655006e01b801b038e00d402481fd192a0654675404997e6003c60d4035858e00dc24e81c7012e0c2c0e3804903d600d4041802b042d00d601a8c808093003c0068b7d170a0f845ca403784b20c9c02483bf05420efc25b8037014a036a04bc3bf0646285404b80c4864f012403a82c7827a071a14bc297001e002458f4297992a001c59e40b590860a5a024c2c7009202d40e3830b8616003c1e542c7816a04c20e7c1cf15f6003c58041cf800e00245fa4131838e04c4003800b15cd04c657d800516c902d60e38131016a3154007800718de012458c40b5858e02d463380c718c902d60038329064e073c05a4329801e00ac63b42c7858e314a193c04916350b1e1638049000e2c5a163c00b001e2e02113c2270b450a7e65a800d17350a5e1c18c8084d32e6c0028b2e8263012c0e381e1026209a40948c9484d311c40158d54826307840e3800f001a2e1c007802b026107f6007800d170d07860f081c703eb32040058b9e83c3071c0e0c00f030300345c24151841a0602040c659052e020410981f503c1037663180dd18cd050e0fe816b18e9008e18c8022826331942388ce881bb0c640b581c0809703a402540a586760a8414f82c70285012e1c88ddb01ba23240258131014903b60a881690746102c0764231841a048a06ec46501b904f6123813c80eb0efc03a829e83fb31dc63a81fd18f1054618c815110720cda0a8c48304d21b62083ccb1066e32ca03ac3bf00ea376a06dc3bf08c20cbc22e80db06460cb206ec0cb02a100d667f8c6919fa2e7c0e88230805311ec0418029093a335c0838c9b038e2fec01a8c5d171e11d40028cab01ba2c9a01ac31902d6020c2d180350c31041e041849d19ae2fec18c816b020e0bd401ac5e31ba2014c2ea8035171d041e24e8083020e335a07fcb27000a2e3a014c083005232ac23a81c68053020c65c83271936127466b808301fe2fec12f83110c321b34332802881ff0c44041854903fe03fc5fd4327810632e40418bfb064b097c17a41af801606ba16cc419104a37a2167c00b0d4a15b211fc007045d0856005800f177d0726188816309f9041e0c48214815722b42b7848d0cda0a8c1d18d9d0155027604685ed00e5020e0ca80e7000e002c007809d16d62b9c041810716e6044c24e82ab16ed041e5b68b6f11720b8c0be8311093a2dda041c0eb01062dcc06e8b79020e2d8a0cac0e70253058416c41158a2200045734105847e199a07fc48703920e5406f843b074103c60a982c9098a128c41440ab905214ec50a409d8156002c07f8b69015603fc08a800b176a002c04e8237177102761988161001622e407582e31766041418980f101390456005800f176103fe0558e83038607ec08a800b001e2dac5b78b73093a001c0058b7715ce03ac45c8b6d05c60ff2055c1c70156307433c8e83093606b40e18c3b028203fc3048d9d062a127461e40ab8156127424d82cf032902ae055816b02522ed2055ce83038602aa00dc39100350c8e1df868e85b30b6402740bb817600f2102c20505e90c7e12f818c85ab0c6c0b5814a839708ec616419585aa3602038c11100e1061e5e682f31acd042657a82f316a903ce0058108816b02d407980d2825f0c6c0e582f4821304fc0c481610c32189c084812f0332061a06fc1610a960652050c31b0886028406f431d863605ac334856703861092185cbf5001a2d9217eccaf001a2e4a10bccb3001a2e6210ac61902c6085c10a42f9801a039a066c3a3019a1a3a110c16304410bde0a3811a83f7062c0718d9d03f5088605c883904410bd630c862704210bce0b1812881af197c70880d684670c6c11940d781ae194a05dc1d701750bc618d816b109d082e003820a85db30fc2b68b7085b303c408d42d7978a07cc61542d582c2115a169c14102350aae0b1804e8417044402241f3801604fc0f941218226000208dc249105d018e2bf81208043063432f81910c6637bc2e4800702360aac37880210416000435c80628037012c00d42cf8312189a136c3ad04d900ae0e7802a83ff058c0ff428786220a1a0d7c13f035d)))) (q (q (ReplayFast.packedGroup 6 0x9dc18e8b64812f126c645408b9926301c2aa80ab04ee0c7203ecc8102c601f2044c31b02d2040406684428097012c2c684a8809700546544049802a012466b8035045d0126025804880fb32ac1888c9504e217dc657849b19690146640807d025d012600a804916423204028813d195a05bc0cf4049802a32a45928009054e01245fc407d99560eb4659406d87ea015a00ac01519960c7c600406797e204ec603405787820dca021c31105c219b46ce817710720c5200bc27d011602f444b4015803e010c00b801500ae326c1888bfb02d2321c03e8c5d00da081423f82f5025e198433a86cf0bc60e9c1498e810992014c02a8345082e04ec070405780ae0224033824b064a2f9a044c03d04da32440448c04807b075c01e850b0406025c0bb80a107fe301a02bcb8701822fca00ac01500ad01b61da81d50391015e0218c8702c60c44147817902e601b200ac043002e0054056805700ce01441258c5f01e2093c24d859e80cf092c6294057962a2c742b983af03921b2c597401580ce09b402b803d0a16080c00a81c6818b04bc603409797e202e46494015812e05dc1ff8c07002a2cba04bcbf10172025a02bc31119222cb4602816301ba014c02b8b9880cf0c4458f8c7f02c62fcc06e806700a502e61ff8122815b092c62a406780ae2e1a021c0170086331464c806718b60ebc642812f17f1019e6628c99051e321400c816305a220a408581670c3218546d58137040600f406b8cce80872c940738033800a2e3200ac31b02c611fc17a86610bc60a4c00a8052802f005c0198391051a019c145403397f200cc5c6401780863314643831102c6005c62e81cd062a19a430c82a31ba20c1200bc043198a321c00b807d971e01f45fd408981560344062407d8622097c0448627015a20ba00bc0870086321c6628b27002e2fea036cbfb164e2e3c02b87ab00da0e24144401782c60c4412f80890c32189c36686af0c0a17ec264801700ee159a021c04300fa0c4405c824b01e2314c0b185f70936319a05cc0fb05820e8c50a81c3017102b601f80aa80fb321403e8c5b075e07342428bf880fb010c03e82cd190a032c16880ac80fb32141478cc9171a053c5fc817902e6051c178404380860c4403e80fb02c617dc044849b04d103ee18f8bf081e3314c1398c6080fb03c41338c8b04ce0c440b4807d05820e8c12f8ce10c321b3418a84c903861242078cbf104e62ffa021cc85164a03c4664816301f6010c663814b0c422fe42fd820d0936334207dc31b17f103c65fc8233198e0b540c540dd8bc2177c32e866d02b102261d085b50b2901fe0bd867080fb0eb415d84dc806706342f1831b02d205b42f2803300a5017e0c885610959012618d8594803332dc03f8c99198e0124662805f19520a940ba8ccf073212941d18c5b093e075c0d685230a5200640df8ccc80bf33146428c9900be333c05b84991992331403986f7031a384432f80e3198e280c50384bb199a01f462d83af0a3e0a541a1836706720aa41bd843508b2194423f832080fb333424e80dd19a1017e6428cc700be05d459282a301b201f46668c5b03aa0222024ccc7003e32a4152839907460dbc1ba80490a1d03762b0803d04d60552065cbf90636147c62d80c580fa0a8c18e407f990a32641108cca80bf094c0c540598746393a012c01b00b200945938b8f000a071a02cc14d004a039c00d800b15e900b6016805919320acc5da405981d200b402f807f018a12dc0a983a3060e016403a8b8701060a445de405982a60c1c64a8bb1010604fc69583ff07d20162062c07f018a0be45c38bb9046e2da2062cd27192a0b3c5d8407f8036349464d8bb705d604fc1728627105e307a02fc0e900be00b46758a251446302463f8b9d027e03ec17582e50c1a189c70d81a1026a07a40ad81650432205472c8183041d017e016801b19dd00b6074802500be00b40248b8d17f205840f7818919a2189c0b8849b1991017e255802d004a020c6a7804903de309a016c025018a032c67a802d190a34545d1813f00be344c5d1813f181e05b42d38d110be216cc24c820d00fe343c22d839d035a0492065c0c5004a33d40168c85174604fc0658c6b01e234341118d0f0936037468b40cb83a20ec40c9819b071d017e10e8274808f017c02340c5804a006c685402581d2031417c8181004a0314065811d02722dcc25b815307460c1c1488b7a827305842558b9b1722134c2fb411d8302009408e813905722dea08ec0e3046e04720c0c025018a050c041813981c62d9408ece2d0056226c5cc81c3039a2df41e38a1481e7058414240cb818a0094065807500362e3c15c8bde8197006c23a808300522e3c0a982eb060e0e82062c02501960474062813901e603c416b8cac81e7315c5c080f317d104e61068471061607e2062c0c51969047600d811d0272083407a8bf503de031c0b08471042e17dc11a8c56827332d411b8c30823b32ac15c8d50819700940658083195a054c183849d1962126c0b18377195d032e012808317121274658832b0147126c657409585de060a012c11d004a01d409c8095175e0ffc106818101462e9c15b81410195060609c8095175e0ffc5b385bd09322ea204ac49d093601d45d38ba911822d9a012c139012a01d45d68baf07fe0834012409580ea02520a1c00d038d) (q (ReplayFast.packedGroup 6 0x9c6494005800a00ac00c8009002632fc65b849b118232f2009c019000a00ac24e80098502325c66189fb13fe13b40b081ef041a38e43138dd11c2232dc1ff85f71baa0c0c1268317061a106c1e9827b1cd5001601c800500561b8c0168013006a05ac11780310632126c1bb8008806b32846658cb1006a2cac0b080b30006041430c86c30cae339402e849b19b609fc66f40138dc600b445e80d909360b8c15e803f02d600ec18c85d5008219b42ef8d9d00a6077400988c1165100ee06c82bd005a00ea020c8bd05c609842ea403f965600fc66d403b964a331c1e4806b0c3100e60158039009900c6654802d006100e6002802b00820a04016803b052e00e410680568077000c33a803b07fe0ab40f78ca08077339c01d8ca480af00e405c8034800b12740158005009b33441408c99005a00cc0f740058056039c026802d000a04f4134820d1c720e7c1ff85d10c49013624c8659016e080c14f82fd07fe38e41e6862701de040a015c019005632dc0fd8c97009a32fc01d8019196e02bc5c5403b8632058401d81ff0166041406f86cd00ee1322026c0190056126465e82f7171500ae0fd802d005604f4073402b809a00ac0fd802d0936039c03f808e809b00ac1b586f506ea127424d80b105f612fc727403f81c638b4223402f87fe00ba004ccaf00122ca2015c04d00ae00ac0c1811b08d2039c01f846a80af013402b8041812e077c597816101c638b402780e7031a178c223801319ba014c15e830700b2010204bc04d004e015e026801901fa330a026c057009901fe071862902c205c404e804e80570a7c0734019802e00540158019093a321c03f8281193501fe00a807f19b2331412f8627011b05842c9401980f2006404682dd1925023664280198056006403c808d05ba0a04652408d8596023200cc079003200ac0468096803300ac00c80978502326200cc02b017a0a3c02b8255003101fe6558cc506261eb403dc49919a900ae0158079893a0052015c017005601fc03d8097190201e4254409780f600ac046c0f3053e08ba03dc02b002e01ec03fcc8701e6336203dc02b00f6324c6478c85041a0c4c1ff807f05c101ee07980a480d700cc0c4402b805601ac65282dd193101ae0718e2d0c5201ac1088c8480d7038c3148e2d062603941088c928057005400b8c87093200aa02dc0c3033a016a015ccd500d6046a00bc017067a00ac00d8cc3018a320a015c015002e00ac24e8229190a015e0798cd08057005c015831f009b07ec64c402b8142321200bc01b06ba005c00a8cbf19060134661802b198201ec64b840f00ae089c055402b802a006c015404d8036031200bc01b0932005c6538cbd012e32da00bc49d002e0134046816119320a14668408d893202fa00bc4990626005c046816101820a1465a87ad19c5030618980c0802f0c4c24c8016818b058414280c4805700ac062c1fb192d030664a87ad193d02fe6498c7f191608340c78dab0b0a2e1205ec16100560a14674404d893201341898017802e02360468c80802f0c4c00b40b58ac2064435f869116c902ae62e801b18b1015618580e6809305a418d818d0536038c02485e3075218a4029805508ae188c11580aa815b080c12e40ab87f60352053c2ef02b9029618f8cd0814704fc16d40a186260a640e9409f841a0972002cb1f000a2e1a04bc243001b00345c5408f965200145c9403380662c92045c5570dee01ca044c20d1bd5021e005800715e501f6005800715e901d60a084b080db05040ed4069827e2f82028c20d00a1019e106811880a3092408c4025804a326a025c015197d01261e8818a80870bd46e885d4807b01d45c74025804a331201cc6411969005600a803c802f11fc102866104c9005601c804900f6012400b828f009605e41888039002a01440b48067008605cc143800d00d214245c381690a920c441ae840f06e622441d184431002023c10482e7086e162434b840480d306dc43a83f318fe0b7c6514067881e0dcc1d181c50cba21cc051405186160a1a024c04b00720abc0334017802a00e40258087002e0124028804382d21524188835d0c7e0e8c2218347091a22fc047822d05ce010a028c4f709362ffa024c54906220d745fa8169081e0dcc1d18443068e123445f808f045a105c021c65d014e152a00bc28f009605e41888039002a05cc028809f04b601a4021804902d203b444c80171921010e649808b0b16010a024cc0500922fc2028c31100a201b402b83f505c219b46d78293038e09dc0be406d80da071c0068067011202fc6528ce90056324a036c31100da015c1fa82e10cda36bc29c8afb165e08c458f406d838e0a5c05a81cf00122cbc0638b2c80a3325465a8bf5041a041c036812280930c440b180430b16098a01cc039007b00546588569172900e600a8039195611d42aa403980720054024807d007a014403e408b818a324a03ecc57075e32a42b988bf196a19847168e8303860c54640404980720054024807d007b071c125803d047a0bfa03ec04900a309e462d404998ae325464083af039a0724654403d8622092c25c8c5e807300e400a80a5195500e600a8049009601f4028803d007202ac1758b9916ca0eb4097403997e2324401c82eb170901465fa803d00a101f600a8049009601f427b82830116025c2aa80ab001a) (ReplayFast.packedGroup 6 0xa0c60b402b8046304424c8c15012a2d9a00bc49d051e303c353818d1ba2126c00b4029981e00140c6802903722bf2014c02303be3042013c023004b065c0094023981e008c002811716cd008e00f8c0a804300045e4401d80162e8a007cca701063502006c00f0019006615c8012802f2d9c08f8c14802b0acc0024013800a12ac0098005002a005c0008083031a384400c813f0242046c6158c31028a309a00cc001032a2daa00bc001002e04fc112811b1601005e577820b16d5004e00a8005002e006c00c801d027e03a4009401d80362f0c0758bd88033006c09080011785005e00d8017022201f4112804516e1005e00d8b0703e62bd200ac0150956001200ac005002a00040ca8c1a802b000400280171a7a00546134017800a065461280050616072c0028083186204ec24c8c2e802b04a42aa4013823630a2000c0010023020c0024001803e0004002801100260054090823716de03f45bd4015832a312c1798b72802700a409f83b3046e2f62008c49900210006008800500261264000818f0cde005c45c82e3002a0bcc4568bd4802b35dc18f8c428003005400c82d111720b8c0c7866f0002042c414801d05e622b45c1401d98fa0c7c5f6401988f60054000811100320bcc11c804915cd00665a7831f161900060718e2d055600043578b76802700140088013003203ac24c8186803300141288b45044a2f3200bc0170222042200bc2ab188600745ee401380220014009849901d6005c1798d5d005e35c200bcbd317962db40118bd0802700440028013002e2bc40f98b02802f0444000804f02c22db2009c49906d60b8c0c680170306004c073401783722d841798af88023006400880050042009445e82e3002e34e415c8d8e802f06346e8802702422f9415c80171a69009e6bf80171b2500960028011003200840718637004a04845f282b9177500966c98d3b01123642010c1410322038c1698def1c5a00846fd809b024209740cc8b6880430b4c12e8c4f041a308200cc011004e001401280191b0e044c0008bda803300140138011004a00646bf812117ad006600280270022008401280e31c5a00ac11b8dfb0386314400c80bb013100ae6c98d6901ca0c4c6244025816e00940a080b705a600cc0898d8d1b1630e40f28bd8804b050407182d30c5200cc089810d021e009461c845704ba02a40af8141189e03941038309189a26ec325805e804b35ac6ac8d6d03ca2f3a010c0250022009c002802b032237bc010814107ee2d0415c8b56805700940088005006206446f7802a804b00440138005004a00d4010cd8716a635940108d74806b01c4019c19101a637bc12e81c3034a03e2012c0b7004a00c60c88def047e2d642b68af6804b05040c880e31bde38b41fb8031169602b40124031828206446f783f700e61bdc07186291c5a115c12e8e0d02ae080c0128b5d16be2d6c02f856101ca13340318552804b37ec04d81c3034500460088025000a038c31480311a72363c0338bda8063004401888b905c6009c01c8004802300c416880d911720b8c00281910d7e00dc002802500620b4406c802708f622e417182d30066005436a839b01620c04208833506aa097400884c5048100ce0a081910d7e12bc0c68dd101c618a4019817d08ae049c6ea40339a5a358c0f18d5e8063001401380250062095406c82a3117a0b8c071818b0c5236bc019803b05260fe401a8c41011a34e201ac18b1b5e00d422a8d82806706446f7814105a60fdc57f8b1302a22c42018c025004e00140198031007600f411f8b4c807b06346e8818b1b5e056407e8c50807734bc61980f31add009605b802511721b541cd80b100b60d5419a841105c6065c0138005002201bc0c8811b0d7e00dc620401191720b8c0a780110073038c01a86291876028c417401191720b8c008847b02820b4c071825d00da0644054862904361afc09984af02be033c03286d10f4a39642a7820e804b001401280270062001201bc2d3010a01d201ac18d1ba2005c1fc817c806700c46ba8c41063e3592018c1911bde0504169803107ee058c5818271160900c60718629032218e46f7847b02820b4c1fb8b0f1626252402f81ed01ee115c1a0817f036a06cc048402b82820b4c1fb8b1305722bfa014c191023637bc176402781d200141288027005214440008b748053046c11b8068804f06446f7814105a60fdc08a402583f603245854019988230cc61d814917d5005e1ff8dd4802b062c0398e0f1b5e118a009c087006500260e081f4800b00140048bfb0026006c03c8bf6802700140048bfb00362fdc00a8499000a2fe40028bff002600245fd801f01262fd41fa8dce802700140048bfb00362fdc60380150932004c0028bf88027001460180b517fd0026002800917ee004c00a4009800a002400b802d026200da00bc00500263004002822117e1004e24e80098012001402a4009800a301c07e8bf8800b005c00c80051972321c0048025198a126c66a801319560ba4021859a802733140148025093a0dac66b82e30085002600b8005198a005c00280091956006401e8cb88013005c0028cc5002e001400c8cb901d22c9c07f8017000a336464380090046335a004c017000a321c0b0807b03b22e3a002c009000a321424d8c8b093a23046464009800a321400c80051906))) (q (ReplayFast.packedGroup 4 0xc40068001001e00cc68180fd0005003e000800f003a0004641801f027e06440968def0406008c15a83330055003e2a480011906007c09f800b09da126c45e8d0705c6038c00d806c800300040078cc3003e009465e849d0102012a012c001001e126c661400f801a000400f800f19720ffc0f38036801f32dc000c001004a12ac0074025804a007e5e58ba100022e2c10a81c68037176c0234019823e19ac6f780a7040600640d4400d803600140ca801f00360034002802f002230c417c8b7a801b003400d8011000a00a40138c2318a2102407a4029800a065400dc029000a039c005801b174100be04f8012804b01440094019835a0ad2006c00d004a006400180a1004d0066006802506ba00bc00d800d035e2e82006c03d003e126c00d800d1a82329c00c8cf2801b00f400d800d01cd00f601e8004807f0784001403d807a006401e801f093612ac0ca8c30807b007c01e858719d500f624d8033041a04ac00e807307260184049403b857200ca014c0e70052002201cc55f011500de0008ca6806b09bc598403399260acc5d74031895633ca017cc870036320a015c01319d900a60018017863e005a00ecc8f05662eaa001cc8501c60074001402383620ad200bc01718162d9c0a18c0e802f00a46068c0f0046304400b8c190056) (q (ReplayFast.packedGroup 3 0x140038003002e00b4000818d03722cdc24d803a800f000c00b802d0069000e0058003001a001c01983ff0012006400e8659037e003c2828375048900660068003000e00cc00c85f50015003600182b3001600045d3800d05b100661598b9e801f080c01c8032801b000c1ff801a801700340d78ba4800f001c00484a8800f036c000c03f000e007c000802d01ce002c00740078032000c00f80010476001c00581df15d50066006801f0002008c68c80e30c1e1bc459a82bf00060a745d283070031008e00f82510001007e147801780060acc00b80008037126c01940178956005c5cf400f800e2baa000c0011906) (ReplayFast.packedGroup 1 0x28003000e000400a84ab001208340104009800603d4002400780220002001c0130003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22066 : (runProg 6 (evenMask 217) (s22066,get4 s22066 0) p22066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s22066 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5192,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1458 96),(R Z6368 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2316,(R (R Z7091 u71 71) u82 82),Z2316,Z2316⟩,Z3460⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5536,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z1736 u50 50),Z6556,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2647,(R (R Z7491 u82 82) u83 83),Z2647,Z2647⟩,Z3699⟩,⟨⟨Z941,Z5811,Z941,Z941⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6738 u71 71),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7596 u83 83),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3878⟩,⟨⟨(R u32 Z1216 32),(R Z6058 u70 70),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2158 u10 10),(R Z6922 u70 70),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3222,(R Z7808 u101 101),Z3222,Z3222⟩,Z4742⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5332,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1535 32),(R Z6400 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z7122 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3519⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5580,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6600,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2734,(R Z7518 u82 82),Z2734,Z2734⟩,Z3760⟩,⟨⟨Z1015,Z5862,Z1015,Z1015⟩,⟨Z2001,(R Z6796 u82 82),Z2001,Z2001⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7627 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4031⟩,⟨⟨Z1281,(R Z6098 u70 70),Z1281,Z1281⟩,⟨Z2183,(R (R Z6962 u70 70) u83 83),Z2183,Z2183⟩,(R u112 (R u96 Z3309 96) 112),Z4805⟩⟩,⟨⟨⟨Z267,Z5412,Z267,Z267⟩,⟨(R u96 Z1606 96),(R Z6433 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z7153 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3596⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z5700,(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,⟨Z1850,Z6636,Z1850,Z1850⟩,⟨Z2797,(R Z7537 u82 82),Z2797,Z2797⟩,Z3813⟩,⟨⟨(R u21 Z1102 21),Z5946,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2044 48),Z6832,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3099,Z7740,Z3099,Z3099⟩,Z4375⟩,⟨⟨(R Z1355 u82 82),(R Z6152 u71 71),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2231,(R (R Z6993 u70 70) u101 101),Z2231,Z2231⟩,Z3335,Z4902⟩⟩,⟨⟨⟨Z366,Z5479,Z366,Z366⟩,⟨(R u96 Z1654 96),Z6514,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z7315 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5759,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u5 5) u53 53),Z6704,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2878,(R Z7559 u82 82),Z2878,Z2878⟩,Z3852⟩,⟨⟨(R u21 Z1160 21),Z6006,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2105 u9 9),Z6880,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3163,(R Z7774 u101 101),Z3163,Z3163⟩,Z4639⟩,⟨⟨(R Z1411 u83 83),Z6288,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2261 48),(R Z7022 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5214,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1477 21),(R (R Z6372 u82 82) u101 101),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u77 Z2328 77),(R (R Z7096 u71 71) u83 83),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3489⟩,⟨⟨Z519,Z5547,Z519,Z519⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6568,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7495 u82 82) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3706⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5816,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1978,(R Z6742 u71 71),Z1978,Z1978⟩,⟨Z2999,(R Z7601 u83 83),Z2999,Z2999⟩,Z3882⟩,⟨⟨(R u96 Z1232 96),(R Z6068 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2167,(R (R Z6949 u70 70) u82 82),Z2167,Z2167⟩,⟨Z3234,Z7819,Z3234,Z3234⟩,Z4760⟩⟩,⟨⟨⟨Z187,Z5362,Z187,Z187⟩,⟨(R u32 Z1574 32),(R Z6410 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R Z7130 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3525⟩,⟨⟨Z590,Z5586,Z590,Z590⟩,⟨Z1826,(R Z6604 u101 101),Z1826,Z1826⟩,⟨Z2754,(R (R Z7523 u82 82) u101 101),Z2754,Z2754⟩,Z3764⟩,⟨⟨(R Z1040 u83 83),Z5866,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R Z2024 u101 101),(R Z6801 u82 82),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z3052,Z7693,Z3052,Z3052⟩,Z4119⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R Z6118 u71 71) u83 83),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2200,(R (R Z6967 u70 70) u83 83),Z2200,Z2200⟩,Z3319,Z4817⟩⟩,⟨⟨⟨Z308,Z5416,Z308,Z308⟩,⟨(R u32 Z1634 32),(R Z6437 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2430 112),(R Z7158 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3616⟩,⟨⟨(R Z697 u10 10),Z5707,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1854,Z6656,Z1854,Z1854⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7541 u82 82) u101 101),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3822⟩,⟨⟨Z1114,(R Z5957 u71 71),Z1114,Z1114⟩,⟨(R u112 Z2058 112),(R Z6856 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3105,(R Z7744 u101 101),Z3105,Z3105⟩,Z4483⟩,⟨⟨Z1371,(R Z6166 u71 71),Z1371,Z1371⟩,⟨Z2236,(R Z7000 u70 70),Z2236,Z2236⟩,Z3351,Z4912⟩⟩,⟨⟨⟨Z398,Z5500,Z398,Z398⟩,⟨(R u96 Z1658 96),Z6528,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z7322 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5781,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1930,(R (R Z6717 u70 70) u82 82),Z1930,Z1930⟩,⟨Z2891,(R Z7566 u82 82),Z2891,Z2891⟩,Z3859⟩,⟨⟨(R u21 Z1164 21),Z6020,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2110,(R (R Z6890 u70 70) u71 71),Z2110,Z2110⟩,⟨Z3167,Z7782,Z3167,Z3167⟩,Z4667⟩,⟨⟨(R u32 Z1424 32),(R (R Z6352 u82 82) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R Z7058 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3422,Z5092⟩⟩⟩,⟨⟨⟨⟨Z141,Z5277,Z141,Z141⟩,⟨(R u77 Z1498 77),(R Z6378 u82 82),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R Z2342 u101 101),(R (R Z7100 u71 71) u83 83),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3498⟩,⟨⟨Z544,Z5561,Z544,Z544⟩,⟨(R Z1787 u3 3),Z6576,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7499 u82 82) u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3735⟩,⟨⟨Z992,Z5837,Z992,Z992⟩,⟨Z1989,(R Z6746 u71 71),Z1989,Z1989⟩,⟨Z3018,(R (R Z7608 u83 83) u101 101),Z3018,Z3018⟩,Z3983⟩,⟨⟨(R u96 Z1244 96),(R Z6076 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2171 74),(R (R Z6953 u70 70) u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3260,Z7834,Z3260,Z3260⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5374,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z6420 u83 83) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R Z7136 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3557⟩,⟨⟨Z616,Z5652,Z616,Z616⟩,⟨Z1837,(R Z6614 u101 101),Z1837,Z1837⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7527 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3771⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5871,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z2028 u71 71),(R Z6807 u83 83),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z3060,(R Z7705 u101 101),Z3060,Z3060⟩,Z4255⟩,⟨⟨Z1316,(R Z6134 u71 71),Z1316,Z1316⟩,⟨Z2205,(R Z6982 u70 70),Z2205,Z2205⟩,Z3323,Z4853⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5427,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1646 96),Z6494,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z7166 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3620⟩,⟨⟨Z742,Z5743,Z742,Z742⟩,⟨Z1860,Z6672,Z1860,Z1860⟩,⟨Z2843,(R (R Z7545 u82 82) u101 101),Z2843,Z2843⟩,Z3826⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z5980 u83 83),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2067 112),Z6863,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3121,Z7753,Z3121,Z3121⟩,Z4563⟩,⟨⟨Z1376,Z6256,Z1376,Z1376⟩,⟨Z2242,(R Z7005 u70 70),Z2242,Z2242⟩,Z3359,Z4957⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5507,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6537 u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2483 112),(R Z7345 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3666⟩,⟨⟨Z895,Z5786,Z895,Z895⟩,⟨Z1943,(R Z6722 u70 70),Z1943,Z1943⟩,⟨Z2959,(R Z7584 u83 83),Z2959,Z2959⟩,Z3866⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6032 u70 70) u71 71),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6894 u70 70) u71 71),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3184,Z7793,Z3184,Z3184⟩,Z4715⟩,⟨⟨(R u96 Z1440 96),(R Z6360 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7082 u71 71) u82 82) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3433,Z5137⟩⟩⟩,⟨⟨⟨⟨Z158,Z5312,Z158,Z158⟩,⟨(R u32 Z1520 32),(R Z6386 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),(R (R Z7106 u71 71) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3505⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5565,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1796,Z6586,Z1796,Z1796⟩,⟨(R u117 (R u113 Z2708 113) 117),(R (R Z7514 u82 82) u101 101),(R u117 (R u113 Z2708 113) 117),(R u117 (R u113 Z2708 113) 117)⟩,Z3741⟩,⟨⟨Z999,Z5853,Z999,Z999⟩,⟨Z1993,Z6768,Z1993,Z1993⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7612 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4015⟩,⟨⟨Z1255,(R Z6086 u70 70),Z1255,Z1255⟩,⟨Z2179,(R (R Z6957 u70 70) u82 82),Z2179,Z2179⟩,(R u48 (R u32 Z3283 32) 48),Z4785⟩⟩,⟨⟨⟨Z262,Z5394,Z262,Z262⟩,⟨(R u96 Z1599 96),(R Z6426 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z7146 u71 71) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3563⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z5671,(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,⟨Z1845,(R Z6624 u101 101),Z1845,Z1845⟩,⟨(R Z2786 u114 114),(R Z7532 u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3794⟩,⟨⟨Z1095,(R Z5922 u101 101),Z1095,Z1095⟩,⟨(R u48 Z2035 48),(R Z6814 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,Z7713,Z3075,Z3075⟩,Z4303⟩,⟨⟨(R Z1333 u10 10),(R Z6142 u71 71),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2223,(R Z6986 u70 70),Z2223,Z2223⟩,Z3327,Z4870⟩⟩,⟨⟨⟨Z356,Z5455,Z356,Z356⟩,⟨(R u96 Z1650 96),(R Z6502 u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z7311 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3642⟩,⟨⟨Z749,Z5749,Z749,Z749⟩,⟨Z1870,Z6688,Z1870,Z1870⟩,⟨Z2853,(R Z7551 u82 82),Z2853,Z2853⟩,Z3830⟩,⟨⟨(R u21 Z1149 21),Z5994,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2074 112),Z6869,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7770 u101 101),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4607⟩,⟨⟨(R Z1407 u83 83),Z6270,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u48 Z2254 48),(R Z7016 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3378,Z5053⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5528,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1727,Z6546,Z1727,Z1727⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7361,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3675⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5792,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1967,(R Z6730 u70 70),Z1967,Z1967⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7592 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3871⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R Z6046 u70 70) u82 82),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z2141,(R (R Z6898 u70 70) u71 71),Z2141,Z2141⟩,⟨Z3206,(R Z7800 u101 101),Z3206,Z3206⟩,Z4733⟩,⟨⟨(R u96 Z1450 96),(R Z6364 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2306,(R (R (R Z7087 u71 71) u82 82) u101 101),Z2306,Z2306⟩,Z3451,Z5179⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z5193,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1466,(R (R Z6369 u82 82) u101 101),Z1466,Z1466⟩,⟨(R Z2317 u13 13),(R (R Z7092 u71 71) u82 82),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3462⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5538,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1737 u50 50),Z6560,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2648,(R (R Z7492 u82 82) u83 83),Z2648,Z2648⟩,Z3701⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5812,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6739 u71 71),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7598 u83 83),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3879⟩,⟨⟨(R u32 Z1218 32),(R Z6062 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2162 u10 10),(R (R Z6924 u70 70) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3223,(R Z7810 u101 101),Z3223,Z3223⟩,Z4751⟩⟩,⟨⟨⟨Z184,Z5336,Z184,Z184⟩,⟨(R u96 Z1556 96),(R Z6405 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z7123 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3521⟩,⟨⟨Z565,Z5581,Z565,Z565⟩,⟨Z1818,(R Z6601 u101 101),Z1818,Z1818⟩,⟨Z2748,(R Z7520 u82 82),Z2748,Z2748⟩,Z3761⟩,⟨⟨Z1034,Z5863,Z1034,Z1034⟩,⟨Z2002,(R Z6797 u82 82),Z2002,Z2002⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7689 u101 101),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4035⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6100 u70 70),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2189,(R (R (R Z6963 u70 70) u83 83) u101 101),Z2189,Z2189⟩,(R u112 (R u96 Z3310 96) 112),Z4807⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5413,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1608 96),(R Z6434 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R Z7154 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3613⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5703,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1851,Z6640,Z1851,Z1851⟩,⟨Z2807,(R Z7538 u82 82),Z2807,Z2807⟩,Z3816⟩,⟨⟨(R u21 Z1103 21),Z5950,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2047 48),(R Z6840 u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3101,(R Z7741 u101 101),Z3101,Z3101⟩,Z4411⟩,⟨⟨Z1360,(R Z6154 u71 71),Z1360,Z1360⟩,⟨Z2232,(R Z6994 u70 70),Z2232,Z2232⟩,Z3337,Z4903⟩⟩,⟨⟨⟨Z377,Z5480,Z377,Z377⟩,⟨(R u96 Z1655 96),Z6516,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R Z7316 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3652⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5764,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z6708,Z1924,Z1924⟩,⟨Z2887,(R Z7560 u82 82),Z2887,Z2887⟩,Z3854⟩,⟨⟨(R u21 Z1161 21),Z6008,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6885 u70 70) u71 71),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3164,(R Z7775 u101 101),Z3164,Z3164⟩,Z4643⟩,⟨⟨(R Z1412 u83 83),(R (R Z6349 u82 82) u83 83),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u112 Z2269 112),(R Z7023 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3388,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5225,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1481 21),(R Z6374 u82 82),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2333,(R (R Z7097 u71 71) u83 83),Z2333,Z2333⟩,Z3491⟩,⟨⟨Z522,Z5548,Z522,Z522⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6570 u101 101),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7496 u82 82) u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3707⟩,⟨⟨Z989,Z5832,Z989,Z989⟩,⟨Z1980,(R Z6743 u71 71),Z1980,Z1980⟩,⟨Z3005,(R (R Z7605 u83 83) u101 101),Z3005,Z3005⟩,Z3885⟩,⟨⟨(R u96 Z1235 96),(R (R Z6070 u70 70) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,(R (R Z6950 u70 70) u82 82),Z2168,Z2168⟩,⟨Z3235,Z7820,Z3235,Z3235⟩,Z4762⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5368,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1575 32),(R Z6412 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R Z7131 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3536⟩,⟨⟨(R Z591 u10 10),Z5597,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1828,(R Z6606 u101 101),Z1828,Z1828⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7524 u82 82),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3765⟩,⟨⟨(R Z1041 u82 82),Z5867,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6802 u82 82),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z3054,Z7696,Z3054,Z3054⟩,Z4191⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z6120 u71 71) u83 83),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2201,(R (R Z6968 u70 70) u83 83),Z2201,Z2201⟩,Z3320,Z4818⟩⟩,⟨⟨⟨Z309,Z5417,Z309,Z309⟩,⟨(R u32 Z1642 32),(R Z6440 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R Z7159 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5712,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1856,Z6660,Z1856,Z1856⟩,⟨(R Z2838 u115 115),(R (R Z7542 u82 82) u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3823⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z5958 u71 71),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2061 112),(R Z6857 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3108,(R Z7745 u101 101),Z3108,Z3108⟩,Z4503⟩,⟨⟨Z1373,(R Z6168 u71 71),Z1373,Z1373⟩,⟨Z2237,(R (R Z7001 u70 70) u101 101),Z2237,Z2237⟩,Z3352,Z4921⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5503,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2480 112),(R (R Z7324 u83 83) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5782,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1931,(R (R Z6718 u70 70) u83 83),Z1931,Z1931⟩,⟨Z2892,(R Z7578 u83 83),Z2892,Z2892⟩,Z3860⟩,⟨⟨Z1167,Z6024,Z1167,Z1167⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6891 u70 70) u71 71),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3175,Z7784,Z3175,Z3175⟩,Z4699⟩,⟨⟨(R u32 Z1426 32),(R Z6357 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),(R Z7063 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3424,Z5094⟩⟩⟩,⟨⟨⟨⟨Z153,Z5286,Z153,Z153⟩,⟨(R u77 Z1504 77),(R Z6380 u82 82),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2348,(R (R Z7101 u71 71) u83 83),Z2348,Z2348⟩,Z3500⟩,⟨⟨Z545,Z5562,Z545,Z545⟩,⟨(R (R Z1788 u3 3) u51 51),Z6578,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7500 u82 82) u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3737⟩,⟨⟨Z993,Z5848,Z993,Z993⟩,⟨Z1990,(R Z6747 u71 71),Z1990,Z1990⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7609 u83 83) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3987⟩,⟨⟨(R u96 Z1245 96),(R Z6080 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2172 74),(R (R Z6954 u70 70) u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3264,Z7836,Z3264,Z3264⟩,Z4774⟩⟩,⟨⟨⟨Z259,Z5378,Z259,Z259⟩,⟨(R u32 Z1580 32),(R Z6422 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R Z7140 u71 71),Z2401,Z2401⟩,Z3559⟩,⟨⟨(R u77 (R u69 Z646 69) 77),Z5658,(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,⟨Z1839,(R Z6616 u101 101),Z1839,Z1839⟩,⟨(R u117 Z2763 117),(R Z7529 u82 82),(R u117 Z2763 117),(R u117 Z2763 117)⟩,Z3773⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5872,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6808 u83 83),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z3061,(R Z7706 u101 101),Z3061,Z3061⟩,Z4279⟩,⟨⟨Z1322,(R Z6136 u71 71),Z1322,Z1322⟩,⟨Z2208,(R Z6983 u70 70),Z2208,Z2208⟩,Z3324,Z4859⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5429,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1647 96),Z6496,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3632⟩,⟨⟨(R Z746 u13 13),Z5744,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1865,Z6676,Z1865,Z1865⟩,⟨Z2846,(R Z7546 u82 82),Z2846,Z2846⟩,Z3827⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5986,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2070 112),Z6864,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7755,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4579⟩,⟨⟨Z1378,(R Z6262 u101 101),Z1378,Z1378⟩,⟨(R u48 Z2243 48),(R Z7008 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3372,Z4971⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5508,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1712,(R Z6538 u101 101),Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z7354 u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3668⟩,⟨⟨Z897,Z5787,Z897,Z897⟩,⟨Z1944,(R (R Z6723 u70 70) u101 101),Z1944,Z1944⟩,⟨Z2962,(R Z7588 u83 83),Z2962,Z2962⟩,Z3868⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R Z6038 u70 70),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6895 u70 70) u71 71),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3190,(R Z7797 u101 101),Z3190,Z3190⟩,Z4719⟩,⟨⟨(R u96 Z1444 96),(R Z6361 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R (R Z7084 u71 71) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3434,Z5139⟩⟩⟩,⟨⟨⟨⟨Z159,Z5318,Z159,Z159⟩,⟨(R u32 Z1523 32),(R Z6387 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R Z7118 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3506⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5574,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6588,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u117 (R u113 Z2712 113) 117),(R Z7515 u82 82),(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩,Z3756⟩,⟨⟨Z1005,Z5858,Z1005,Z1005⟩,⟨Z1996,Z6777,Z1996,Z1996⟩,⟨Z3031,(R Z7614 u83 83),Z3031,Z3031⟩,Z4019⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6088 u70 70),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2180 74),(R (R Z6958 u70 70) u82 82),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u48 (R u32 Z3284 32) 48),Z4799⟩⟩,⟨⟨⟨Z263,Z5396,Z263,Z263⟩,⟨(R u96 Z1603 96),(R Z6427 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R (R Z7147 u71 71) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3566⟩,⟨⟨(R u77 (R u69 Z658 69) 77),Z5679,(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,⟨Z1846,(R Z6626 u101 101),Z1846,Z1846⟩,⟨Z2787,(R Z7533 u82 82),Z2787,Z2787⟩,Z3799⟩,⟨⟨(R u21 Z1098 21),Z5930,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u48 Z2038 48),(R Z6817 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,Z7718,Z3077,Z3077⟩,Z4307⟩,⟨⟨(R u74 Z1336 74),(R Z6145 u71 71),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2226,(R Z6987 u70 70),Z2226,Z2226⟩,Z3328,Z4877⟩⟩,⟨⟨⟨Z357,Z5464,Z357,Z357⟩,⟨(R u96 Z1651 96),(R Z6504 u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z7312 u82 82) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨(R u77 Z763 77),Z5750,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1873,Z6692,Z1873,Z1873⟩,⟨Z2864,(R Z7553 u82 82),Z2864,Z2864⟩,Z3831⟩,⟨⟨(R u21 Z1151 21),(R Z5998 u101 101),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2076 112),Z6870,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z3133 117),(R Z7771 u101 101),(R u117 Z3133 117),(R u117 Z3133 117)⟩,Z4611⟩,⟨⟨(R Z1408 u83 83),Z6272,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2255 48),(R Z7017 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3380,Z5055⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5529,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1730,Z6550,Z1730,Z1730⟩,⟨Z2628,(R Z7370 u101 101),Z2628,Z2628⟩,Z3680⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5794,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1971 u101 101),(R (R Z6734 u71 71) u82 82),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7593 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3874⟩,⟨⟨(R u32 Z1203 32),(R (R Z6048 u70 70) u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2142,(R (R Z6900 u70 70) u71 71),Z2142,Z2142⟩,⟨Z3207,(R Z7801 u101 101),Z3207,Z3207⟩,Z4735⟩,⟨⟨(R u96 Z1451 96),(R Z6365 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2307,(R (R Z7088 u71 71) u82 82),Z2307,Z2307⟩,Z3452,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1471 21),(R (R Z6370 u82 82) u101 101),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2318 u13 13),(R (R Z7093 u71 71) u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3467⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5541,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1749,Z6564,Z1749,Z1749⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7493 u82 82) u83 83) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3703⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5813,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1976 u70 70),(R (R Z6740 u71 71) u101 101),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7599 u83 83),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3880⟩,⟨⟨(R u32 Z1219 32),(R Z6064 u70 70),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2164,(R (R (R Z6946 u70 70) u82 82) u83 83),Z2164,Z2164⟩,⟨Z3229,(R Z7811 u101 101),Z3229,Z3229⟩,Z4754⟩⟩,⟨⟨⟨Z185,Z5337,Z185,Z185⟩,⟨(R u96 Z1558 96),(R Z6407 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R Z7128 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3522⟩,⟨⟨Z574,Z5582,Z574,Z574⟩,⟨Z1821,(R Z6602 u101 101),Z1821,Z1821⟩,⟨Z2749,(R Z7521 u82 82),Z2749,Z2749⟩,Z3762⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5864,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2009,(R (R Z6798 u82 82) u101 101),Z2009,Z2009⟩,⟨(R Z3050 u115 115),Z7690,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4039⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R Z6114 u71 71) u82 82),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2192,(R (R Z6964 u70 70) u83 83),Z2192,Z2192⟩,Z3317,Z4808⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5414,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1628 32),(R Z6435 u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),(R Z7155 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3614⟩,⟨⟨Z671,Z5704,Z671,Z671⟩,⟨Z1852,Z6648,Z1852,Z1852⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7539 u82 82) u101 101),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3820⟩,⟨⟨(R u21 Z1104 21),(R Z5954 u70 70),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2048 48),Z6849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3103,(R Z7742 u101 101),Z3103,Z3103⟩,Z4455⟩,⟨⟨Z1364,(R Z6156 u71 71),Z1364,Z1364⟩,⟨Z2233,(R Z6995 u70 70),Z2233,Z2233⟩,Z3339,Z4905⟩⟩,⟨⟨⟨Z378,Z5484,Z378,Z378⟩,⟨(R u96 Z1656 96),Z6520,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z7318 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5765,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1927,Z6712,Z1927,Z1927⟩,⟨Z2888,(R Z7562 u82 82),Z2888,Z2888⟩,Z3855⟩,⟨⟨(R u21 Z1162 21),Z6012,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6887 u70 70) u71 71) u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3165,Z7777,Z3165,Z3165⟩,Z4659⟩,⟨⟨(R u32 Z1414 32),(R (R Z6350 u82 82) u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),(R Z7030 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3394,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1484 21),(R Z6376 u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u77 Z2334 77),(R (R Z7098 u71 71) u83 83),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3495⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5550,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6572 u101 101),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2673,(R (R Z7497 u82 82) u83 83),Z2673,Z2673⟩,Z3708⟩,⟨⟨Z990,Z5833,Z990,Z990⟩,⟨Z1981,(R Z6744 u71 71),Z1981,Z1981⟩,⟨Z3006,(R (R Z7606 u83 83) u101 101),Z3006,Z3006⟩,Z3886⟩,⟨⟨(R u96 Z1236 96),(R (R Z6072 u70 70) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2169 74),(R (R (R Z6951 u70 70) u82 82) u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3236,Z7822,Z3236,Z3236⟩,Z4767⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5371,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1576 32),(R Z6416 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R Z7132 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3553⟩,⟨⟨(R u74 Z593 74),Z5649,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1832,(R Z6608 u101 101),Z1832,Z1832⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7525 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3767⟩,⟨⟨(R u21 Z1044 21),Z5869,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6804 u82 82),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z3055,(R Z7697 u101 101),Z3055,Z3055⟩,Z4207⟩,⟨⟨Z1307,(R Z6126 u71 71),Z1307,Z1307⟩,⟨Z2203,(R (R Z6969 u70 70) u83 83),Z2203,Z2203⟩,Z3321,Z4848⟩⟩,⟨⟨⟨Z310,Z5422,Z310,Z310⟩,⟨(R u96 Z1644 96),(R Z6444 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z7160 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618⟩,⟨⟨Z724,Z5734,Z724,Z724⟩,⟨Z1857,Z6664,Z1857,Z1857⟩,⟨Z2840,(R (R Z7543 u82 82) u101 101),Z2840,Z2840⟩,Z3824⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5974 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u112 Z2064 112),(R Z6858 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3109,(R Z7746 u101 101),Z3109,Z3109⟩,Z4511⟩,⟨⟨Z1374,(R Z6238 u82 82),Z1374,Z1374⟩,⟨Z2238,(R Z7002 u70 70),Z2238,Z2238⟩,Z3353,Z4937⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5505,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2481 112),(R Z7328 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5784,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1932,(R Z6720 u70 70),Z1932,Z1932⟩,⟨Z2946,(R Z7579 u83 83),Z2946,Z2946⟩,Z3861⟩,⟨⟨Z1173,Z6028,Z1173,Z1173⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6892 u70 70) u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3181,Z7786,Z3181,Z3181⟩,Z4703⟩,⟨⟨(R u32 Z1431 32),(R Z6358 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R Z7064 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3427,Z5106⟩⟩⟩,⟨⟨⟨⟨Z154,Z5309,Z154,Z154⟩,⟨(R u77 Z1511 77),(R Z6384 u82 82),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2349 48),(R (R Z7102 u71 71) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3501⟩,⟨⟨Z548,Z5563,Z548,Z548⟩,⟨(R (R Z1789 u3 3) u51 51),Z6580,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7512 u82 82),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3738⟩,⟨⟨Z995,Z5849,Z995,Z995⟩,⟨Z1991,(R Z6765 u82 82),Z1991,Z1991⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7610 u83 83) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4003⟩,⟨⟨(R u96 Z1247 96),(R Z6082 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2176,(R (R Z6955 u70 70) u82 82),Z2176,Z2176⟩,(R u48 (R u32 Z3274 32) 48),Z4775⟩⟩,⟨⟨⟨Z260,Z5381,Z260,Z260⟩,⟨(R u32 Z1581 32),(R Z6424 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z7141 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3560⟩,⟨⟨(R u77 Z647 77),Z5660,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1840,(R Z6620 u101 101),Z1840,Z1840⟩,⟨(R u117 Z2768 117),(R Z7530 u82 82),(R u117 Z2768 117),(R u117 Z2768 117)⟩,Z3774⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z5883 u71 71),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2030,(R Z6811 u83 83),Z2030,Z2030⟩,⟨Z3066,(R Z7707 u101 101),Z3066,Z3066⟩,Z4283⟩,⟨⟨Z1325,(R (R Z6138 u71 71) u101 101),Z1325,Z1325⟩,⟨Z2209,(R (R Z6984 u70 70) u101 101),Z2209,Z2209⟩,Z3325,Z4860⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5430,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1648 96),Z6498,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2460 48),(R Z7309 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3639⟩,⟨⟨(R Z747 u13 13),Z5746,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1866,Z6680,Z1866,Z1866⟩,⟨Z2847,(R Z7547 u82 82),Z2847,Z2847⟩,Z3828⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5990,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2071 112),Z6865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7768,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4583⟩,⟨⟨Z1380,(R Z6264 u101 101),Z1380,Z1380⟩,⟨(R u48 Z2248 48),(R (R Z7009 u70 70) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3373,Z5001⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5524,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1723,(R Z6539 u101 101),Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z7358,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3670⟩,⟨⟨Z900,Z5788,Z900,Z900⟩,⟨Z1945,(R Z6724 u70 70),Z1945,Z1945⟩,⟨Z2965,(R (R Z7589 u83 83) u101 101),Z2965,Z2965⟩,Z3869⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6040 u70 70),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2136,(R (R Z6896 u70 70) u71 71),Z2136,Z2136⟩,⟨Z3201,(R Z7798 u101 101),Z3201,Z3201⟩,Z4723⟩,⟨⟨(R u96 Z1445 96),(R Z6362 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,(R (R Z7085 u71 71) u82 82),Z2295,Z2295⟩,Z3436,Z5148⟩⟩⟩,⟨⟨⟨⟨Z160,Z5328,Z160,Z160⟩,⟨(R u32 Z1532 32),(R Z6388 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R (R Z7120 u71 71) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3510⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5576,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6592,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u117 (R u113 Z2718 113) 117),(R Z7516 u82 82),(R u117 (R u113 Z2718 113) 117),(R u117 (R u113 Z2718 113) 117)⟩,Z3758⟩,⟨⟨Z1009,Z5859,Z1009,Z1009⟩,⟨Z1998,(R (R Z6793 u82 82) u83 83),Z1998,Z1998⟩,⟨Z3044,(R Z7619 u83 83),Z3044,Z3044⟩,Z4023⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6092 u70 70),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2181 74),(R (R Z6960 u70 70) u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R u112 (R u96 Z3300 96) 112),Z4803⟩⟩,⟨⟨⟨Z265,Z5410,Z265,Z265⟩,⟨(R u96 Z1604 96),(R Z6428 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R Z7148 u71 71) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3589⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z5692,(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,⟨Z1847,(R Z6628 u101 101),Z1847,Z1847⟩,⟨Z2795,(R Z7534 u82 82),Z2795,Z2795⟩,Z3800⟩,⟨⟨(R u21 Z1099 21),Z5934,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2039 48),Z6829,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R Z7733 u101 101),Z3078,Z3078⟩,Z4359⟩,⟨⟨(R u74 Z1339 74),(R Z6146 u71 71),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2229,(R Z6991 u70 70),Z2229,Z2229⟩,Z3331,Z4882⟩⟩,⟨⟨⟨Z359,Z5473,Z359,Z359⟩,⟨(R u96 Z1652 96),Z6508,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z7313 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3645⟩,⟨⟨(R Z775 u71 71),Z5751,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R (R Z1894 u5 5) u53 53),Z6696,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2865,(R Z7556 u82 82),Z2865,Z2865⟩,Z3842⟩,⟨⟨(R u21 Z1152 21),Z6002,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2083,Z6871,Z2083,Z2083⟩,⟨(R Z3154 u121 121),(R Z7772 u101 101),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4615⟩,⟨⟨Z1409,Z6280,Z1409,Z1409⟩,⟨(R u48 Z2259 48),(R Z7018 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3382,Z5056⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5531,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1733 u50 50),Z6552,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2645,(R Z7373 u101 101),Z2645,Z2645⟩,Z3682⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5803,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z6735 u71 71) u83 83),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2991,(R Z7594 u83 83),Z2991,Z2991⟩,Z3875⟩,⟨⟨(R u32 Z1206 32),(R (R Z6050 u70 70) u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2144,(R (R Z6918 u70 70) u82 82),Z2144,Z2144⟩,⟨Z3208,(R Z7802 u101 101),Z3208,Z3208⟩,Z4736⟩,⟨⟨(R u96 Z1452 96),(R Z6366 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2309,(R (R Z7089 u71 71) u82 82),Z2309,Z2309⟩,Z3454,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5213,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1475 21),(R (R Z6371 u82 82) u101 101),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2327,(R (R Z7094 u71 71) u82 82),Z2327,Z2327⟩,Z3488⟩,⟨⟨Z512,Z5543,Z512,Z512⟩,⟨(R (R Z1759 u97 97) u114 114),Z6566,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7494 u82 82) u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3704⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5814,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R Z6741 u71 71),Z1977,Z1977⟩,⟨(R Z2998 u114 114),(R Z7600 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3881⟩,⟨⟨(R u32 Z1221 32),(R Z6066 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2166 74),(R (R Z6948 u70 70) u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3232,Z7818,Z3232,Z3232⟩,Z4758⟩⟩,⟨⟨⟨Z186,Z5339,Z186,Z186⟩,⟨(R u96 Z1560 96),(R Z6409 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R (R Z7129 u71 71) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3524⟩,⟨⟨(R Z588 u10 10),Z5585,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1822,(R Z6603 u101 101),Z1822,Z1822⟩,⟨Z2750,(R Z7522 u82 82),Z2750,Z2750⟩,Z3763⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5865,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2020,(R Z6799 u82 82),Z2020,Z2020⟩,⟨(R (R Z3051 u115 115) u121 121),Z7691,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4047⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z6116 u71 71) u82 82),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2198,(R (R Z6966 u70 70) u83 83),Z2198,Z2198⟩,Z3318,Z4816⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5415,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1629 32),(R Z6436 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R Z7157 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3615⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5706,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1853,Z6652,Z1853,Z1853⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7540 u82 82) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3821⟩,⟨⟨(R u21 Z1105 21),(R Z5956 u70 70),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2050 48),Z6852,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3104,(R Z7743 u101 101),Z3104,Z3104⟩,Z4463⟩,⟨⟨Z1369,(R Z6160 u71 71),Z1369,Z1369⟩,⟨Z2235,(R Z6997 u70 70),Z2235,Z2235⟩,Z3341,Z4906⟩⟩,⟨⟨⟨Z379,Z5487,Z379,Z379⟩,⟨(R u96 Z1657 96),Z6524,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z7319 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5767,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1929,(R (R Z6713 u70 70) u71 71),Z1929,Z1929⟩,⟨Z2890,(R Z7563 u82 82),Z2890,Z2890⟩,Z3857⟩,⟨⟨(R u21 Z1163 21),Z6016,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z6888 u70 70) u71 71) u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3166,Z7778,Z3166,Z3166⟩,Z4663⟩,⟨⟨(R u32 Z1420 32),(R (R Z6351 u82 82) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),(R (R Z7054 u71 71) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397,Z5088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5269,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1489 u13 13),(R Z6377 u82 82),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u77 Z2340 77),(R (R (R Z7099 u71 71) u83 83) u101 101),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3496⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5560,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1765,Z6574,Z1765,Z1765⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7498 u82 82) u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3710⟩,⟨⟨Z991,Z5836,Z991,Z991⟩,⟨Z1988,(R Z6745 u71 71),Z1988,Z1988⟩,⟨Z3009,(R (R Z7607 u83 83) u101 101),Z3009,Z3009⟩,Z3975⟩,⟨⟨(R u96 Z1238 96),(R Z6074 u70 70),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2170,(R (R Z6952 u70 70) u82 82),Z2170,Z2170⟩,⟨Z3258,Z7826,Z3258,Z3258⟩,Z4768⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5372,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z6418 u83 83) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z7133 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3555⟩,⟨⟨(R u74 Z605 74),Z5651,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1834,(R Z6612 u101 101),Z1834,Z1834⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7526 u82 82),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3769⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5870,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6805 u82 82),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z3056,Z7700,Z3056,Z3056⟩,Z4243⟩,⟨⟨Z1309,(R Z6130 u71 71),Z1309,Z1309⟩,⟨Z2204,(R (R Z6970 u70 70) u83 83),Z2204,Z2204⟩,Z3322,Z4850⟩⟩,⟨⟨⟨Z320,Z5423,Z320,Z320⟩,⟨(R u96 Z1645 96),(R Z6448 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z7162 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619⟩,⟨⟨Z741,Z5739,Z741,Z741⟩,⟨Z1858,Z6668,Z1858,Z1858⟩,⟨Z2841,(R (R Z7544 u82 82) u101 101),Z2841,Z2841⟩,Z3825⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z5978 u83 83),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2065 112),(R Z6859 u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3115,(R Z7747 u101 101),Z3115,Z3115⟩,Z4551⟩,⟨⟨Z1375,Z6254,Z1375,Z1375⟩,⟨Z2240,(R Z7003 u70 70),Z2240,Z2240⟩,Z3357,Z4938⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5506,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2482 112),Z7343,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5785,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1934,(R Z6721 u70 70),Z1934,Z1934⟩,⟨Z2958,(R Z7581 u83 83),Z2958,Z2958⟩,Z3863⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R Z6030 u70 70) u71 71),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z6893 u70 70) u71 71) u101 101),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3182,Z7790,Z3182,Z3182⟩,Z4711⟩,⟨⟨(R u32 Z1432 32),(R Z6359 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z7067 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3430,Z5107⟩⟩⟩,⟨⟨⟨⟨Z157,Z5311,Z157,Z157⟩,⟨(R Z1514 u85 85),(R Z6385 u82 82),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2350 48),(R (R Z7103 u71 71) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3503⟩,⟨⟨Z557,Z5564,Z557,Z557⟩,⟨(R (R Z1791 u3 3) u51 51),Z6584,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2679 u115 115),(R Z7513 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3739⟩,⟨⟨Z997,Z5852,Z997,Z997⟩,⟨Z1992,(R Z6766 u83 83),Z1992,Z1992⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7611 u83 83) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4011⟩,⟨⟨Z1254,(R Z6084 u70 70),Z1254,Z1254⟩,⟨(R u74 Z2177 74),(R (R Z6956 u70 70) u82 82),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u48 (R u32 Z3280 32) 48),Z4784⟩⟩,⟨⟨⟨Z261,Z5393,Z261,Z261⟩,⟨(R u32 Z1582 32),(R Z6425 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z7145 u71 71) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3561⟩,⟨⟨(R u77 (R u69 Z652 69) 77),Z5661,(R u77 (R u69 Z652 69) 77),(R u77 (R u69 Z652 69) 77)⟩,⟨Z1843,(R Z6622 u101 101),Z1843,Z1843⟩,⟨(R u117 Z2770 117),(R (R Z7531 u82 82) u101 101),(R u117 Z2770 117),(R u117 Z2770 117)⟩,Z3793⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5914,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2032 48),(R Z6813 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3067,Z7712,Z3067,Z3067⟩,Z4295⟩,⟨⟨(R Z1330 u10 10),(R (R Z6140 u71 71) u101 101),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2217,(R Z6985 u70 70),Z2217,Z2217⟩,Z3326,Z4868⟩⟩,⟨⟨⟨Z354,Z5453,Z354,Z354⟩,⟨(R u96 Z1649 96),Z6500,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R Z7310 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3641⟩,⟨⟨(R Z748 u13 13),Z5748,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1869,Z6684,Z1869,Z1869⟩,⟨Z2852,(R Z7548 u82 82),Z2852,Z2852⟩,Z3829⟩,⟨⟨Z1148,Z5992,Z1148,Z1148⟩,⟨(R u112 Z2073 112),Z6868,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7769 u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4587⟩,⟨⟨Z1402,Z6266,Z1402,Z1402⟩,⟨(R u48 Z2253 48),(R (R Z7011 u70 70) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3375,Z5035⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5526,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1725,(R Z6540 u101 101),Z1725,Z1725⟩,⟨(R u112 Z2487 112),Z7360,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3674⟩,⟨⟨(R Z904 u17 17),Z5790,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1962,(R Z6726 u70 70),Z1962,Z1962⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7590 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3870⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R Z6045 u70 70) u82 82),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z2138,(R (R Z6897 u70 70) u71 71),Z2138,Z2138⟩,⟨Z3205,(R Z7799 u101 101),Z3205,Z3205⟩,Z4727⟩,⟨⟨(R u96 Z1446 96),(R Z6363 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2300,(R (R Z7086 u71 71) u82 82),Z2300,Z2300⟩,Z3437,Z5157⟩⟩⟩,⟨⟨⟨⟨Z161,Z5330,Z161,Z161⟩,⟨(R u32 Z1533 32),(R Z6396 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z7121 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3517⟩,⟨⟨(R Z563 u67 67),Z5577,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6598,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u117 (R (R Z2731 u85 85) u101 101) 117),(R Z7517 u82 82),(R u117 (R (R Z2731 u85 85) u101 101) 117),(R u117 (R (R Z2731 u85 85) u101 101) 117)⟩,Z3759⟩,⟨⟨Z1014,Z5861,Z1014,Z1014⟩,⟨Z1999,(R Z6795 u82 82),Z1999,Z1999⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7623 u83 83),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4027⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6096 u70 70),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2182 74),(R (R Z6961 u70 70) u83 83),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u112 (R u96 Z3306 96) 112),Z4804⟩⟩,⟨⟨⟨Z266,Z5411,Z266,Z266⟩,⟨(R u96 Z1605 96),(R Z6432 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z7152 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3591⟩,⟨⟨(R u77 Z660 77),Z5697,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1848,Z6632,Z1848,Z1848⟩,⟨Z2796,(R Z7535 u82 82),Z2796,Z2796⟩,Z3810⟩,⟨⟨(R u21 Z1101 21),Z5938,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2041 48),(R Z6831 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3080,Z7737,Z3080,Z3080⟩,Z4363⟩,⟨⟨(R u74 Z1343 74),(R Z6148 u71 71),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2230,(R Z6992 u70 70),Z2230,Z2230⟩,Z3333,Z4900⟩⟩,⟨⟨⟨Z360,Z5478,Z360,Z360⟩,⟨(R u96 Z1653 96),Z6512,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R Z7314 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3649⟩,⟨⟨Z777,Z5757,Z777,Z777⟩,⟨(R (R Z1896 u5 5) u53 53),Z6700,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2866,(R Z7557 u82 82),Z2866,Z2866⟩,Z3850⟩,⟨⟨(R u21 Z1159 21),Z6004,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2084,Z6873,Z2084,Z2084⟩,⟨Z3158,(R Z7773 u101 101),Z3158,Z3158⟩,Z4619⟩,⟨⟨(R Z1410 u83 83),Z6284,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u48 Z2260 48),(R Z7021 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3384,Z5057⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5534,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1735 u50 50),Z6553,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2646,(R (R Z7490 u82 82) u83 83),Z2646,Z2646⟩,Z3684⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5807,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6737 u71 71),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7595 u83 83),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3876⟩,⟨⟨(R u32 Z1210 32),(R (R Z6052 u70 70) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2157,(R (R Z6919 u70 70) u83 83),Z2157,Z2157⟩,⟨Z3211,(R Z7803 u101 101),Z3211,Z3211⟩,Z4737⟩,⟨⟨(R u96 Z1457 96),(R Z6367 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2312,(R (R Z7090 u71 71) u82 82),Z2312,Z2312⟩,Z3456,Z5191⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22066 ok22066)
