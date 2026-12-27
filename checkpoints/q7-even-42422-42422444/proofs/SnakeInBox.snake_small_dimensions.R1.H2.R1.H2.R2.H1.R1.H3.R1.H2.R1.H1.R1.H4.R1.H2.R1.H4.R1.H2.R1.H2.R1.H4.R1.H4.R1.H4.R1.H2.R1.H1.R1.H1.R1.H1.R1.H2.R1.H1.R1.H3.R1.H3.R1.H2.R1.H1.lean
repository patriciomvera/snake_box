import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s24630 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7600842268271616311320) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 17247141902) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 135247849275406) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 129755928952906) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 918828891648401540) (lf 9297969747952281223198) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639157) (lf 1157552658723962918) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 107756703137812) (lf 8120901705) (lf 8120901705)) (lf 14093889002893577273406)) (node (node (lf 119307280507017) (lf 9371909855430677545006) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 1062924286097997832) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 107762206408726) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 1026919682631073957) (lf 9371864833728054919240) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595131529) (lf 7748308127873434304524) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 16509747226) (lf 136905372803241) (lf 136905372803241)) (lf 3457393))) (node (node (node (lf 11208417415) (lf 6862900449926877265948) (lf 11208417415) (lf 11208417415)) (node (lf 11879702673) (lf 141297310679060) (lf 11879702673) (lf 11879702673)) (node (lf 133605092909203) (lf 11140382734) (lf 133605092909203) (lf 133605092909203)) (lf 9372063017957162926262)) (node (node (lf 26939175837705) (lf 9371783745845017919518) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845889723) (lf 1157560357452955718) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195859) (lf 945847186716147732) (lf 67626341195859) (lf 67626341195859)) (lf 3219847)) (node (node (lf 6107389979) (lf 8855392017465150701620) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 882780298318921736) (lf 1630403) (lf 1630403)) (node (lf 1810649) (lf 882795691481792538) (lf 1810649) (lf 1810649)) (lf 3178821)) (node (node (lf 1035927981128999046) (lf 9372026969911710318676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 981897982156300482) (lf 7748515293456293724172) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727060930637) (lf 129753378816036) (lf 68727060930637) (lf 68727060930637)) (lf 3375485))) (node (node (node (lf 110512261111943) (lf 8043600157037493141532) (lf 110512261111943) (lf 110512261111943)) (node (lf 103366442524836) (lf 17248206870) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315076) (lf 945866977925742606) (lf 120960776315076) (lf 120960776315076)) (lf 68727732002875)) (node (node (lf 46731190542357) (lf 9150404808059149271080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 1062964971585765458) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051474) (lf 1126010965704917012) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3178773)) (node (node (lf 34636696870935) (lf 9150503894947532996662) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762757857351) (lf 8707754990291166740488) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 133056343867586) (lf 1125991174495322138) (lf 133056343867586) (lf 133056343867586)) (lf 3457357)) (node (node (lf 128104447402121) (lf 1319041) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629963) (lf 129751768203276) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413527748780) (lf 137450094542886) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 1144046259834699888))) (node (node (node (lf 614413) (lf 9298140883638609985564) (lf 614413) (lf 614413)) (node (lf 135802505322663) (lf 137449758998554) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 1108015258624950286) (lf 122609976631495) (lf 122609976631495)) (lf 1144052860663316666)) (node (node (lf 118208171548823) (lf 9372026945722454507560) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325179) (lf 17248993398) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1044917583901573142) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 270365) (lf 8855337977568157040698) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 747674506507698188) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1044946171204288538) (lf 16577781927) (lf 16577781927)) (lf 3473761)) (node (node (lf 11068316686594672459788) (lf 1157562552315494408) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439695047) (lf 738672804676943886) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161131920359472) (lf 137452107808836) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9371864802941729341456)))) (node (node (node (node (lf 1597587) (lf 7896017195049270280216) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 141298384551950) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 891802890870751246) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 9224480033421971603530) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5301739535) (lf 8043600158137004769310) (lf 5301739535) (lf 5301739535)) (node (lf 12416622761) (lf 1157560355305472038) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 129749620047892) (lf 14564384969) (lf 14564384969)) (lf 17114783967)) (node (node (lf 972878685320454294) (lf 7822239241346715402292) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548473) (lf 738665108095533064) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 111060741341206) (lf 17114587295) (lf 17114587295)) (lf 3309875)) (node (node (lf 1368103) (lf 9150548940839411433544) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 747674506507796492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 91270471270436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211639))) (node (node (node (lf 1122313) (lf 8855148809891132719132) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 141298384551956) (lf 16174686381) (lf 16174686381)) (node (lf 8929206032956583854226) (lf 1044942872669356046) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 113643749955258445145505848)) (node (node (lf 82209907429036952849072140) (lf 8043735266125826129950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 1044946175029739594) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 945863679390810132) (lf 67626072694859) (lf 67626072694859)) (lf 3449251)) (node (node (lf 51129237069845) (lf 9298122882434240004148) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412161093) (lf 1062924286098096136) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 1044925280483049498) (lf 1777873) (lf 1777873)) (lf 3342661)) (node (node (lf 57727112241189) (lf 9150666042126304673878) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 8707754992490189996044) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7748515307749944885286) (lf 132507057823949) (lf 132507057823949)) (lf 3473789))) (node (node (node (lf 92919001391241) (lf 7896044218846057807900) (lf 92919001391241) (lf 92919001391241)) (node (lf 103366442524836) (lf 90170758299674) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003847) (lf 1107996566926999566) (lf 65426781003847) (lf 65426781003847)) (lf 69827243499579)) (node (node (lf 1243039680132481045) (lf 8855274917277769089064) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341815) (lf 1157562557281550418) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1108000964973576212) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 52231030431771) (lf 9150512902146787754038) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 8707809033486695284744) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 1062957271447273498) (lf 15906676933) (lf 15906676933)) (lf 3195219)) (node (node (lf 6789194545579406164104) (lf 725162012505718792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886822541) (lf 1744994318) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114652879) (lf 8707773037675025088580) (lf 17114652879) (lf 17114652879)) (lf 7600743184681767469072))) (node (node (node (lf 1155085) (lf 6715371534432717832222) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311014) (lf 945846092506480676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 118211661586583) (lf 82465117093908) (lf 118211661586583) (lf 118211661586583)) (lf 68727732019261)) (node (node (lf 6715326495144419672198) (lf 9371765739143089799212) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226783) (lf 630578716367486984) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1125982378402201622) (lf 6376087639) (lf 6376087639)) (lf 3326245)) (node (node (lf 1319069) (lf 9298086856935755857978) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 1062926485121253388) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1126010965704917018) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 11879686285) (lf 738678858970333196) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378728646) (lf 945838390622994446) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16174948529) (lf 115462009143366) (lf 16174948529) (lf 16174948529)) (lf 5829873772398985314328)))) (node (node (node (node (lf 13221568645) (lf 8043618169236979400728) (lf 13221568645) (lf 13221568645)) (node (lf 3288719377) (lf 141302814277646) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846528083) (lf 1062939679260966926) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310421719) (lf 137454792163436) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3154370575) (lf 7527109338470707314718) (lf 3154370575) (lf 3154370575)) (node (lf 16711622825) (lf 1157554859760517188) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 909817289648668692) (lf 16711885013) (lf 16711885013)) (lf 1056893)) (node (node (lf 32437673631771) (lf 7822257255745224917044) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 1062924286098046984) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 8707908120375079010326) (lf 761937) (lf 761937)) (lf 3350935)) (node (node (lf 161631833538599) (lf 9372081006510169096264) (lf 161631833538599) (lf 161631833538599)) (node (lf 58829979623499) (lf 1062926485121351692) (lf 58829979623499) (lf 58829979623499)) (node (lf 9150666052578913616040) (lf 107763145932836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 8043555121041219354652) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171806260) (lf 1318932) (lf 168229171806260) (lf 168229171806260)) (node (lf 51132995510293) (lf 1126007667169984526) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315055288)) (node (node (lf 114908697043081) (lf 9150566932148176764958) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107757) (lf 1107996566926999585) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 1126007667169984532) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 85837127663781805736280076) (lf 8043618185729653817398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 7231862342004387381256) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 1125990074983677978) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 89464347826477860678565896) (lf 9372063002007264231514) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114947084) (lf 111060070252556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 9224263840848648126502) (lf 139104127590605) (lf 139104127590605)) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 9297996768450533867548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7986405415) (lf 141300532297754) (lf 7986405415) (lf 7986405415)) (node (lf 103367511432038939215151126) (lf 14093533198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067229371)) (node (node (lf 47830836387863) (lf 9371846801737359360040) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 1126027460996972648) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 16509747220) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 86441664369572614550765582) (lf 9298122883533751631926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023109831) (lf 9224416946743304585224) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908967) (lf 909835981346619418) (lf 1908967) (lf 1908967)) (lf 3391829)) (node (node (lf 8560118009301034123400) (lf 1157533965012746248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854109071898083468) (lf 111055640625166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084739278) (lf 9076743947946906239044) (lf 139654084739278) (lf 139654084739278)) (lf 8043483056850111528976))) (node (node (node (lf 42334217707533) (lf 6862963501421172195358) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220062870) (lf 17248321572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 891795194289242132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020102025498287898684)) (node (node (lf 7896026205551489900678) (lf 9372080991117006307372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 8707493781512778776584) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 90170020102166) (lf 8523604047) (lf 8523604047)) (lf 3309863)) (node (node (lf 160531650773029) (lf 9371909862027747311674) (lf 160531650773029) (lf 160531650773029)) (node (lf 119310502125765) (lf 675616911396077580) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 1108000964973576218) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309923)) (node (node (lf 15906218149) (lf 909804099200434188) (lf 15906218149) (lf 15906218149)) (node (lf 7583965261) (lf 90162369609742) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 9224416980828165046342) (lf 16846315731) (lf 16846315731)) (lf 6420178589958019465240)))) (node (node (node (node (lf 882795696314450053) (lf 9372080980121890029592) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7583703081) (lf 2105358) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 882796790993436686) (lf 120410953392339) (lf 120410953392339)) (lf 9372063017957968363734)) (node (node (lf 1187857) (lf 8043618172535514284062) (lf 1187857) (lf 1187857)) (node (lf 67624059232283) (lf 1157552660871446598) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 11006148628) (lf 16711884953) (lf 16711884953)) (lf 2105597)) (node (node (lf 50031738724379) (lf 9298059832039456702516) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 7231799291609604079624) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 9224434968838395494422) (lf 1827033) (lf 1827033)) (lf 3473729)) (node (node (lf 100617059360903) (lf 9150666037728258162766) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181295691) (lf 90169349013516) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 9224263839749136498724) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 9297969746852769595420) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 909815645481811990) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 1062958370958917646) (lf 121510330785989) (lf 121510330785989)) (lf 69827377979499)) (node (node (lf 7674638256168252833928) (lf 9372080983420424912926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 1126010965704917025) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 13288128532) (lf 138003676356819) (lf 138003676356819)) (lf 3440913)) (node (node (lf 120958896832669) (lf 8855337975369133785142) (lf 120958896832669) (lf 120958896832669)) (node (lf 8412634141899923931268) (lf 9224119709167897591816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 945847186716147738) (lf 1990885) (lf 1990885)) (lf 3490121)) (node (node (lf 97318121824393) (lf 9372081028500401651824) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 115458116829196) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 9224281855247157641254) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 878288799225069596))) (node (node (node (lf 7379454317793767399558) (lf 9371864809538799108124) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101717107859607) (lf 2105370) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 15570108430) (lf 119311441748119) (lf 119311441748119)) (lf 140204578660539)) (node (node (lf 1252047979033116695) (lf 8855401018067335692328) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 1157560360003092588) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 882787994900316182) (lf 14832853197) (lf 14832853197)) (lf 3522841)) (node (node (lf 122058542678175) (lf 9298276005921082507318) (lf 122058542678175) (lf 122058542678175)) (node (lf 8486430125394151096454) (lf 9224479997138087886856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023655) (lf 13288128538) (lf 2023655) (lf 2023655)) (lf 3318163)) (node (node (lf 1523884) (lf 10805641224) (lf 1523884) (lf 1523884)) (node (lf 12322848423588720590862) (lf 163854) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139653413453998) (lf 129755526299716) (lf 139653413453998) (lf 139653413453998)) (lf 7896026197850478526480))) (node (node (node (lf 112711552868493) (lf 6715425577628246376478) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 1157533967026012198) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 10066509844) (lf 8120901719) (lf 8120901719)) (lf 1153060608667254972)) (node (node (lf 84628054252200188107210772) (lf 9297996778346138517550) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499761) (lf 738665108095483912) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 7453232285785140805654) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 125905692598437) (lf 9371927876426256826426) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906183) (lf 9395404812) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 1126027458379579418) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 97318390243469) (lf 17248124940) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 115454224056334) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 115462277578826) (lf 69827109511223) (lf 69827109511223)) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 1204357) (lf 6715425574329711493144) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 88520752545806) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 137447140966414) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 9076861044835752968266) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 918828892453732493) (lf 6863008537417445982238) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639145) (lf 1157554857747251238) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 108856348983316) (lf 5973286937) (lf 5973286937)) (lf 14093889002893308837950)) (node (node (lf 119309428007063) (lf 9372026949020989390894) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564849) (lf 9126920200) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 108861718052886) (lf 14967038111) (lf 14967038111)) (lf 3162419)) (node (node (lf 1026915284316102788) (lf 8855365006862502707272) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8560262142083443769540) (lf 8559964867118130970636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 7231871364596804927524) (lf 132506789159081) (lf 132506789159081)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 7526983236581629083676) (lf 13355901063) (lf 13355901063)) (node (lf 16174686383) (lf 10804740116) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056162730178) (lf 1125991174495322126) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9372058511608756486326)) (node (node (lf 44533509398537) (lf 8043681222930297585694) (lf 44533509398537) (lf 44533509398537)) (node (lf 137451705696443) (lf 1126008769299300422) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905947) (lf 1044926379994693652) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 1286173) (lf 9150539922645040398388) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 891787497707880456) (lf 1663171) (lf 1663171)) (node (lf 1810641) (lf 891802890870751258) (lf 1810641) (lf 1810641)) (lf 3195205)) (node (node (lf 1035927981531652230) (lf 9372081013107238862932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263389532354) (lf 8707745985290935238668) (lf 113263389532354) (lf 113263389532354)) (node (lf 68727060930605) (lf 135250937036836) (lf 68727060930605) (lf 68727060930605)) (lf 3391869))) (node (node (node (lf 92919001325701) (lf 9150404801462079504412) (lf 92919001325701) (lf 92919001325701)) (node (lf 12617973941) (lf 1157560354231730198) (lf 12617973941) (lf 12617973941)) (node (lf 1761367) (lf 1044946171204288526) (lf 1761367) (lf 1761367)) (lf 68727731871803)) (node (node (lf 46732801155093) (lf 9371765736944066543656) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 14094180434) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967399051466) (lf 1044950569250865172) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3293461)) (node (node (lf 52228882915351) (lf 9371864823832450269238) (lf 52228882915351) (lf 52228882915351)) (node (lf 179225630408775) (lf 9224263824355973709832) (lf 179225630408775) (lf 179225630408775)) (node (lf 15906709733) (lf 891820483057057818) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 101716168319113) (lf 1157502079175065608) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849485) (lf 137448349712396) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734799) (lf 8707755023276515573828) (lf 17114734799) (lf 17114734799)) (lf 1144052856904466556))) (node (node (node (lf 221199) (lf 9371927859933582409756) (lf 221199) (lf 221199)) (node (lf 135802505322647) (lf 141304022384666) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068499) (lf 1126029657402867726) (lf 135804653068499) (lf 135804653068499)) (lf 1135045111048782010)) (node (node (lf 118209782161559) (lf 9372062974519473537064) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 16778535034) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1062931982679490582) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 270361) (lf 9150485882748046737466) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 882782497342078988) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1062960569982205978) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 11068532865974057410572) (lf 141296639524876) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893198023) (lf 882787994900283406) (lf 13893198023) (lf 13893198023)) (node (lf 111225898279994892218925104) (lf 8707773038774536716358) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9150548910053085855760)))) (node (node (node (node (lf 106662426886276) (lf 9297969744653746339864) (lf 106662426886276) (lf 106662426886276)) (node (lf 1433767) (lf 141300532297742) (lf 1433767) (lf 1433767)) (node (lf 14027399313) (lf 909817289648668686) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 127557442535506) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25840603766799) (lf 9150404802561591132190) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 1157562554328760358) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 213012) (lf 16711885015) (lf 16711885015)) (lf 9445881521099733975230)) (node (node (lf 7969822190145161576584) (lf 7896026217641687826484) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 747672307484491784) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 9224281846451064619030) (lf 778333) (lf 778333)) (lf 3326259)) (node (node (lf 1324087980348211239) (lf 9298239987019668127816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663051) (lf 882782497342177292) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 9076545771971115532324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 9297870667660967264284) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 141300532297748) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056095482002) (lf 1062957271447273486) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872528070709319761976)) (node (node (lf 82209907429036952849072136) (lf 8043744273325080887326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 1157552661139882058) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 1062957271447273492) (lf 50033349713947) (lf 50033349713947)) (lf 3482023)) (node (node (lf 33537051025421) (lf 9372026952319524274228) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 9127018504) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105561) (lf 1062939679260966938) (lf 2105561) (lf 2105561)) (lf 3162439)) (node (node (lf 57727112241161) (lf 9372026971011221946454) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 108861046964236) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 107763280150566) (lf 139104396091597) (lf 139104396091597)) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 8043618171436002656284) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 141298250317850) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1126010965704917006) (lf 47834326425623) (lf 47834326425623)) (lf 67627146502203)) (node (node (lf 1243039680132513813) (lf 9150422822457658785832) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341807) (lf 1157554862176436328) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 1062977062656868372) (lf 8389369947) (lf 8389369947)) (lf 3277079)) (node (node (lf 34636696838159) (lf 9371900852629469298742) (lf 34636696838159) (lf 34636696838159)) (node (lf 127007486189767) (lf 9224317867551502254088) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676901) (lf 13153894426) (lf 15906676901) (lf 15906676901)) (lf 3277139)) (node (node (lf 8560118009301034123428) (lf 141296371187720) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 90162369560590) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114652847) (lf 111063828348996) (lf 17114652847) (lf 17114652847)) (lf 7822104113566684741648))) (node (node (node (lf 5167620109) (lf 6862945487022662680606) (lf 5167620109) (lf 5167620109)) (node (lf 1107989974287310998) (lf 1157540563961659428) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164759) (lf 738672804676943892) (lf 135804116164759) (lf 135804116164759)) (lf 14020102025499227553852)) (node (node (lf 7895918115861830975622) (lf 8043618180232095678508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 7231754255613330292744) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 7305649325995941199894) (lf 6376087631) (lf 6376087631)) (lf 3162407)) (node (node (lf 1319065) (lf 9371873833230728282170) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 9395355660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 1044950569250865178) (lf 62129453998121) (lf 62129453998121)) (lf 3195235)) (node (node (lf 15906250925) (lf 1157515273583230988) (lf 15906250925) (lf 15906250925)) (node (lf 7583965263) (lf 1062931982679457806) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 9224317901636362715206) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 6862891440528599253016)))) (node (node (node (node (lf 11074117765) (lf 9371864807339775852568) (lf 11074117765) (lf 11074117765)) (node (lf 3288702993) (lf 129753177489422) (lf 3288702993) (lf 3288702993)) (node (lf 185823237144659) (lf 11006148622) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310421687) (lf 9224480052113669275756) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5301854223) (lf 7600896314765679738910) (lf 5301854223) (lf 5301854223)) (node (lf 16711622809) (lf 17248583748) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 945846087204503572) (lf 14564368537) (lf 14564368537)) (lf 1056889)) (node (node (lf 50029859676187) (lf 8043618184630142189620) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 9126969352) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 127553416003606) (lf 729169) (lf 729169)) (lf 3375425)) (node (node (lf 100617059377319) (lf 9372026965513663807564) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107537483) (lf 9395453964) (lf 6107537483) (lf 6107537483)) (node (lf 8255283307) (lf 7453376408669798318116) (lf 8255283307) (lf 8255283307)) (lf 3424633))) (node (node (node (lf 1188972293469110281) (lf 8043564128240474112028) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 20535754804) (lf 2105364) (lf 20535754804) (lf 20535754804)) (node (lf 12544200349672429731860) (lf 909835981346619406) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9445854497302006923448)) (node (node (lf 936836693155217544) (lf 9298140884738121613342) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8389107741) (lf 1107996569813041226) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 909835981346619412) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 85837127663781805736230924) (lf 9150422830154240180278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377247941) (lf 90169080578056) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445732885817342951584) (lf 882796790993436698) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)) (node (node (lf 101716168335525) (lf 9372081016405773746266) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114897932) (lf 9076707888363561631756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 7748542329347709157414) (lf 139104127590573) (lf 139104127590573)) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 9371783744745506291740) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7986405399) (lf 111061479538714) (lf 7986405399) (lf 7986405399)) (node (lf 103367511432038939215052822) (lf 1108000964973576206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067032763)) (node (node (lf 47832447000599) (lf 9371864816135868874792) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 1157562558757945448) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 16778215444) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 104464343359638) (lf 9298140897932261146678) (lf 104464343359638) (lf 104464343359638)) (node (lf 118211393151111) (lf 129751499767816) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 945864778902454298) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 8560118009301034107016) (lf 1157540562082611208) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695823) (lf 115454224007182) (lf 1695823) (lf 1695823)) (node (lf 139654084739246) (lf 8707908145663846449220) (lf 139654084739246) (lf 139654084739246)) (lf 6862900443329807499280))) (node (node (node (lf 42334217805837) (lf 8043555122140730982430) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 1157560355171254308) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 909809593067159572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609606910172)) (node (node (lf 7896026205551422750854) (lf 7896026214343152943150) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516153) (lf 9224002615577585745928) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 9076536757075279380502) (lf 6375989279) (lf 6375989279)) (lf 3326247)) (node (node (lf 160532187643941) (lf 8855419042361449857082) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595147973) (lf 891789696731086860) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1126015363751493658) (lf 128108608430249) (lf 128108608430249)) (lf 3342691)) (node (node (lf 12684992653) (lf 1157552656979132428) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 91262015455246) (lf 5436448785) (lf 5436448785)) (node (lf 137455464243410) (lf 129755660517446) (lf 137455464243410) (lf 137455464243410)) (lf 6641539518842936737816)))) (node (node (node (node (lf 10134560903) (lf 6346391615862070296604) (lf 10134560903) (lf 10134560903)) (node (lf 7583703057) (lf 135250735710222) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 909818389160312846) (lf 133605361361107) (lf 133605361361107)) (lf 9372063017957968363702)) (node (node (lf 9346855575561) (lf 8855274911780210950174) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624193450011) (lf 1157554859894734918) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1107975676205760532) (lf 1794139) (lf 1794139)) (lf 2105593)) (node (node (lf 3959676955) (lf 7822338320538517733428) (lf 3959676955) (lf 3959676955)) (node (lf 2105505) (lf 7748308125674411048968) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 135249997512726) (lf 1827025) (lf 1827025)) (lf 3506497)) (node (node (lf 127005875364007) (lf 9372026966613175435342) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181393995) (lf 7748380185467472363532) (lf 7181393995) (lf 7181393995)) (node (lf 68727060930667) (lf 111061680865316) (lf 68727060930667) (lf 68727060930667)) (lf 3539321))) (node (node (node (lf 110510650499207) (lf 9371756723147742019612) (lf 110510650499207) (lf 110510650499207)) (node (lf 3557072917) (lf 1157552657650221078) (lf 3557072917) (lf 3557072917)) (node (lf 990910679573217476) (lf 13288128526) (lf 990910679573217476) (lf 990910679573217476)) (lf 69827377979483)) (node (node (lf 14161207443) (lf 7379517376979811090472) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 1126010968322555978) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1126008766681628692) (lf 138003676356811) (lf 138003676356811)) (lf 3457297)) (node (node (lf 990895282853224588) (lf 9150485880549023481910) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412670170696942895236) (lf 7748515291257270468616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1062940778772611098) (lf 1876163) (lf 1876163)) (lf 3539273)) (node (node (lf 128104984289447) (lf 9372081032898448162936) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849541) (lf 9224317869750525509644) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399366828) (lf 8707809049979369701414) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 878304192522305566))) (node (node (node (lf 7379454317793767399556) (lf 8043735265026314502172) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 135802102669479) (lf 135247849332762) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1108013059601661966) (lf 135804250415303) (lf 135804250415303)) (lf 138005018534075)) (node (node (lf 87421443301523) (lf 9150548923247225389096) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325111) (lf 1126029660020228204) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 891795194289274902) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 999903581619609750) (lf 9372062982216054931510) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8486466154191170060422) (lf 76967156236300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892551) (lf 1107994367903711258) (lf 1892551) (lf 1892551)) (lf 3375457)) (node (node (lf 1523886) (lf 17248092168) (lf 1523886) (lf 1523886)) (node (lf 114912858300615) (lf 135247849226254) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 9076861041537218084932) (lf 1974385) (lf 1974385)) (lf 9150404794865009737744))) (node (node (node (lf 112711552966797) (lf 7822230222052832739358) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 1157536166049300518) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1107967979624251412) (lf 5973401625) (lf 5973401625)) (lf 2089087)) (node (node (lf 84628054252200188107210760) (lf 9371783754641110941742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 466993) (lf 882780298318823432) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 7748380190965030502422) (lf 17114587355) (lf 17114587355)) (lf 3391789)) (node (node (lf 99517145063557) (lf 9150666026733141884986) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 1107962482066096140) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 15838576666) (lf 136904835899561) (lf 136904835899561)) (lf 3375473)) (node (node (lf 103915460010125) (lf 1125988426924900364) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 127550328356878) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 9076743951245441122378) (lf 66528440148023) (lf 66528440148023)) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 1204359) (lf 7379508360984463310872) (lf 1204359) (lf 1204359)) (node (lf 1450159) (lf 141297310679054) (lf 1450159) (lf 1450159)) (node (lf 16174948557) (lf 747687700647411726) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538391) (lf 135253487173706) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 918828892453707908) (lf 7600878300367170224158) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639129) (lf 17248337958) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 115454224056340) (lf 8120901657) (lf 8120901657)) (lf 17114816759)) (node (node (lf 828750302635278472) (lf 9372062977818008420398) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564833) (lf 1125974681820708872) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 9224263832052555104278) (lf 17114587343) (lf 17114587343)) (lf 3195187)) (node (node (lf 1026919682362613892) (lf 9150512912042392404040) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7969930299079227113608) (lf 8707538819708075819020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 7453232293481722200100) (lf 136904835670185) (lf 136904835670185)) (lf 3506545))) (node (node (node (lf 13356032135) (lf 7600770212876601507868) (lf 13356032135) (lf 13356032135)) (node (lf 11879686313) (lf 17247191060) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 909834881834975246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2039929)) (node (node (lf 82208726765350394861289480) (lf 8043699237328807100446) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124077) (lf 1157562556476244038) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 11140382740) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 15944730714125) (lf 9298113875234985246772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 945830694041632776) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 909817289648668698) (lf 2105565) (lf 2105565)) (lf 3260741)) (node (node (lf 1384489) (lf 9298140915524447191126) (lf 1384489) (lf 1384489)) (node (lf 119860459299010) (lf 9224254819355742208012) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129722466349) (lf 137449960325156) (lf 62129722466349) (lf 62129722466349)) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 9371765730346996776988) (lf 110511187370117) (lf 110511187370117)) (node (lf 12349513892) (lf 1125988427595989014) (lf 12349513892) (lf 12349513892)) (node (lf 48934106587207) (lf 1062960569982205966) (lf 48934106587207) (lf 48934106587207)) (lf 69827243630683)) (node (node (lf 46732801187861) (lf 7379535391378320605224) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 17248698450) (lf 16980091037) (lf 16980091037)) (node (lf 1126020867820241098) (lf 1062964968028782612) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326229)) (node (node (lf 34636696870927) (lf 7896134305132256542774) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 8560199052099731406856) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241477) (lf 945863679390810138) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 128104447385737) (lf 141296371089416) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 9224479999337111142412) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114734767) (lf 108864805060676) (lf 17114734767) (lf 17114734767)) (lf 5829855753602429288464))) (node (node (node (lf 614415) (lf 9372026939125384740892) (lf 614415) (lf 614415)) (node (lf 135801968320663) (lf 891802896977936420) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 16509747214) (lf 122609976631447) (lf 122609976631447)) (lf 1144052310303523002)) (node (node (lf 118209782145171) (lf 9372080988917983051816) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 1157562559697469558) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 10066542614) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 270353) (lf 8043699252721969889338) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 891789696731037708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 13556596762) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 90673421238059478307602444) (lf 141296639574028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 891795194289242126) (lf 14966972619) (lf 14966972619)) (node (lf 16175177961) (lf 9224281872839343685702) (lf 16175177961) (lf 16175177961)) (lf 9372026932528314974224)))) (node (node (node (node (lf 9463472261) (lf 7600878297068635340824) (lf 9463472261) (lf 9463472261)) (node (lf 1564847) (lf 111061479538702) (lf 1564847) (lf 1564847)) (node (lf 16174948497) (lf 945846087204503566) (lf 16174948497) (lf 16174948497)) (node (lf 136905775440055) (lf 129756465823826) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 43432789811215) (lf 9371765731446508404766) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 1157533969039278148) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 137447140966420) (lf 14564384921) (lf 14564384921)) (lf 2105473)) (node (node (lf 972878685320454280) (lf 8855256909476329340980) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548449) (lf 891787497707831304) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 8560235088593331830806) (lf 778329) (lf 778329)) (lf 3391797)) (node (node (lf 161631296618535) (lf 9372026963314640552008) (lf 161631296618535) (lf 161631296618535)) (node (lf 58829174317131) (lf 891789696731136012) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150634525732254580904) (lf 7305793448880598712356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277175))) (node (node (node (lf 40133852274697) (lf 9371657643955939688476) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 141302814277652) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 13153894414) (lf 1744981) (lf 1744981)) (lf 136905775456473)) (node (node (lf 82209907429036952849055752) (lf 9150548917749667250206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 1157554860163170378) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 13153894420) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 51129237069837) (lf 9372080995515052818484) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 1107960283042889736) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777825) (lf 11006148634) (lf 1777825) (lf 1777825)) (lf 3211591)) (node (node (lf 57727112224777) (lf 9372081014206750490710) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 9224263826554996965388) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 8560181054193896308774) (lf 139104396091565) (lf 139104396091565)) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 8855274910680699322396) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228309031) (lf 141298384551962) (lf 4228309031) (lf 4228309031)) (node (lf 65426781003799) (lf 1044950569250865166) (lf 65426781003799) (lf 65426781003799)) (lf 140204713140467)) (node (node (lf 1237015) (lf 7600959370658021179432) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 17248878696) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 15570108436) (lf 6241869853) (lf 6241869853)) (lf 3293463)) (node (node (lf 52228882882575) (lf 8855401025763917086774) (lf 52228882882575) (lf 52228882882575)) (node (lf 113812943986823) (lf 8707908112678497615880) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369543845) (lf 1107993268392067098) (lf 15369543845) (lf 15369543845)) (lf 3293523)) (node (node (lf 8560081976655523119240) (lf 1157516372826439688) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 107756703088654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503843503) (lf 9224281871739832057924) (lf 15503843503) (lf 15503843503)) (lf 5829873768000938803216))) (node (node (node (lf 24740957921293) (lf 7895963155152276619294) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685179542) (lf 1157554857613033508) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116066455) (lf 747680004065902612) (lf 135804116066455) (lf 135804116066455)) (lf 14020102025499227422780)) (node (node (lf 7896026205551489900690) (lf 9371864818334892130348) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325151) (lf 7305541231908302716936) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 7453223278585886048278) (lf 8523604059) (lf 8523604059)) (lf 3211559)) (node (node (lf 1319057) (lf 8043744288718243676218) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 1107962482066046988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 1062964968028782618) (lf 66527500509225) (lf 66527500509225)) (lf 3228003)) (node (node (lf 12684992677) (lf 1157516373094875148) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 10066509838) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 8707908146763358076998) (lf 16846348531) (lf 16846348531)) (lf 8043483061248158040088)))) (node (node (node (node (lf 13221601413) (lf 7822347312344609701912) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 141303082745870) (lf 7583703085) (lf 7583703085)) (node (lf 185823505580115) (lf 1107975676205760526) (lf 185823505580115) (lf 185823505580115)) (lf 135805995245751)) (node (node (lf 5301985295) (lf 7822257243650597011486) (lf 5301985295) (lf 5301985295)) (node (lf 9150418326558640242840) (lf 1157560357318737988) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 1044925280483049492) (lf 16711885001) (lf 16711885001)) (lf 1056881)) (node (node (lf 3959660571) (lf 7822320306140008218676) (lf 3959660571) (lf 3959660571)) (node (lf 2105529) (lf 675614712641273864) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 9224416954439885979670) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 96218610196615) (lf 9372062994310682837068) (lf 96218610196615) (lf 96218610196615)) (node (lf 7181279307) (lf 1107962482066145292) (lf 7181279307) (lf 7181279307)) (node (lf 7315742795) (lf 8560181053094384680996) (lf 7315742795) (lf 7315742795)) (lf 3449251))) (node (node (node (lf 1188989886728896521) (lf 7822230220953321111580) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 20535787572) (lf 738678859641421846) (lf 20535787572) (lf 20535787572)) (node (lf 12544200349672429617172) (lf 945864778902454286) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1153058409375531192)) (node (node (lf 936845490254913676) (lf 9371927861033094037534) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107381) (lf 1107996567665557578) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 945864778902454292) (lf 138003542139083) (lf 138003542139083)) (lf 3326217)) (node (node (lf 121508719730829) (lf 9297996782744185028662) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412670172896167502018) (lf 7453232278088559411208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2900074) (lf 891803990382395418) (lf 2900074) (lf 2900074)) (lf 3424585)) (node (node (lf 92919941079177) (lf 9298276037806919712880) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 8560235083095773691916) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 111061815083046) (lf 130307497500845) (lf 130307497500845)) (lf 3506559))) (node (node (node (lf 7379454313395251101828) (lf 8043681221830785957916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 65424633159703) (lf 141302814277658) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 1126015363751493646) (lf 119311441748167) (lf 119311441748167)) (lf 140204578857179)) (node (node (lf 47832447049751) (lf 8855364989270316662824) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 15839010924) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 738672804676976662) (lf 8389369885) (lf 8389369885)) (lf 3473689)) (node (node (lf 122056529404054) (lf 9150666024534118629430) (lf 122056529404054) (lf 122056529404054)) (node (lf 8486466157489772093634) (lf 9076861008551869251592) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 1044943972181000218) (lf 15638257863) (lf 15638257863)) (lf 3424599)) (node (node (lf 12550791341) (lf 1157552656710696968) (lf 12550791341) (lf 12550791341)) (node (lf 43435743043599) (lf 127550328307726) (lf 43435743043599) (lf 43435743043599)) (node (lf 131956832059566) (lf 127556503011396) (lf 131956832059566) (lf 131956832059566)) (lf 8043492064049366286352))) (node (node (node (lf 95118293082253) (lf 6862972508620426952734) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 1125990077601628196) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 1044917583901540372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153060609606779068)) (node (node (lf 1253401) (lf 9150404811357684154414) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 74768132980744) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 9224110709665224228886) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 160532187676709) (lf 9150566947541339553850) (lf 160532187676709) (lf 160532187676709)) (node (lf 110514274869385) (lf 945832893064839180) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 15570108442) (lf 132506789388489) (lf 132506789388489)) (lf 3211625)) (node (node (lf 15906349229) (lf 1157554856002420748) (lf 15906349229) (lf 15906349229)) (node (lf 7583965257) (lf 107756703137806) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 9224434995226674561094) (lf 2023543) (lf 2023543)) (lf 6862900447727854010392)))) (node (node (node (node (lf 11208302727) (lf 6420178592157042720796) (lf 11208302727) (lf 11208302727)) (node (lf 11879702701) (lf 141303753916430) (lf 11879702701) (lf 11879702701)) (node (lf 120410819158163) (lf 945847186716147726) (lf 120410819158163) (lf 120410819158163)) (lf 9372063017957968232630)) (node (node (lf 26939175854093) (lf 9150422816960100646942) (lf 26939175854093) (lf 26939175854093)) (node (lf 8254873627) (lf 13288874054) (lf 8254873627) (lf 8254873627)) (node (lf 51133398278171) (lf 1125990074983677972) (lf 51133398278171) (lf 51133398278171)) (lf 2105585)) (node (node (lf 6107160603) (lf 9371864822732938641460) (lf 6107160603) (lf 6107160603)) (node (lf 9445588753034933305504) (lf 9224047651573859532808) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 137449020801046) (lf 2105567) (lf 2105567)) (lf 3522881)) (node (node (lf 1035927981531660455) (lf 9372062995410194464846) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328519692063703115) (lf 91268860657676) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68726792478765) (lf 9224281854147646013476) (lf 68726792478765) (lf 68726792478765)) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 6863008536317934354460) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363464596172608667668) (lf 1062938032812687382) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 990910679573217476) (lf 1107994367903711246) (lf 990910679573217476) (lf 990910679573217476)) (lf 69827377979451)) (node (node (lf 14094090387) (lf 7896026211044618059816) (lf 14094090387) (lf 14094090387)) (node (lf 12685058221) (lf 1126010966175072330) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 1062960569982205972) (lf 138003407855819) (lf 138003407855819)) (lf 3490065)) (node (node (lf 990895282853224588) (lf 9371846809433940754486) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412670172895966150788) (lf 8707745983091911983112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 11140382746) (lf 1990887) (lf 1990887)) (lf 3244363)) (node (node (lf 101716168335497) (lf 88520082333708) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 9076842996352382992396) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994217999302828) (lf 115459861659686) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1144021519950659638))) (node (node (node (lf 122893) (lf 8855419025868775440412) (lf 122893) (lf 122893)) (node (lf 135802102669463) (lf 135248588226586) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1126027458379579406) (lf 119311441649815) (lf 119311441649815)) (lf 1144052860663513306)) (node (node (lf 100615582834835) (lf 9371927866530652176424) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325103) (lf 1157562559026380908) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 909809593067192342) (lf 14832853149) (lf 14832853149)) (lf 3473693)) (node (node (lf 1318945) (lf 9372080996614564446262) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 675616911396028428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892519) (lf 1126008766681628698) (lf 1892519) (lf 1892519)) (lf 3408225)) (node (node (lf 1417261) (lf 1157560353292206088) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 137447140917262) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161132188991536) (lf 9224434994127162933316) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 9371765723749927010320))) (node (node (node (lf 774704907479523460) (lf 7896017198347805163550) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639529) (lf 945847192018108454) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1125982378402168852) (lf 8120901717) (lf 8120901717)) (lf 14093889002893577470014)) (node (node (lf 84628054252200188107194376) (lf 8855401021365870575662) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 891787497707782152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 91269531746326) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 125906229502117) (lf 9372026955618059157562) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 675616911664529420) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 1108015258624950298) (lf 128108474212521) (lf 128108474212521)) (lf 3408241)) (node (node (lf 130303739076749) (lf 1157562552583929868) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 129749620047886) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 127556905664586) (lf 69826975031351) (lf 69826975031351)) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 1597575) (lf 7822230218754297856024) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 90170758299662) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 882795691481792526) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 137452510462026) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7527046286980976582788) (lf 7896026205547059920926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622839) (lf 1107976778603741222) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 127550328356884) (lf 14564384981) (lf 14564384981)) (lf 17114816703)) (node (node (lf 972865490711134344) (lf 9372080992216517935150) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105535) (lf 74768535683080) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 8707773012386257649686) (lf 14966972575) (lf 14966972575)) (lf 3277107)) (node (node (lf 1026919682631049348) (lf 8855401035659521736776) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8560262142083443769480) (lf 738667307118837772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 7748380198661611896868) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539313))) (node (node (node (lf 891803995751907463) (lf 8043492070646436053020) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11879686289) (lf 90170758299668) (lf 11879686289) (lf 11879686289)) (node (lf 8929188018558074372242) (lf 945863679390810126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872528070710259286072)) (node (node (lf 82209907356971112272592904) (lf 8043708244528061857822) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124061) (lf 945866983227408458) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 1107976775717404692) (lf 67626341195803) (lf 67626341195803)) (lf 3416479)) (node (node (lf 33537051025429) (lf 9371900851529957670964) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 1044909887320178696) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 945846087204503578) (lf 1810593) (lf 1810593)) (lf 3293509)) (node (node (lf 22542605918217) (lf 9371927891819419615318) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593516738) (lf 7453376395475658784780) (lf 119860593516738) (lf 119860593516738)) (node (lf 68726792233005) (lf 9224480012531250675748) (lf 68726792233005) (lf 68726792233005)) (lf 3441021))) (node (node (node (lf 110512261111941) (lf 7600896313666168111132) (lf 110512261111941) (lf 110512261111941)) (node (lf 12617949348) (lf 1157562553255018518) (lf 12617949348) (lf 12617949348)) (node (lf 52232641470535) (lf 13556596750) (lf 52232641470535) (lf 52232641470535)) (lf 69827243630651)) (node (node (lf 1243039678521868309) (lf 8043618178033072422952) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9298010295745849426076) (lf 1108000967859552338) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967331868874) (lf 14093533204) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162391)) (node (node (lf 52228882915343) (lf 8855364996966898057270) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167328839) (lf 111059801817096) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241445) (lf 1044942872669356058) (lf 15638241445) (lf 15638241445)) (lf 3162451)) (node (node (lf 128105521160329) (lf 141296371138568) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 82464848642062) (lf 130306155323589) (lf 130306155323589)) (node (lf 16174932143) (lf 9224263857341322543172) (lf 16174932143) (lf 16174932143)) (lf 6420151563962208682000))) (node (node (node (lf 614427) (lf 9372080982320913285148) (lf 614427) (lf 614427)) (node (lf 855785096552431766) (lf 909817295487451172) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116164807) (lf 16778215438) (lf 135804116164807) (lf 135804116164807)) (lf 2072701)) (node (node (lf 118209782210711) (lf 7896026213243641315372) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 630578715964833800) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1107967979624284182) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 1319071) (lf 8043708259921224646714) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 1044912086343335948) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1107996566926999578) (lf 66528037642313) (lf 66528037642313)) (lf 3539297)) (node (node (lf 11879686309) (lf 1157507577001721868) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 909809593067159566) (lf 14966972615) (lf 14966972615)) (node (lf 16175145169) (lf 8707809067571555745862) (lf 16175145169) (lf 16175145169)) (lf 9372080975723843518480)))) (node (node (node (node (lf 11074084997) (lf 9371765728147973521432) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 115459526115342) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1044925280483049486) (lf 1728595) (lf 1728595)) (node (lf 136905775308983) (lf 9224480049914646020200) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 43433863553039) (lf 7379535385880762466334) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 1157552660737228868) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 747687700647411732) (lf 14564368585) (lf 14564368585)) (lf 1056895)) (node (node (lf 2080612379) (lf 9371765743541136310324) (lf 2080612379) (lf 2080612379)) (node (lf 2105533) (lf 1044909887320129544) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 115458787917846) (lf 778321) (lf 778321)) (lf 3522871)) (node (node (lf 161631833489447) (lf 9372062992111659581512) (lf 161631833489447) (lf 161631833489447)) (node (lf 5302231115) (lf 909804095509053452) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 8560172045895129923620) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 8043537106642709839900) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959873589) (lf 141303082745876) (lf 3959873589) (lf 3959873589)) (node (lf 46734814781461) (lf 1107993268392067086) (lf 46734814781461) (lf 46734814781461)) (lf 136905775456441)) (node (node (lf 97316510998665) (lf 8855419026968287068190) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094009373) (lf 17248632906) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 1107993268392067092) (lf 67626072629275) (lf 67626072629275)) (lf 3547567)) (node (node (lf 51131384569877) (lf 7896044233139708969014) (lf 51131384569877) (lf 51131384569877)) (node (lf 178126521466949) (lf 1125974681820807176) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105553) (lf 1107975676205760538) (lf 2105553) (lf 2105553)) (lf 3260743)) (node (node (lf 89464347826477860678582280) (lf 9372026973210245202010) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344237589254090412032012) (lf 8560199054298754662412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 108862791794726) (lf 132507057627309) (lf 132507057627309)) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 9150422815860589019164) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691307031) (lf 108862456250394) (lf 3691307031) (lf 3691307031)) (node (lf 65426780905495) (lf 1062964968028782606) (lf 65426780905495) (lf 65426780905495)) (lf 139105067229403)) (node (node (lf 30238650343447) (lf 7896107275837910876200) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 1157560359734657128) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 15838576660) (lf 8389369941) (lf 8389369941)) (lf 3326231)) (node (node (lf 52231030431767) (lf 9150548930943806783542) (lf 52231030431767) (lf 52231030431767)) (node (lf 118210990497927) (lf 127552476479496) (lf 118210990497927) (lf 118210990497927)) (node (lf 1062977070777794724) (lf 1126007667169984538) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342675)) (node (node (lf 8560118005452542083208) (lf 1157532865501102088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898132620) (lf 108856348934158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114456239) (lf 8560235113882099269700) (lf 17114456239) (lf 17114456239)) (lf 6862891436130552741904))) (node (node (node (lf 42333143965709) (lf 8043537107742221467678) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 11007172644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 882787994900283412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672121417788)) (node (node (lf 7896026202252887867526) (lf 9372026947921477763116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9371806279240076607646) (lf 7748263089678137262088) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 7748371183765775745046) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 1351717) (lf 9298122885732774887482) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 1125976880843964428) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 14093533210) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260771)) (node (node (lf 11611185293) (lf 1157533965281181708) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 1125982378402168846) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 127556637229126) (lf 16577880275) (lf 16577880275)) (lf 6198817661073102192664)))) (node (node (node (node (lf 13221798021) (lf 9372026936926361485336) (lf 13221798021) (lf 13221798021)) (node (lf 3288670225) (lf 1318926) (lf 3288670225) (lf 3288670225)) (node (lf 185823505596499) (lf 1125990074983677966) (lf 185823505596499) (lf 185823505596499)) (lf 140204310192311)) (node (node (lf 43433863667727) (lf 7896044219945569435678) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 1157540566243360838) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1062939679260966932) (lf 14564270233) (lf 14564270233)) (lf 2105599)) (node (node (lf 6107144219) (lf 9150485879449511854132) (lf 6107144219) (lf 6107144219)) (node (lf 1450145) (lf 6051207670890045292552) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 129752439291926) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 127004935774343) (lf 9372081008709192351820) (lf 127004935774343) (lf 127004935774343)) (node (lf 6107553867) (lf 1125976880844062732) (lf 6107553867) (lf 6107553867)) (node (lf 8255266891) (lf 108862657576996) (lf 8255266891) (lf 8255266891)) (lf 3473785))) (node (node (node (lf 1188989886728962057) (lf 8043591149838238384156) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 20535787574) (lf 1157516373765963798) (lf 20535787574) (lf 20535787574)) (node (lf 119311307530437) (lf 1044943972181000206) (lf 119311307530437) (lf 119311307530437)) (lf 2056315)) (node (node (lf 936845490254913672) (lf 9372026940224896368670) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685107373) (lf 1157560357721391178) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1062958370958917652) (lf 122610245066955) (lf 122610245066955)) (lf 3408145)) (node (node (lf 103364831715468) (lf 7600959378354602573878) (lf 103364831715468) (lf 103364831715468)) (node (lf 7822338331541218279556) (lf 91268592222216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 909818389160312858) (lf 1892581) (lf 1892581)) (lf 3457353)) (node (node (lf 128104447402149) (lf 9372063014101892137072) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323595) (lf 8707809035685718540300) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 9076707902657212792870) (lf 139104127393965) (lf 139104127393965)) (lf 3539327))) (node (node (node (lf 7379454317793297612932) (lf 8043699236229295472668) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104730989123407757334) (lf 1318938) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 1062977062656868366) (lf 135804250415315) (lf 135804250415315)) (lf 140204578857147)) (node (node (lf 1252047979033067543) (lf 9150512894450206359592) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 17248911468) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 747680004065935382) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 999903581619609750) (lf 9372026953419035902006) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7896134315035445444742) (lf 137448081276936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1062958370958917658) (lf 15638257831) (lf 15638257831)) (lf 3539287)) (node (node (lf 1425580) (lf 1157554855733985288) (lf 1425580) (lf 1425580)) (node (lf 52232104534031) (lf 129749619998734) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654084542638) (lf 9224416979728653418564) (lf 139654084542638) (lf 139654084542638)) (lf 7822230214356251344912))) (node (node (node (lf 112710479126669) (lf 8043564129339985739806) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 1157562554194542628) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 1062931982679457812) (lf 5973401673) (lf 5973401673)) (lf 9445872513899808129212)) (node (node (lf 13745439023113) (lf 8043618181331607306286) (lf 13745439023113) (lf 13745439023113)) (node (lf 499769) (lf 74768535633928) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 7231871356900223533078) (lf 14967070935) (lf 14967070935)) (lf 3506473)) (node (node (lf 99517413531813) (lf 9298140900131284402234) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 1062926485121302540) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 1108013059601661978) (lf 132506789388457) (lf 132506789388457)) (lf 3309929)) (node (node (lf 15906218125) (lf 10805673996) (lf 15906218125) (lf 15906218125)) (node (lf 5436416017) (lf 111055640674318) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 137452242026566) (lf 69827109511255) (lf 69827109511255)) (lf 7600770210677578252312)))) (node (node (node (node (lf 13355786375) (lf 6641539521041959993372) (lf 13355786375) (lf 13355786375)) (node (lf 11879702697) (lf 137449758998542) (lf 11879702697) (lf 11879702697)) (node (lf 120410953375891) (lf 1062940778772611086) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934)) (node (node (lf 26939175854089) (lf 9297996769550045495326) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845873339) (lf 17248600134) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978075) (lf 882796790993436692) (lf 67626206978075) (lf 67626206978075)) (lf 3187075)) (node (node (lf 50031738740763) (lf 8043735278220454035508) (lf 50031738740763) (lf 50031738740763)) (node (lf 1614019) (lf 738665108095582216) (lf 1614019) (lf 1614019)) (node (lf 1826977) (lf 747687700647411738) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 1035923583082487942) (lf 9372081009808703979598) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416455883) (lf 9076545758776975998988) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930564993069) (lf 115459727441956) (lf 59930564993069) (lf 59930564993069)) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 7896026204447548293148) (lf 110511187370119) (lf 110511187370119)) (node (lf 103366442524836) (lf 10805755926) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315090) (lf 1126008766681628686) (lf 120960776315090) (lf 120960776315090)) (lf 68727732002907)) (node (node (lf 29139004497941) (lf 8855256902879259574312) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 1157552661676752978) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867210) (lf 13556596756) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522833)) (node (node (lf 17044242358287) (lf 7896125297933001785398) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1107976775717404698) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 128105521160359) (lf 2105377) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 9224416948942327840780) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399170220) (lf 129753513033766) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 981891933633462330))) (node (node (node (lf 221197) (lf 9150566931048665137180) (lf 221197) (lf 221197)) (node (lf 105015642742935) (lf 141303753916442) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 15838576654) (lf 135804250415255) (lf 135804250415255)) (lf 1144052860663513274)) (node (node (lf 118207768879251) (lf 9298239969427482083368) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325087) (lf 16510099574) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 945838390623027222) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 270367) (lf 8043681238323460374586) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 738667307118739468) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 945866977925742618) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 59926403915789) (lf 1125988426656464904) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 82465117093902) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132188794928) (lf 135253084520516) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 8043618164838932889616))) (node (node (node (lf 918820095555379332) (lf 8043591150937750011934) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639513) (lf 1157540564095877158) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 90162369609748) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186634616894)) (node (node (lf 101715094462601) (lf 9150548926545760272430) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 945830694041534472) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 8707745990788493377558) (lf 14967038159) (lf 14967038159)) (lf 3506477)) (node (node (lf 810742502202318980) (lf 9372080998813587701818) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 119310502109321) (lf 7231799293808627335180) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 1126029657402867738) (lf 136905372803273) (lf 136905372803273)) (lf 3441009)) (node (node (lf 8707709976289488437388) (lf 10804690958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 213006) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537923153974) (lf 9224416983027188301898) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7895963151853741735960))))))
set_option maxRecDepth 524288 in
private def p24630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x211403d88e90b460ac40f1414f819a1a6434b895d0d1a147418d830709aa0acc28a82fd029e055c44645dd8efe177477d8ef88eff1a5c34d895b0a560c6c18a827f1e023b9a2eec9db0d2e1a6c4ad894b08fa1a644ae868d0c561e4c35486b90d3a255c2ee85a11286168c4748ee30a5e149477e877f07a20e04566477f80d201e43ee81651dc9177677186970d36256c34e89570d1a275c77e85dd0efe1aa43c98f011dfe252c23e862a9e07387c3954f0184fa09fc461804f101d3bfe77189d715960e0477c45dd8d2e1a744ab868d0bb93bf610c821b118601343ee4efb9dc61a5c34e89570d32257419889430b42275c1c08aca9df314ac29284409dcb0fe40564ee39dc63b942a18acc9def11044a54ef584360fe42f14ef3855a19c2778c84500f604f2777c2b309aa18ac3388eed8f223bae3d287a29dd33a6c3ee802b1dcf04344074e9b8a5e0c6c18c8079017110ce23e84cf0c5610cc74d87909dc31b9c393c7590e4d243e770890e9dcb1a7434c85bb03ee3b5a771c6970d36256c34c869d12ae15a446183151dca16ec7458e450d2e3b8a772c697062a0c3c2a582411dc7243c769ced314e11b6635786d89dc305dc11f4edf86563b7629a87210f3b1e743b44edb8a560c6c18a81090036043276bc9f90d2e3b6476b88449db3149418d830f02793b5e52c812514653b561878307097e0a8a769c23b14653b462ac85d09d9f1a7434c86970ba214f432f4ecd8ab60d72379c0350d631bac3ce86b08d471bcc35183449d93093c7344aad88d20d7254dc02306b9285650a8ec91d95285634e8697155a17442ad8a9b07aa2852765c69d0d3216e2764c69d0d2e14dc2e84ec78d2e14142994ec58b0218d2761c22502ee0722168c4790d2609d416885fb05fa18a4750871686bb0c841ae4ec18d2e174a75fc3070a3a056275ec5150cfe3a5c3ad42bf857e3aee0b481389d6f05a426e8eb69d7305a415c82db06391fc6047808d0fe13ade27c85329d4f0c7c1fe84f91d5a3a9c299839f091e0cf22f5c69d081217aa75ac19503913ace28e851f06393ac62f6826a9d5f1a742f54ead89ae136419e4801873e0fa23fbc7f701162002755c71505f93a9e1fe8ea70a653aa618f833a9d333a6417e4ea786e20fa2752c321069a002a30ec61d0a7a1882751c5ed0c3138e635787668d9338e43644ea18d521e4a74fc5150db61e943ae4e9d8f4a1bea74dc7a50ea11d8e35687630a29009e1a680268e871d943a14e998e263a5e3d887ae9d2b1e7c3644e938f4a1c32748c1d1004a0e1a747c545067529de20780bc93d7161431a49e9844a0af40bb89eb13d20c7253aca7514ee0c72746c5ed0a813a2e0bb82bd04813a262a18540820b05ac0824e8789ca19e23c5c78b0d913a162ae85409d0705ac085415382ce0b7c0a94e818ab6150273fc5590a810e9e19183a68d071a142ac862286ab0c841aa44f18d1e13c43414e7d8d1e1a0a73dc7a50db539e634a85e11cef0bf43c087830e3139d63d2877c9c6b0c7c1b98354936707bc03e47538f621d4a3a2c7b10e8925fe720818c91971dac29a46cb8dde1de436548c98a5e149400d800b0022231600683d08c8f0c641878017002a07fa320c52f06360c6403c80b48c731a6434b86390c82191c32589b28c8b1a7434d88cb118a159c464463f8bde38d231cc6990d2e18e44bc863f12fd18e6322863912ed398e73183429ce71d643984e719c4a1baa4d4c69d0d3626a2352c6a50de539be37983470d471a9439944bf83121a7434d86990d2e149428e86a30bda156432e865f1c6a174430c861b09360a5c25f83d30886092c1f182371c7a1c1454b8a1d8d421cb41a346a38d3a1a6434b86a30a6e14e450e85d29cdb11a401180f28d471a7434c86970d4617442eb853d143b080432f8297143939ae0d281ab03522774539800f030539a671981908d471a7434c86970d46198432e82970a7a174c1008a1d943a38c61288e311c55399e34e869b0b0e16241af81a5068639960c68e638e621d6437846a387a60624183831504d2398c25e83e3153e1a8c50eca5f00c62872562c35f06c60d9c54a89dd00220ce2351c69d0d321a5c1288e650d421c1411b82970cbe14f42e9820103221bc43518731068e11245624e658d3a1a6c376872d031e0d1c1a181a508920d7c72f8591157d398e29785250a3a12fc19285f10a82156c1f44e618022002a72fc69d0d3615ac2b68954935315ac2b689a89cbb02ec0054e5b889239661a38e57882e3956396878b8f3e1d2239ec78b0e791ba635286e89ca71a7434c8e3e9ca30c8c00a83bf0679393e70f87469c9b0c5418782429c8b1a7434c8e448d831e743604e4b84860612724c01b00151d363ac874c8edf1dbc29a4e478a6a10543b7c76f0e971de43a54e4583e216ea721c43f0675390629a86ed0f3e1daa71fc3bd0b7138f620b82371c771d343ac87089c731e7c3824e3784a2388e29a8e23046d38d634d8697062a0c1c30c861b08d6099a719c6ed0d421c1411b4231846238c60c88e190e0938be35086ed031d38b61278a429c57094411b4e298ede14d2713c7031c4b1e743704e238ede1c1e3bc87069c4300ec05b49058bfa24124cec5fb1339387e3ce87209c3b1dac70dc79f0e591db63b685349c331e7c3764e178d3a1a5c10585d29c2b0fd410c856b0bc1) (q (ReplayFast.packedGroup 6 0x2344e242758d2e1a742978319063602dc3f2852b0a3a0fb41fb83f3133626340bd83e9077e0e1212bcedb13ae29b406dc0cd0d3a1a5c34d89b70d1a036c51780df01ba22dc43289ab029e187423c85fb04ea0b4c52f811112fa189c76a879b04ae1abc3874a6d94da29c634e86970f82002a536c52b06360c54006810c945f149418d830f0271275e18d83150a5604224e7ce9f026126fe13f862701fa1e644cac7650dad264e4ed8365152500be2b5802e923b0acc09948d384f218aa41dc8d310762a341b38a8e91a31a7434b88d10ace2472468c69d0d2e23444c6469f8ad21a7a4c0c6d30f2a1d7a355c6ab0d75255e07e894302651e263cf878891db0a7471148d390760da446948598d3a1a6434b885911da26e248ec56d11c123462b488d0805f00bc4ea48ed8b4a23c242cc69d0d2e2162469c365153100c634e869b0b221a5c4db881711c226342b6803113a9230e7168a8890b316842d388ee90270a8c0ed42418c561c343d2879082f71a5c0bd8315061e0904769891c8fc30e0419c477f865e1c867708172842b1a5c4ab869d13261a644cb830f063205ec0ff88ed0b4629b418a8215145d1bb635786be8d3f00ac4ea4215847e08ec48e417b92ae1a5c34d89950d32265c34e899302f6004c10a88d30ad21a7c47681830b46151c565469f83de05ea156ce1d0a6908560bd806902de1a5c34d89950d32265c34e89930d1a0ab44c083f50ace08544768179159a1a7c2c34215842a168c15881e50bc639d437d42ad8d2e1bb402682ad0fc11bb634b82ad0fc214bc18c831b016d0ab604c817b00261dfa0bdc16f0d361a5c4ca8699132e1a744c9852f0a56149418d8319062a0c3c0bd85650ace15a44c088d30e421f840b286ed02ee2474156813d10b2204c1c381d10ac6385a409c2790052013c4098485017e03f411e8e930da11da6297852b06320c540208e908ddb1a5c34d89950d3a264c0bd8567130215a446987210fc2255c34c89970a4a0c6c18788ed0b4627d403686ec8e4314bc18d8319009a02e2376c13d10b11a8612884bf15c905ee56686970a8e1a6c34e852506360c3c09e885902f615442c442d18f2e18aa0bdc69705a2247456689570d32265c34e89930a5e0c6c18c817702f6071447680b911861f822cdc5470d3a1a6c2ab81b70b110b464ab8ad7159a1a5c34c89970d3a264c2cd869f05a214d234fc315060e155c2a98a8515c209a4128814e85a31dac350872d0dda1da434f87210d361a5c4ca8699132e26fc1568acd0a8e1a744c9852f06360c642c48587034a07140db835f01722a143f0818d031e086c19582d115260d141b98a9e92bb3b74197495b8ed214d24abc6990d3a16fc34b869b132a264c0f886990d3a16fc0ee8a711d96150c2a48acd1526159c2b4894b86563b840b849438db61e94368493d8d561e02487c315061e0922474c00d03fd230e09181dd0b4601b404389f4908b1a7434d8acd14e207142c8c5910a6e163a41dc9d1139e0d8c4ea47378c560db43cb87830e6d203e06180c110751f76009800a8f7b00e4005432986520db20a7c6970d3a255c34c895d029e23a42d189d686530c9c220414f8d2e1a6c4ad8329101e09fc34e8957029e24f42b3848107ea3b8c34c895d0d1a14bc2928ad70c5616843cb89430d561cdc3de836d108a0c9c1e847bd8d2e0ca4407814f127a00a40168e9b0fb90ca634b8ee311860ca43de852b0a4a0c6c18a8441087e042476d86471cb9230e34b869d12ae3b8c34c895d11d2168c56b488d838a060a422c0690d2e1a744ab869b12b6053c49e856709020fd4346827f0c561e4c354888d02c61ae442280750fba086c056488d80d21a5c34e89570d36256c0a7893d0ace120434c895d0d1a3bbc44685a10fba01e44a143298d2e1a744ab869b12b6053c49e85670f7a0ca446180151dad230e7478acc86531a6434b895d0d36256c4a5869d12ae053c49e85671dc614bc2928315061e0ca44a183d100d22b5c2d188e900f201ec3ee88451db209f413c890f11850ca62d083291521053e77186970d3a255c34c895d029e250c2d08ad68eff07bc040414f8d2e1a744ab877f1186053c014869912ba14ac18d831513ae168c77488e88eff1dfc4ebcee315ad1dfe0a780291dc61a5c34e89570d322574297852b0a4a168c3bf88e91d361f744eb83d1071201a403d8565108a3b6477b488d8d321a5c4ae82b309aa1a744ab83f90436059434d895b0d1a0c6c4464ed98d321a5c4ae82b309aa1a744ab83f90436059434d895b0d1a0c6c23e888d8c561e443c986a70d521b6c35c875f026202a428a81471d7e22324ebc6970d3a255c34c895d0b4623a43bf814f00521a6c4ad868d0a56149418d8315061e0c9c198894b08fa133c4eb85650c561e443538751086a043440780c11de1275e0a780290a5e14ac18c8315070e074401285630bbb082c0d1414f93b61a5c34e89570d36256c2ee856911861a644ae868d1dfa013c026880f0fba058c1fc814f128616844eb8069015a1af435687850bbd275e34b869d12ae1a644ae85a11dc627d403789d6829f1a5c34e89570d36256c2ee8569118601343ee804f101e3c0477e814f1dad275e76c8844829f1a5c34e895707f21a6c4ad848502c61a644ae8069015a1adc35c86bb0d4e1aa435586fb0da61c643b080fb029e) (ReplayFast.packedGroup 6 0x85601881970d3a1a5c18c830f02f608540ff88ef10b201cc4fa42158062027435387a30d321a5c34e89b909aa1a3418a830f03c3166477981e081bb397421e409f8a9a0cea018c031001e1a5c34e87c1013e393449580bf102e3b6c005831b062a14ac06d8108813f05bc04e86a70e1a1a6434b869d13720acc34d89b7013e09e411e40318d3a1a5c04e86a702a2268429783190636065c05c87e50f461b6c34c89b905661354346852b062a19c42cc8215021a205c05f892b006203741c4833102f601bc42c89c302ee00ac47040318d2e1a7418d83150a56043440b80bf125614bc18c819701721f944c68031026205dc03688ee842b1a5c34e852f06320c6c0cb80b90fca1a644dc84d502c2149448e806f042a0f44198898d0d2e1a7429783190636065c05c87e50a560c5408689c7005a205a0a8c6970d3a14bc18c831b032e02e43f287a30ea21b6c34c89b9056613540b0869b136e1a34292847d0ce21664070891d086a01bc19383d10429038634e86970a560c6c18a80c101c104c634b869d0a5e0c6418d819701721f942958315138600b4070c10d102d03762cd86970d3a14bc18c831b032e02e43f2809d0d4e1cfc36d869913720acc26a81610a4a147477c8327066205ec03783f3026227b41d784bf071627f4261870e813b1a5c34e809d013f3934495409d8e2a1b7c36886990d2e1a744dc82b302c2065c34d89b70d1a14bc18d831904f2095c40b80dd0a1a11e424089ab131a275c07080e3116e053c16982fd016a1f9404f869d0d2e14ac18a82f5042e02744708151009e22dc0708e82813f1a5c34e869b136e0374240898d08f226ac28686d104ae205c13c87150dbe1a644dc82b302c2065c34689e701c2038c45b814f05a60bf40a88217013e238402789c281bb1a5c34d869d136e09e434687910c4e18ac3688257102e14ac18d8315021a042437d86af01be03744d585fb029d1bee022804311a11abe76d8a7084af09e40b08485017e03e20cbc6990d2e1a744dc869b136e01a412b881702c6121413f8e4d1256065c51786ae832f1a6434b869d13721a6c4db8e4d1256065c45b8257102e09fc24280690d1a0c5418380cd019e053c13585f50c4e1e4435386db0da628bc43246d382c6135405f891c8d6f058c4ab42b18f2a1b4a120c993153d065e0cb86970d361a744db8257102e09fc242816300d21a644dc87c10a4a0c6c18a830f0482002c009800d047e24ac15880cd02721abe43284d5017e24744a180f88d5b1c5c17e42b19482276c07b8a328483147418d830702ae1a5c34e824084df0a8c4be424184ae205c34b869d0a56149418d8315061e02ec121843f027226844078a3283c308fc49541af8486061a0cbc6970d3a095c40b81970d2e1a6c34e89b70a5e147418d8319062a0c1c05b801b003a00ec01c815b11a2164445b8a211475065e34b869d04ae205c34d852b0a4a0c541878241035e065c02081e1038a15442c385450d59078634b869d0fca06bc0cb8041131a0fdc00e802906320c540e5816f0d2e1a7412b881702c601a434c89b903de23bc158821303c202b437d87a50d6d065e0d7869d06320c5413786a903a206540cb8ec08d531a7434d869706320c542a885870a8e3ad42e9426f8d2e1a7412b88170fca06bc137852b0a5e0e143b485730002147418c831504ea0fa476083bf032a02040f781c884eb1a7434b85d084df0014000869d0d2e1a6c28e831b06320c541838023004a056c0e881c9116e15542a386af0b0e26ac75280d11336023450241af8d2e1a743f280050002095c40b816300d223840158217120600c40d786a90d7202b41f6899b1d4a09d20d7c21700561a5c34d869d136e09fc24281630d1a14bc29586d30dea1e4c07d80cd151e0e1c2b281af0c5206242fa826e951f0014000869d0d2e147418d83071d4a266c4e2815b011a22da481c6970d3a1f94470821704ae205c015824100021a6c4db827f090a058c034851d06360c54183801b003e007402d815b116e240c05686b90d521b4c07d8a21819e099c0a749038d2e1a7412b88170d3614bc29585250a3a0c5418783f307da05ec4cd83e9077e0e0c2a885890a8e1ab612484411256030c4d042418d2e1a743f2800500021a6c4db8257102e09fc24281630d1a14bc295851d04822a3c1f983ed07ee05ec4cd898d1d4a240c470802b01fa271c36b801b003a1ab41f48a210f320efc1378a910705240e00080051d4a010413a42418d2e1a6c34e89b704ae205c13f848502c61a3418c83150422085c109890311c223bc0ca824101fa271c36b801b003e1ab4510879903de09bc0e58a918bea15943144a8f8d2e1a743f2869b136e095c40b827f090a01a418c8315151a00a4016802b131a23843b485651522072412088ef0d321a5c34e89b9056205bc34d89b704ae205c13f848500d21a3431587910d4e1bec0f0424180520c5418c86970d3a00ac4708a91039205bc016898d0ed2159434d89b704fe12143468a8f1d8624ac120823c95231a7434b851d06360c1c01081951402056c481808b116d2a3e34c86970d3a26e4292831b061e0acc09c8864951b058c07e80ad14db1b4c3ca86b884df1a7434b852b0a3a0c54183847504de26ac069814e8e1f12bc4d746af8d3a1a5c297831b06320d4c00f834f133602dc4c687e5005a))) (q (ReplayFast.packedGroup 6 0x30405f89a3125a0cc41248177010d01d634c86970a3a0c1c18d80cd02b622e43468525061e278c09e814b029a219c17e812f0a29012e34b869900621a6c4dd803f0ace26442b488e5009a1f9c0278819063614941878069009628cc09e886700da02fc47881771259012e03480310d2e1a6434d89bb007e159c4c8856911ca013c40c8a330d321a5c18d8525062a0c3c09e824910ce02fc496403f8d321a5c34d89bb007e0ebc01f8049159a0e040bd86970d32012c3f38165005201d43b286bd015a08643c3871f0df21e043c187970d3626ec346815f11ca013c40c84850c550866018868d0bc1057e0d280690d3a1a6c34c86970a5e149418c830f036205bc2a885890a860f440ff899700e223c203ac03f159a0e040bd804900621a343c285e0809700fc5668381009200a434c86970d3626ec18d852f063202d4026804b00d2239440c827d02c612140af8ef913460864478807510ce03040ca80fd05561b5c4968765121e1bdc0b781b084331a5c34c899700621a740ee85a50b7e2b5a0afc6990d2e1a6c4dd848500d214ac292807900ee23c443382af02be065606084d10d6d05ee01486990d2e1a6c4dd8031063614bc29585250632144c28883f907e21f9c4cb80b5009a012c03c807700d2239440c88f110ce09f415786b70182057a024c0310d321a5c10c821b11ca01343f3403f959a1a5c34c803f10321a6c4dd8991090200c41fa869d0d1a0c541878591038a012412487e7125a086c13c85e10f021e0c168403f807e033434c86970d3626ec4c8848100521a340b1827f01f61b5c3b287990c5500fe56686970d32275c40c899100521a7434d8591038a1a6434b869b137609fc018868d0a56149418a830f049224b419d8a33064e030c0af403b8d321a5c34d89bb006200fc4c8856700762b320afc441134500ee34c86970a3a0c1c18d817b0036056c45c815f003e00a4018869b137600fc4c8856707ea1a74346803b0b221f9c01e821b1032178434c86970d3626ec13f84810062159c1fa868d0a5614743c087850f061d943cb86d50e7218a407d836b0bea113c23c417b80621a6434b869b137600fc4c88567063614bc2958319062a02dc3f3817b0046042c40c802d032a27520bdc0310d321a5c34d89bb007e26442b3852f0a3a09d45088a9902f62aac1f483d5133d09d601f819482f71a5c34c852f06320c6c05b87e700621a6c4dd803f1322159c00087c3142227540bd883b0136153419c83bf13e5065634e869b0d52164201fc69d0d321a5c297852b0a3a1abc3f3827507a60d341f4803f070e15440ca8ec0807f09d41a680310d2e1a6435787e707f2086c0b2869b13761a3418d852b0a3a0c1c014801b008200fc0ad88e5103222e42b4827d090a17843c087830f2e1b5431480fb0bea166a0cac2010d5e1a7434d852f0a560c6418a8387070a15142c4819503920fac36f86fb1cce273404d89ec8df7274404d89ee8dbf00040f783bf01010fae5058e67141109d634b86990d3a14bc295899f07d609d401183870db715442e842758d321a5c4cf83eb0d5e1f9c18d852b0a3a0c54183810b02b6206445c808d138a00ac47287690ae609d21f5c03107d61a5c34c86af0fce086c0b2869b13761a3418d851d060e00a400d804102b6239445c8569011a178405587850da31d9435e46af863614bc18c8e2080771a7434d831b0a5e0c6405b803b00721642353c21b07f202a234fc15b029a22e22cdc0d108f311d44d640dd8d2e1a6440c87c3063614ac292830f0272219c06080dd134510f634f88e4886b003400543af84fa09fc472804f10310cee1fa856709021cda137c1dd0109095e2a98540847f15cc2a0417b80621a6434b852f0a560c6418a81d3070e2394017c02f1321027634e8699013a05ea11ec32100220dd419c42158d3a1a6c2aa858881b7036c4318853023e20b20f0c3e3074d036e06d88a1022625e20cbc5a115b905464f98a55024a28b2098c32107c60e8a070ce770bc5036e08c8111116902e62ad85d081432a041288ace80631a7434b852506360c3c0cb8031027a219204ec5bf10b227d2018c031019a1a7434c86970a3a0c6c18a830702ae22dc04e89af0226036c40b80cf029e02845318eb10cb9028634c86970d3a26e418783070c6e190c137409d8062033434b869d0a560c6c18a80b90d2e1a7404e80a11342030451240db806203344eb40b98212205a050c6970d3a0c1c28e8031019a0c6c0ab88b70d3226e434d89b70d1a14ac292848504fe03444d5841908e613042fa8637056613543368eed0c4d027634b869d060e147401880cd0636055c45b814102c21a6c4db868d0a560c5405089a108fa042404e88170052033c06089bf029e17d413540a18d2e1a74183851d019a0c6c0ab88b70a56149418a8109102e03444d58419087d027634b869b0d3a26dc18d8315006203342958109102e09fc2978319032e02e43f2869913720acc0b0868d02a2038435389e5138e1c5405082fc80631a6434b869d137213543468315061e027435387a30062078410a809d0d4e065c34e86970f8214bc29283d1047a279c06d88c902a204c44d083311319036e34c86970d3a26e404e86a70db6065c4f38031062a0c3c06d8817047e1b4c495423d8d2e1a740cb830f063200c40ff88ef0a5e0c6c03680b50fc9) (q (ReplayFast.packedGroup 6 0xa741ea815e8d7b042c76a81978d7a2a22085c6d5060e0c54134852b0a3a11bc292810b0b9a1aec76781971516130413e41978a5614742378307062a09a436a810b0b9a1aec7678307062a09a418d85250a3a130475f827d0d42065a35dc6bb061e0c1c15146f78a7e0c6418a81cb03a2003c72446e18a7e14bc2958383070e1b5e0088e488217154434e86970216175c5508a89159e0f4c36b4197829e286434e8699063614bc18c88f3129a254444385cd128a02343ec80b50dc20764767892f0c8207dc31e8197127d1b86479869912a21a744a68537052e07542dd88e70b4639a454146d5860e1a7434b830f0402175c0ed83d30daa0a8a36fca99159e112455f46d58a7a1a6434b865d09363b5453c86d515111b5e34e869b11fa23fc1a385691cc91af653c844914fd0b4634d82d10d791b5672d8a7e8d7f03b476d80f28863112456442d18d3610c44d482d08d7b10c44c48569119d05ee0ba85350f3a1b82018c69b0d2e00c44d8856911b900be0bd802f0d32053c0bd863d12a512be017817b04a2297c2578ab68d7712fc54246b79cde0642354ce63032109f634c869704fa00bc4b8863b12dd1a8e092883e8d3f3864391427d8d321a5c13e896c8bf72a944768a5087eb2a5c5528a51095a0fd22f0c3d3074d166e14e8a548a2715a44b1448195ca2a2423c8a5e88fb094423cc29d1cd110f61008e6888631a7421843f187e228dc12988c286770d3419d4219869a1a7434d82190c7a19144bd856d12c1086634e869b0d320862218c8d91352261a1a6c69b0d2e00c4468834d0ad6263a206c749082d0fd63b7841687d71a7434d83eb1cbe24e42b4893a87e3094446140a19502028473443eb8d3a1a6c45f88c10ace22ea1d7ce41031d0db64a688bd0ad2253a1b5c8d511ae159c466434d8d361a5c46888e282171a6c34b810b069a17e42fb88f2869b1a5c34d810b029e17ec480433b862a0c1c13480a1029d0b462b388da84fb269431e89a684eb1dcc29a4241801e002a116c443068d08664da88df0ada262a10aca8304a22b620bdc699029e24c431d8934805f1924321802e82ef14fc29b80150671057e34c869712ce25ac31d896882a3164c4bf405b811a023c43b405980b6000402c414d82c2030413d80fc8297089c05a410b91ea241447f403d807a042a09ec40d045a02da097c3fb1001038e20184d90a65037634a85e0818b102c05a40c389c219d204ec699051a18c204cc2b30cdd021e2f6825680eb00442a287e0808f038c1428046809f152419c404d891213fc1fe853280970584157806d0265012613f84850a2a260407c4047891a042201fc6a3031d00be017803f008e012c1bd83730d321a5c18d852b0a4a0c541878249021a11044968819009228ca025c047005e00fc34c86970d3626ec018852b0a4a0c6418a830f04922b34496856911ca074c1ba804f1466110440c80498186268a023c04700621a6434b899107ea1a6c4dd8481007e0cfc2b3836b0e721d943cc802f0d1a0c54187824911a624b2023c6990d2e264418d852f063200a405b80470fcd00ee2a58e44805f05bc01f86990d2e1a6c4dd8031063614bc18c802f0fce02dc01d89910ace211201dc6990d2e1a6c4dd803106f601344728569159900be01f86990d2e1a6c4dd8031063614ac292830f005e003c024813d10ce00ec1ba837b0882268c5668a3313f203142b4806d125a23940bb88f080771a6434b830f0a4a0c6c017800f009204f44338031013200ec34d89bb132201542b381c502a10126014803107f2086c0b2803f067e1a6434b869b137601a405686bf0d761c7c3c187670e761b5402489910ace12041b54049805200fc01d86990d2e1a6c4dd80310d1a0c6c29585250a3a0c1c1ba837b0882268c23e8a3314322b3454985690862239428a804f1032037413f869f01f500be017801314661a6434b804713220c6c18a852b021a206404c803f0d3626ec0188525145e219c06089a308820dcc043843c808f1a5c34c831b062a14ac0868819005a276a017c6970d320c6c18a852b021a20640b7803f00621494187813d0092219c06080bf134624b4220854d008e01b403788f1132e05dc19888e5042a00ba023c3270d321a5c34d89bb00620c5418389c3009600ac4c888e5066227a404e403f8d321a5c18d852f0a56149418c8315061e00fc05b87e7008e043409e881910ce012405f8243125901264f289c701362802023c6990d2e0c6c28e8307008e056445c40478d321a5c517886700d214bc18c831b007e02dc3f3869b137600c42958315021a20640238049064e012c4c883870a8a01d401588e50ae6021c5008a2b011602347338e17145101d601f86970d3214bc18c831b016e1f9c5178867009214ac018869b137601a418a810d10320c9c0258991070e1514023869d138a271c045808d010e241c4cf85cd0b11012e24283f9043605942b3802d015a0db435f871f0e75012634b869906360c54295810d103214bc2928385088226444d1802d0182271a023c6990d2e14bc2958015070a09044c8403f8d321a5c34d89bb00620c6c297852b0a4a0c3c014803f0aca159c2b4899111ca01241c1804f009a011c40c87e702c609fc24283f9009602b454686bd0d7e1aec3b2871f0f061c6c3b386d501f601d409c80878d321a5c18a830f10ce) (ReplayFast.packedGroup 6 0x2a7c0178e670a72010201dc02f1c2e056c018802f0d2e1a742e982010ba20f4c01d8e670a72028201dc4bf007502860178e170d2e1a742e885d3097e0c1c18a826906363afc10083d30a4a0c3c05086b7090204e40a740a1805e385c018852f0d2e1a742e8851d07d20c8c2a085470a8a065c18c8ed503b20c3c2a181ff001a12fc183831504d20c6c75f852b0a4a0fc400d800b017611bc26081390d4209f40a78ae0806300bc70b8a85005e385c018863f0d361a5c292851d097e3b5426080a1154a18e41fa86f90bf5028625f802f0d2e1a742e98e17006218fc29785d10a3a0fa410083d30d36010429c80a10886187412586a901be2b4c23c8a5481bf0d7c76a81d906c62a4c19185250a56394c3238e4281431a5c017869d0ba20f4c2e9820100620104297851d07d20c8c2928e170c7e12fc26083a51daa0764320869b0a561adc1a3824b0e5a1cc4310879f0eb211c43a486f1031a028455f8ad3007a2952050c1a50a720c8c28e8525097e13041d28ed503b20c6418a830f060e06a40d580a101be1b7c53a8a6b007a292a06fc01b0646394c32388c901be0142050c9d3139600f44f04041805e1a6c34b861b0c32092c22186b6806300bc70b8a85005e1a5c34e85d3040212fc018803b95422a9423e8a50806300bc70b86970d3a17441e985d3040200c4297851d07d23b540ec84bf0646028410a853900822b94240803b06860d7c562836706c604bc32089dd152a18e400d801108620152020c215005e385c34b869d0ba6080425f80a10a5e174428e83e91daa0764183831504d20c6c75f852b0a4a0c6418782190886053c09d81ef049a072c020414f9daa12fc34d869904a2053c2fb893311162564421863d0222298a126c5390646149428e83bf1ca20e9420d84c0842b00bc70b86970d3a174c10084bf014217441e980310a5e14741f48ed503b20c1c18a826906363afc191854105a22b94240803b068e0d0c2218363152a1534126403b805e1a5c34e85d30402385c39687310f3e1d643b586f10a6a06342c981a9042a00ec53942d1805e14bc34b869d0ba214742e983e90646150470b8201097e02841e980311daa0764183831504d20c6c75f852b0432110c168854d02f20102168c52f0a560c6418a81cb049a01061c18040849b0c8c292851d06320c3c2a481ff077e0e9426080bb0d7d086601786970d3a174c10085d107a6094435b40319daa12fc1f88219049a2a845528a51053a00c2126c307062a09a41f8814f1daa12fc34d8699090200c42fb844f12b218f452342198432056e0ad8a0884331adc505806314a1065e017869d0d3614bc2958319062a07241c2858e8217113c1a3404185a20d3201ec4ad082d00be2ad855d005d00c6183831504d21a6c295851d07e211d40a7892f0bee24ca017c5510ab209341b6803d0d3a1a5c2eb82010632042c18a81cb03a2003c18382690062286429f853d0a56147401786f700160fc423a80390856065c36a86bd03b207bc0208480832f2864292851d032e12fc261402f8aa21564126836d007a1a7434b85d704020c1c18a82690632042c0e58031143214fc295851d061e02ec1f88475005e0e8c36a82a303b207bc32084af008308640a7402f8a3a15642958031017611d41f88551049a0db401e8307062a09a418c810b039628642928197097e3b5426181d9005e0104572419794f20f5453d4041829e286418d852f063207bc05a8218807b0c64085831503960744007830704d214fc34e869b063614ac28e81970dee002c1f88475007a01044a48947110a20344a2893701a2159c51d4197860e0c541348031063614ac28e80bb07e211d40848885101a2514068819714850936297851d061e0c1c1f485cd0daa204a10cc30f0636149409c869b043215ac2fb8a3314b21a8c4fc42198bf217f4456808d0fc5065e34d8697032e26740a741978bee17f44a4410b8aba042a0afc01d1cc1042e50c810b02b7018c526410b860e1aec2ad85590aa21734100868d062a12fc0858acf15ca09a41b5833b032e056c1f581d5049a086427887af14be1ec414e877b0c8a38540af436b897e12bc370836a895f00c405d836b87e212020adc4bf15ca14dc34e86990b7639ac0a88ad8821712fc35d85590aa2080408580a195a6166c050410b860e156418a8269097e0dac50c83070d76156418a82690ab615442e6853f0d360c6c297852b0a3a0e0c1c38011095e1b84005847507e2056c357810b029e17dc4a4856b911602343ed44af8a560c1c35d855b0aa214bc1c183870022156418a82690b9a00c429f869d0d361a6418d851d061e001405d847507e20424151810b029e01440ec85f70c8225244aa8959074628542d08940832f1a740cb84af0ada15a44c144af8d3a1a6c4cc856b13090b4625782d08df3110c125861c8dbf14bc292803b03de0f4235dc6bb03b51b56018853d0d321a5c25e865c8d7b00c429f853d061e0c1c21584bd0545144e3bc878c895f17f41f5436d86363afa018c55b00610dae12883ea806315742ac8030832f1a7434d836a82171a7434d836c8063154436a810b0d7a076c2e6803082bf1a6c289864480631a5c29e86990cbe057c50c81970dbe0c1c18a82690a4a147426083a7005e18e40188431834a25fa0afcaa508622b92018c4af006217f45508a5f156e)))) (q (q (ReplayFast.packedGroup 6 0x1752271c5230a42145c0008005004a11d423885ef11aa089c26e84e30699235626c84df0699089e042807f044e02da1e5c5430796234e2f285bc91a30f0c1d04769837e096c0d0402f805e1da225cc02f0971038e01780e2809b00bc02648cf805e3a9a466c02f1d6d14ce0178eb8863b00bc2994247805e0c72122c24706120912464c1eb03ad230e1e283bf1bb1178624d85e091830ea445fc3d3074122ee14b81da9173222c4594839924a202c060883890a3044c42848b791f223ec31d88f68e431c8419648ad87a60d0a439c1a5030921c600a83cc90af13d416c8ebc9037215c452811112c9206640d8873023221c23b6c29704691cf60d5818c873b1db439e8e290e960e741e9881906b922861af8342911725dc0888860910f11a419d4885887e0cda433ce290e0e08ca432c20103ad1bee22186fa90c7225c44180d30fe9216631d88a090a70efc1d04845804a0d6a421c1ef0026060a41fc01d001e06d402b47e1801e1f8241dc3210a8120b62f8854082c305841578073139d20662218416805f00bc55780651431205e0d4818c8fc306d40c147598fc208d235dce71031900c60d28758805f00bc01846a38d460d1a34ec1dd02f51a5e35d83a6805f00bc34e869707c61742398c7310659203e00f835a901b07dc0eb48019dba0cb23fbc54b0a811fc600f800a8fcf3bac21447e5849e388a3f1c72706551f8671d84148fb705c43ecce2f0dc51f0e0da87b08f830f141d047b1803a067a3d7c3630f451e9678183428f470d0c37e872a85f70d8c76f416582ca10c421586ab056202ac17d80fc8f3f135c261479d802e0ce23cac1bf03411e4e01281a28f230ba40ac478d891e121c1aa4783891a04323c0ceeb1d551dee12581a08ef309440c7477584aa063a3b9c4430ee310b41c2476f8aa21502283c50702b11dae12982368ed30af410e831c8ecf156c1ac476584a2062a3b0c25104651d7e2028eae8ebb149c298816902da0f3403f475b892604223acc23903091d5628986ee8e77155c39d475186ca2c9a36fc44d0dbd1d0622483448e7f0ffc1ac473b836e067a39cce990c391cde203814a8e6b104c398c35f08860d6a396c02518091c7e0128c1c87ab0e041ea44b988d20fd41ad83fd09711c76393832e89730d6c380837909711c6e332865d05760c5238cc2530ced1c5e0cf85c70b211c5614382d084e302ec63a426d84e20c04136471386c60caa388c2971c551c3e10081908d1709540c8860104021a2a386c1ab031d12e625984b90a651c2e71286ce8e0317c419d46fd9c3e0caa37cc5570df11bee73983468df306fc12c81a08def0d7c19a42078aae06ee10381bb033d1bd616885908dc3004402a46df84aa036236ac55506e60d62367c1a702e10f5600883d48d9b008c5f146c984aa0642362c7490d873a5406c46bf9d421eca35ec2ad06891aee24d84168d6f0c7c2a285408cf319e432f46b586be10b475446b3834e25fa357c363068919b6336861c8d530d9c1a246a786d22c8a323c64708f11a8e72a84128d431c24119469b880e02da34cc64d0a811a3611c817e84570ffc115468b8cf61762340cd91085e3262115c22b1d5d19fe1d5842f065d19f60d681708cf30b0c18a4677847619d22edc2010bb61752320c42f0c8119d611986739c4e05d2338c31f001519be49e858e8cdb1d8c3da466b87560cba323c74d0825191670d83448c83104c31fce4f065d18e611986c901ad18d61d5832a88ff163c0b1c93d086101260b18048832b11fc0ca44338d2210ca319c7f10fed053623f814c81331a4404c46318d363b12315c69b13d518a6349862a8c4f1a4c314413382c204ca310c68f0cfd187634786808bfb1a3c33e40a582ca0292053c165014d17ee34986268bf31a4433540ad82ca02b2054c1650151178e34a85e281fb058c07e40f982c603e207dc16301f517de348866c8bbf1a44338459b8d2219ba2c7c6950bbd15b638f87008ad71c44385453f8e221b3a29ac7110d8914be38886b48a571d6436645258eb21b0a28ec7590d6514563c1874089e31e0c37e44bf8f2a1d52257c7950e6912063d2873e88fb1e7c3ba44798ee214d2237c7670a2910c63b0851488571d7c28a44298eba1452213c75b0a290bf638d82fc884b1c6417e40ab82ca02aa097c4f9025d030e34c80c2829705b40a540c582da031204fc017013d013e18f804e88470594353441b8d2a3bd21fac02315590fc618f8eac87d7004c4d943d5863e3a3a1d2c6991d0d0e8e1448e8a816705b405940b782da02da19cc31f067102d60b680b4826f05a409b43a186460e8a0abc16702ad0cde18f8336867b0c7c19e4385864a109a1b6c32508490dae1928422866b0c7c19a435b86420d6a1abc32106ad0d661908358869b0c94214433b864a10aa086c16b0219041e0b58106821305ac084431b86460e8218cc32307490c5634c8678861f1a6c31a43078d3618ca168c69b0c6105560b3815482b3059c0ac42bf8d2e1a2a13ec6990ced09a634c8674849b1a64339413d82da04f203ac31f00e9011e0b580468433137415f42158f2a1bd20cbc2fd0a2a38e438e415b8e260bf20a7c2fd0e3e1c7209dce1b0dc504e614b81dd03b1037e0088386814307dc0ec40418646150201dce1b0e0900c634b802f0d3a17442e9820107a6385c018803b150a) (q (ReplayFast.packedGroup 6 0x5ac3f581130fe90a663b187990bf5037631b851f060a029c15f85f50a4e0c3413e816d02ce0574298831702d6037475787ed053222643ef8977102225d44b98691056609fc242821b0d1e1bb436c814f028a05043cbc423024a03e214cc16d02ce057414c829b02ca044445888b30faa1e5c45747ed82da05740b4816b1096218442f87d10fda217414c829b0f2f1a4413f84850436053c347c79b0bf5037631b851f060a029c15f85f50a4e0c3413e8565053a03722c0c85f022222c210fc11109aa22ca0b2c16702d205ac3fd81110fd903760b6816702ba05a40b588990fbe25dc425881112ea1a4426a827f090a189c3cb8799127a087c4b985c312ce13cc1f68762814f149c186863704fa05b40b3815d02d214c418b816b01b61a3c44f863b11321f7c4bb884b102213d426a80dd0436085c1088973118e22dc75785810b06171c4ba895f12ce121401683f7011a10c40b286ab024a029a06ec1691096149c186863704fa25dc26a82b302ce226427a82d902d620440b687df0d1e0574298831701ba053c3db879b1cfa17d451789731d5e159451989750afe257c1fb8483032d28ce0b58811090a18a2517c15d029e1e1c0b5881102da1f7c296831307f2087c0cb8565090a0c1c4ba40dd82ce226427a816b102205b43ef868f0a5a057413d827f04ee231c4ba8913145a25cc1fc828d0aca161406e895f0f0a120c3b14a2d8a620c5c2c08eae913f059c0b486490c7a22e231dc16702d218ec428c851113d28ae0b68169061a0c5c0ff801500fd1c961df801510a60c6446783388bc31c8c3928e1b0e960d0c2f08414937700141ac835d06be110c4dd49c7938e31aa514c4dd11f51af61b186bc851b0a341874a25877a0c62510cecd0f221d9a50ec35b07fa0d7250cc5ed0cc9285618c83fb074d2846008833690e3020c03e84d910e1203e1ba880e94170cb4392874b13f92826394874f085e27f41c9832e940b08ec500c175132704e411a49038a96264a380c3fb0be223542f8870112060d321c6c32b071a0d0a4fec42f0829027e18f809e8d6f154c35b49f9943a1d224fac16d02d2004c03f49f38d0a3b424f7c191046e27b610088ba93d7157410585d493d30c4c182826a93cf14c429386b70a82150c1e849e5847627fa4f1c35f1dbd278615181d893bb295c0318a1693b739c40b849d7847619ce3398234939327240d38a3493ab001c4e9c55913a317bc2a049cf85621ab24e6c0c1017e1c82329c3c50b7e194c18c428985120a040d04187802607f40c349cb86f6007c1ac440b80a2015c205814a938f2f2c09f8c7e938b150c3b749c380ae0144244840b0639087e10d83f901b902ae13f848501f629b405541938506087c0c981d08a1314240ab4177877e05da4dfc48f090e0d6a0fdc4dd098107e60fc81fb048d26ee209873f9c9e0cb22f5c5eb0e7e3aba4dcc563004a243c1ae8489071126de2b08e8c936b008412f81a29367112c20945358a6a1ca24d8c013078a07f404049af836a003c00e85470aae1cec0c287e1135b06841718281005d25be2a68184818b007400780c505160a144b78184907f07bc0ec40c580a2031441f49ab85da14240ac47a386ca1e8a4d4c1b305160a140bf8181000225ba115c55d045526960f389a4934f07640ed81ed03ce082412349a583da155c0db854703aa1cec0ce800105b606141408246931707bc4c543ff87fe171c0eb81e703e23aba4d1c287048d26862a380869317262c0eb48e789ca239a4cfc4fb0cb20afa4cec2eb05c2076a49bc2e3126d25ee00b854d131d239e473897b04f91e763ce83a0933717444ccc5d90447088c757499189ee0c742448487013d254e02684ff013e121c18e479d802e15343ce479189ee254a281c5030f21262e10681d91087004c0f78843131626440c349978bca16ea4c9c001131f07640eb8183030e263c15a899293230ad44c8499385ba264610f8246931f061c1448182931b0da4195498b83de004c4218289030d1e763ce88cf0631243e012890e9313003c0da8982930f14bc01a498589be0c724c1c183057a06124c0c02506b925f60f681d892f70aec0ec4979841625824b8c2b503b125be29b81a092d7186c311848b061d14be29787288f27158c3c9496981ee00da4b1c4bd0e0125860ed82b703ad256610581d692af0b040ec49558aba17624a9c48901c52546105819e929f0a1c187494d853e07624a4c3e306b9251e0fb80a10106251615c8eba92870eec1b8831c9283158c012819f0506076c16d893f927e076a073c2e501ce140c0ab493f83ae24ee11282b7048d24e62ae819e926f0b6c0ed493583ce075a499c16d02d6007400781b500a124be496832e91c3157c470492d9c9e1052495c44b1cb124760d3818d0e171c2c375490f8ac60d62483c50302a9241606c83470a7e1cca481c487120313fc18e48ff8ab21a1430c422b8ba61764115819e91fb01fc47dc2c11d7523e611081d68c1b0a1c38a830f0c0e183474448f58c1e1c52315c0bb08d617bc1c24291852218aa479ce9d03c509e613c85fa91e314041738617057d23be1de83a091cf0b0c2db827c91cb1264149810c91c71264084423f8afa08fa470c02308da0d72078c499061d03b6076800501e1237e25e831891bb17b473f48db8416203246cc1d705ba076246bc5510bca) (ReplayFast.packedGroup 6 0x204413f858104e616843df80a30a5a1832045c0bf0b4605b43ef81671132028c09589730b5e25941f9806f02661aac054808b011a0522099c16d0fbe028c05f85a3025625cc2d7896500de05ac4088313061a1b743698249122504ae26a8691024e05b43ef816b1022059c44c8a5701461664296831302ba05a40a383f90b020c3c305856508361e143c3893d0da2053c13d8273118e1684148842b12be036c24184f5086102fe093816d0fbe05ac40880a30b5a16dc4b9896500de134c09586dd02660a3405f8912851b028c189830d049104ae0b687df07f2086c05185990cdd049e52b816d0fbe05ac40880a305ee0be4157812b0556049c15988eb122625dc2d68973051a00ac1d188c6851b05b43ef83f902d6204405185990a5a02b454686d1090a1e142c085e30aca0a32070c21b07f203820b1c3f902c6106a2d8c16702d2217408888ae84f700ac13d80ad0256053a183c52d06260c1c2f280a28b03295c2c089748b47295c0b38169117103062968313061a149c06080bf048610fc488458182ce05a42c045a194ae059c0b489311106044c41e45678b621a62279c5430bca271423f864d0b7109260f8824888ff17942a885d2884717bc233833a8707086c2c7434984360fe423f4279878a0c6210ac4490d45029e05386430c7a22d2053c8591131028e52b80a70242028a053c0a302ce05a40538117104106c636c86ed04f104b60b3834907c6223c2b38aa8814f0474051c16702d2029c44c812d12e6028c0a1c2d905aa036c2e288f6814705a4053884b02ce226409689730706222c15984d502d620440d88975090a09fc10a816d0fbe028c0ae814301b613d430e87b50f6e1d8c0a783ed042205264b385c711ed050e0b687df02ce22640ae85c50b8623dc4b3821109e60fb40cb412d82d6029c40881b112ea08540b4884b02da1f7c0b3889902ba0c3429381470bf903e60a183f90436065c17e8129025a1b444ca8423027e03e20a1c21b0285051e10d848504fe0acc2d081438292051c0a182fd0da226543cb45a1856613541fc821b090a09fc0cb846f028a05043768423024a01220d8c215014e05ac4088169109605b43ef81671132028c296831302ba0c3429381b104f609cc4638931145a10ac4b980db07f20c541688291111617d44af84d50906215a10ac0a702ce22640b4830d0a4e1a442fe41b1814e182c30485a102d620440b4884b02da1f7c0b38899014614b4189815d061a149c18b82fd1d561ab436885f71dd608544af85f9118e00ac18a830f111615942bf84d5013206c44b9816f07f2168c05688eb00d207fa2fcc0a70c1618242d085f88c17059c44c816905b20b4c06d842b126118260b480a71096059c44c830d0a4e0acc2fec315111517e60b5881102d2212c0b687df0a5a057417e85f70522257a2fbc9950da2120c13e45a182da1f7c10b821b118e28b44b945858a5a059c13d829110dd133e29683130f6e18842fa82d0897f14b4189860905a1127e0b3816905920b3c444815b8856036a07dc27b042e00ac17e80fb0da2056a228c52d0e2910ae296860b0e29029e08a80a687070c342938314859b14c418b85831d5d09f601683f704f303f40adc1250159029e0b4830d0a4e029c18a886081f700ac10b89cf01f903760148386814f059c0b48827059a05b43e881650cce0aa4053885f04fe121406e866101f615940ad8211043620cc2e2885c82b7121413f869102ba056a07dc27f0d2205a40b687d102ba14c418b8eaf10ba086c1fc814f1cf21eb405185f902d20c5c2988eaf10ba159c42a87ad02ce028c2d0881b0bee14b40b485310a4e133c42d8331079a07841c140dd8d2205a40b687d102ce209c051851f02ba14c418b830501ba0afc06d84f501f61594757885d04361ce20adc14f0f3618a207dc16702d2209c27a861d0f663a8431440dd8d2205a40b687d10146059c0ae85f501ba1594313878f0f363a5c0a78211043620cc42e85c50bfa036a06ec5f501462b6c348816902da1f440ae8531062e3abc568885d043615a42d1814f105e20c43cd8279074620da053c66702ca14b418980a70cc20c3c0518adb02d205b43e88167104e037442e85a10b46206c41880fb13be00b401588550b0a20ba07dc16d0a62149c0b580fb02b616141c088c500a1056e0b6830d062e05ac02c8053038a23a207dc01b143e04fc52240dd82d205b43e8816b145a15fc41780590056277a053c52d06260b44333816702d2209c0b280a302d6180c3058609108203b406786631489028e28f83050c6e029c15f80dd0c161824051829d02ce05ac076889912da24c406a8a3e814718dc28f8305057e17d4293830d04fa059c0ae816b093e12b425382990bf61e6434880a302261a3c431889708f610ac25f845081471a440b3816b01da05b40ae816910421f3c41e8849019e09cc169847b08a228f43ab87530cd21b640ad8427014603ea14cc16702d21faa06ec0a70a4e0c3431b827d02ce05a406e82990fd7047c08c864310550a6631b851f060a0afc2fa816d02d21fac14c868f02261f3c1fc83ed109a170c42342998bf6121413f8527061a18dc13e87990d22129c24f815d05311fb60b681670fa6086c44d47eb82ce05a444e8113109d1e660b3816910a11a3e0b681670fa60fe41f6889b0b86224a2fdc16702d2))) (q (q (ReplayFast.packedGroup 6 0x4640b3816b02d2047c3f4827f02da1f3434980a302ba01bc26488230b5616dc414881904360a9439c406f8146295c025802b0232047c03682cf09da1924034816702d605a43f484850d260574336406d82d205b40b387cd07e60fe441185ab105101262db81d88057012c52b811d00d2295c02585fb04fe028c296816d02ce05a429387d3104201bc435802b011e036c024808b07e60fe4448889b0b5e16ac40c8661055e01b44fd81950792110444a408f82ce01bc43580690096295c051868f0bf6059c0b687d30056085c0b48821099a09fc24286930b3205740d8878708de13ac449808f0b86226a047c569083501be0b3816d0fa6295c051816900de1fb41098211103221d42d7889107e61714024406f8096059c0b48821099a05b43e9806914ae17ec13f8693014616640ae806f01b6022c02483f307f20fb4448889b112616bc2d585c710321e6443a82af0b360b5c3c0404994ae012c0b3816901b6022c2768821099a01a42fd84850d26028c2cc852d0a3e0c4c0ae830d0a4e0c140b587630f5602643cc8269143219942f880c100920334135847310c5022e18685270c6e09a431d406f8096059c0b48821099a05b43e9806914ae17ec13f84850d26028c2cc815d00de022c2b285e502c6226a045c16702d220840b687d30a5a0574298808b1136170c34785c51126109c23788750e8a1bb436c81b1011e0f6413e8029067e0e1c447408b8b3205741a4406f82ce295c02585fb00d2028c2cc850f094a13ac2748893112e01bc2e1889b02ce05a4410816d0fa609fc242852d0a6204b41c187850f0e17dc0d880dd111d01be0b3850f0b32159403785e30bca226a037c16709d6224c2538169104213343dd816d0fa617ec13f8599061a149c3c2877d0bee3bac44780990ae61e6413485670b9e13ca034c04b14ae028c2cc852d062605b40b3815d02d205ac0458113099a04643e987f5113a01a4148830f0c62223c2b2809d11361fb4241869508361e142fb876304e613b40ad85a080d3012c52b808b0226059c08c886b14ae012c045811902d6059c08987f502da1f4c0158217113a1eec05185990a5a0c4c0b482d1061e154c04e80a5015a01a4036806f103222442db89e70f32180c30386050bda029c43180ed148902960b3816d0fa60c4c296830f013a15940b587f50056085c29386b90da20ac42578785029a178c44a889b0afe223c2418328813b0fe41fb889b0afe223a045ca570096022c0b38169023a2082045c04b0242295a02dc30d0a4e09a2025c1690096212c52b81670236209a025ca57014616640b681670116059408887d500b6027402582f30536127c2c084850152168c10f80990f4e1ea415886ab015603f40928063014902ae52b808b0222059c0b687d502ca016c04e804b05e6028c2cc829b0152087c2d180990f5617dc45187a9127a0b2c43b82c9111200a4015886f032615942c1841b0b6102a652b808b02ca044402d809d0096127c2c0848502ce05a416780db059621dc164888902da1f5415380a30b3205742e285b107f202ac40c85b7114a01bc26980bf0f0a1b443a1876301520ec41eb85cf114d02fe0b681670faa0fe41c140ab87f201b40f186ff1d3a1b443be80ad0bc600a40158565032621ba04ec16d02ce295c04581110faa028c0b486950d2216c445985ab0b5a2294041806f1379016e0b6816714ae022c08887d50422086c43b85b10b8a05b40b38a57011604443ea821b0b62028c0b48213103216bc452806f0b5a168c33080a7014227ea025c16714ae022c08882a702ca05740b4830d0a4e012c286847b090a120c4558581114612fc2c280db029e133c31b8269113d012e0b38a57011604440b280a30b3205a4025827304fe09dc444858110fe10ac06d805b0b46087c44f80990f561e8474b809d09de22ac3078450813b05b40b38a57011604443ea815d0ec60fe431085b10bea0c1a02dc52d061a149c04e8a1904d1012e0b6816714ae022c08887d5054e059405185990a5a05740b48531084a053c75582fd09e2145449e87ad1cf626542fb88a3015603ec05f804b032e087c269812909a2206c07e88a90b5600a419885b107121594070404b94ae022c088816702da1f5415380a30b32142c2c785b10096168c2cd80a70b86171402d88a6809705b40b38a57011604443ea82a702ca028c2cc81690b5a16ac40c88a500da079402589cd076502fe0ae808b054e3aac0558425127a1aac0b6816714ae04443ea80a30b3205a4054806d00de206440d85af070616c2055c16d02ce295c04581110faa0a9c051859902d20fcc1fc881b0b6216bc40c806d11e5022e0b588110266160424286930256049c0b687df02ce22643df8a5702ba05a41868527011625cc0a3821b07f203e44bb82d9028a050416a82d304d2036c05588f70b421934014802b005a231c4af823f0325022e0b3889914ae05a40a181330b021a4c095812702da1f7c051859902ba05a405f814f01161eb4475806d13ee020c2d585a309aa177a05fc16b102204cc2c084850d26049c0b687df02ce226452b80a30b3205740b48213042223ac47b80bf0b5e17142d1896501b613542ef83f309ea1f9a099c12b024e05b43ef816b1022295c05185990a5a0c4c0ae860b13820c3c2b280e112e618c42bf88c700b200ac4ec412b82d6) (ReplayFast.packedGroup 6 0xacc621431586c60c1e3d2832c85f3308429c8c6518be0a4462382f918a20c1c38484790b26319c0f284bd11be0e943888662860f1c9c0ad832d089e0d945f68b0305fb02ec17a42f98522057462342f784661c143848e1b0e4e0d1c1c7832e85eb14ec179c00d1c910ace159841285e331241488c6085db069c367818d05af0774432415d8892057216ac0a1101a0a5c1008e3085a712f446f8701074d056e739872702b50b3e26b831c859725741c98e468593047c0f289a302310ace3a38e1f072a0cba158c01f06f60d6a157c32f07261052155c46d00460d6a153cc5903520d8c15382a984022032153c97f031a1bc47398727071900ae015829a854b112c35e429b988e0a660338bfe852316541d5895c851b0a342cb859318890a36625859518c509f65f383ab17d5092625485971c8d085e61f8593187100ae01585391842085c124842d043e31446338c5f0c56164c5f6827b84ea093c3528e2304ef27b40c8427398aa164c627426f87a6110c1a3872b0e5e38943838a0084d31db40ec42178a72085c124c1e318a1085e19385390a6e087c2a78a1718a2319c62f85931c52257438383a906320e8425884b707ba2ffc18e829d08ae18b411b824b0c3d078e34281e2805700ac0b28216843f0f1405087c1101a07dc16e82a30b8e0aec2df4217843e126c10b83a6843f10543a38e1f065e0ea41d0821787c630ea0e7c24b023d01a613c81ce805700ac03481650d0a08fc0e784b5042e0a5c24d832702c6092410f89e50eb10926503821e847f02843e0880d03ee171c329421f83ca14e429b854f039e126c25a8415042e1d3c14b82a10ad608dc123824b0c5e186a0e7c539039e0c62034c16500d20654633821b8b26317a034c3c50142203403482dd0545036e2f0832c80573084015816501b5085e29c81d9014219e206dc1e50d0a000c0b1853701b60574221811f1d46092c49b8287048e05a40b689ff00fa084e0ee867681b71a1450380db17c20574221811f126e097412341e583e6253206dc537049e112c20987491c3638641a3819107a608042ec402b82ca00aa058c29d095a38f2015c15d0896110c002800302c6103c29c853717da0794311861f0d1226744d580ed02d60a4c472810101b6091c01585790af607cc15c8055010a02c4108c3c306390796125893704ba00ac151853303e6258404282010752064434f832e805707640f982471d66149c260802a81070a74256875880d30c2c15b82b90a760c641d080690105078e25e88df04f2073e1e1871a839b12341aa41b187c61f020cbc3a1074e0ea424d892e832b391c4ae818789360ea418c4167824609ba0b2c42f17b1058e0f4820503ad0586225815d88261d243a38e1b1c3e056e19788c1068d053e2698160829b155425c40c5836a03120a4c31f1321051e16e8842828b0c7c4a9414386de250a052c551014902761fd809c828325043c94133840624d2096c02109c5012624280488257073c18881cc825307c448141278176221a092c5530ed1047e2f68682823317b447f411384162552045c021011501b62a5806c81fb158c4c040fb8aaa272a07cc54b030d03c6176850881c3158c42240dd926626ba06dc29301e1030624588f4817f0a4c47140ad85c2267a055c0210df102a61b4832c814f0c842b18540814b17942c440a384762f6204ec5230a520ff44424099898e145c262408f889e0d12045c56104ca068a038c4db04d101be15d865104d101b600981fd030501a620080b7016a00340058085003e04ba02dc30d0a4e012e7448314809309fc313402b82ce05a4051859914ae012c0158119023e01bc06d80690092142c28784eb104a016c41582a90b361ea449e816902da059c3e685c3070620a202dc16702d2295c03780db009600ac08f8119014601a402484eb104a17243dc805b0c9a15042d981d880d30c34293863704d20a62024c16702d2295c03780db00d2012c015811902d6047c3f4848502da1f3434980a30b32057404582f10596207404780491056166c3d5876307f217144144049814601a43498a57009600ac08c811f02ce05ac0b487e9090a022c178806f01b60b2c40e808f00da15b417a816d0f9a16640ae8049104601c404c881880e301c40f1408f82ce05a43dc830d0a4e132c264882b1046172c2b382688117059c0b48a5700d2012c015811902d6047c3f4848502da1f3434980a30b32022c3c3808f10320a94109806d0a22132c264882b104616ac2c7882880db1eb42cc816702ba05a4237859b00da20aa047c16902da059c3e6815d011e11bc1f983f9104616bc414408f82ce05a404e408b80d2295c025802b0232059c0b58169023e1fa413f816d0f9a1a4c051815d011e2064045809d8996132441585b71045022e52b816902ce012c015811f02ba01a4349811902da1f340b587e904fe023c40c848501461664045882b013316b41a48828811f0a94109814e811701a452b804b005604640b3816b02d2047c3f4827f090a05b43e68693014616640ae82a90b36053c3d5821b04261d8c414881907e616bc411406f80d2295c025802b0232059c0b58169023e1fa413f848502da1f3434980a30b32057432484ed059e01bc41584cb0552166c3d587ad0ec6053c1f983f90426208c41485af103101be01582cf009613b4324806914ae)) (q (ReplayFast.packedGroup 6 0x22c46d802c808f06fc43e80cf101100b6193854f005a304c0888539008e1464060802101760e1424980ef01d6097c0ac40c18222011c2968529014614e429b81570496059c1c284930a3205540608bed037f035406987f2818321f4060880882cf000c00282070342068c0d281c1037e083c3bf80b7048e0ea40adc07f058202020abc111008e146429080a30a72055c1c2849302b60fcc17884830522113c17b415b92c60b64126815502b5055e294852101460c9c0028157079a059a0abc005014614dc0ab841d091e12441d3831907521dfc0d2871682af028c29c836b097a129c16c827d1249011e05183270a7204d405d804707e60bc42418291089e094c17b41118a7214dc08885210a5a18b430f86190232092c130826504b603c41268157070a124c16c829102b70b1c0ad42d997ae11b433b42c7814609f443388811016164c0688bee82b7028c494827d1872056c350427d81460aca0abc005040e25e41234135870a12e419d4111864e011c1488c5e808f011c073c3a30881011e29c836b096212dc13e402d808e121c24684591826028c403802d1212241c060887a805b011c243848d0886115c22c8c13014612242948521064e153c12580e710f600b408883f305220bda088c539069a028c073887b097a23c42538927124a24dc135830905463aec48888350c7a0444601402d900e24540018005083e106c103891f016e1f5c016811d15ed011e02383270a9e14dc6098135058e055c23a42c78a7214dc28b850109ee13fc22085d1069a15dc00281a0826b028c221853904960b6401080bb0156119412f820705d2149c46a8247026a118c20c84e106320a445eb867710ce0774146829f058d0a461488c4688c7148c1a684b109660fa4478811285d3028c1938539088209f41f9848512360ba418e85e71242118c17bc2f71889118e14885a50cee2f42174ca0d0522284a16cc24b01460c9c29c853708ea145c28d850109ee13fc22083a70bb20d341e6819902cd055e01085dc825b00740964047864e118c235854f0aca304c05180470092007409681070882201c0ab827d871a285c18e4157921214dc241827d019e15ec43d819d05d2055a024c5370bb9011e05183270a72092c07380470c2e0124220841909c20e8c32e828d10cd012630b887b100e249c27a80488183033c5f640498bea030430b8923124e012416c86bf1cf912e626b8440895f11541bc80e0893f009429c853708ce038407e85790afa18642e7819e856708cc33a87090b4e1c7213ec01d064e14e429b861f04fa04b41d483cd0efe0694257427d803a008429c85370c3e09f422b810684fb007401083270a7214dc30f861b08ae04b407884411236201c43d8909019e09f20ddc1e50376091a0b3c5370006127c15980cb02ce19d2257c5e708061642162c539058a14cc32f44a789b60932252c1230109127e29286a085672f5c1598bd0890b0c9c1d488d50efe0f340d285290bce100c37a447b8a6e076c0eb819f034606fc49b893a811700ac045802508f6236c62f447b942e0a440ae8c46887b284c0a0c20b02810f5e4ff815c856719ac1d5872907ae1dfa045cc510056022c29b8c3b17b211ec623829118be150c1598c5917da0d8c010832d047610f223dc32702c22fb423d854f18b209e41b1849b141511ee0108a170a6e02ac1058207136a2584123443d8e421ca41ebc1a508790ace22589b307ae11ec159443d8ad610f2241cbe705222faa23dc3630e7d11be393874d030f0cbc0c3841488db07744ac445d8d0a186a228c173034a10f63bd823288631d1c3a78e25085715ac502408b8116302c6068bcb0856150c2128c1088570c9c46d854e884b165476e867e8117022c50381890e5a057220dc1c100ad05761f183a714420e82045cc0d181205845f0815d182a082c045415d82ba30221fcc68500d10fde13a86e9034e1b3c16b897e87e730cc1488c3887db23f404043d98892191a1ebc2cb0c8e112c61943b3896a0c621d2c02306f211741ad43a389ae137c18c402b80560a6a1bdc0a1101a00fe14b843c805700fc19385390a6e0e34015842d18760f8c0d888d1074e0e842a78a1707260d5427b837b01f50e4e29b839286f7288418e800508aa0e1207dc16518a100ae01f8c1300560c9c61080fb08860e8c61d83270a6e0f8c0d883a707422a6c1aa854f07520de42ba837b065e17542e88723040213ec70c818d01c61b244e443a3871a14dc50d8c3d07c606c446883a706aa153c1c9c3790aea0c7416ac4fb0ba103ee61080fb18760f8c0d883a70742317c25e83a918ce164c4ae40fb864e0e4c16a8c35141e0f8c0d883a70742153c1d48a2101f60cbc0118aff0e462fa40d38e190ee90b5616a8c3a872730f462982d587c60e9c1d0849b07520a9e31f8410807f304c015853905aa10b46108165007e31946288c47054e0e8c1c942a78b2a317c2a182a6807f0594216853918ca314401f83a38886113c1c2826f81762fb201fcc51072609bc2a18c5903520d8c128803e84df314429c8c5f0b26319c25e83a706d6028c13743938a6e38a423c82750a2639cc3528347068a0f4c1b28b0305fa1a2c5f6438d87ba0ee41d0438381ea00da177c68705420bba1b7ce730e9a0d261a382f987a61a5a16acc2105f20b54632432986c60cb478187408567) (ReplayFast.packedGroup 6 0x1a40f482070a96151c0d8822304020a5c46c854d0582164c16242c780060f0c18c84dd01090b1600181ef03d200146d58de11cd2079412882471bbe03fc0e189f305920f944e142c1890636aa03bca77067e12cc4298549077e0f4c18c82d9058201dc05782c51b42126c72c8449088611b42a482fd0b26018c69882c71a5d0b1625983bf10a60c6424d83d3058a000c2188485082a39cc20f44b98dc61b9470c8707102e27b411a44b380d2352c031845d867e0b62162c4b30a92333c259885314ee15241df82c100ee02bc1e9831909363964224844308da0bf42c982c519363274163c45d023d0b162c983bf058202bc429840f000602742a4854500d2081c1628ca519a20b1c66944b380d232b2163ceaf0a6e0b1c34283d30ba60804106881705921bec37844af80c63392253c1a90dce1bc424fc17105ae205a242c7090dce2812241c00308f709d44bf856b034a1a3411a446d8006232c7238e1b083f10b420f421f847e087a232c99d0545117e0d48464840f14dc002820704160fb60d18283033d0be62258e730e9a0be415e43b98d861c12162ccad0a8a3332034c069032e0f4c217831507da098e2a38d7503f3018c62c406997b201a41d083b907860e9c1f6854b0a8e103c21e84fb0982196441f4069881e07e41b183d3068602f470d88cb07a60fb42a5826309360e7c72c89f500ee110c2248ccf19a2164c0348cd284c7152c667859308da334a0fcc3ed0a8e117a034c0030d0a047c034825d04c60e7c25a81f90102021405782c51d7511d606680bc88db07bc03485cf03ad0fb619f82d908d60fb4236833f08c60b62236c319093610c44fe43ed867e0b641f6846b80c634b2232c24f031d0fb61d48463085e0fb2231c0631915036e1b1842f01b5117e0318c8688bb098c16443498e661d3c1a4444188be046221ec537133510ce2258e5704bd10ae374856b1401107e450833688370da40d6894a87e710bc21889fd09360c641d483ed865e1ca41ebc6e908550f363a48e3d1d2a046e08d80d885b300ac16c8077077e30b203bc00307420b0420080b7044e0c2c03b42f7874e0f4c3d7424d849a2faa178ce2912b638943838a048583000c03dc08100fe0b0403d42d998760b6417b8549077e0bf46288853077e0c6427c800305e10bf60018a2b03d10bde0158c2c85e312c420e81b1063a0ba61bf8a1085b3000c2078c13014600ac16c8bcd10a615241df83d3013a2f5c18c849b09f20ba419b83a3087e124426084870232396c5ed42e989f20efc4ff800306fe0c7446684b5010a0ba45ee42d9881e00ac0018c13014630b44298549077e027418c849b09f2285c62f82d9085a28441bf831d119a12d40428c6705d307742c9817a85b310c420a427d86ca10bc13e405586ca0d0a028c05500a100de07b8369015214bc01b42c78a6e1a144cc89f2857b112c1a34117822e032a159c44b13f226ca148c44b06c6022e12f808b0e560ea437e4197885e065a13fc42f06c609f61968f0304bf112c1a2424d8b262fba082cc1f0b26308a03dcebb00f6041203bcebb00ee041626e831880ab0414084849700a9086628b852108e101f603e808109ce3aea108c4f90f3d083e234835a826b04d418e83db074108261d383a109ee1364260420387c204d20f9c07d0d3602120f4c16902da01f20ddc2bd12e104b609d8342824b08cc33a870503ba386438781d6822b14e429b845c809338ec209402b848a00aa016c219010900ae015802d11b60122045c3190742126c1e984171caa0d02024c049142e0502024c08b18260c9c2a780a3009207a450b80fb085a14e41a6838509ee0c9c0dd85210a4613740968475024a0bf408a41bb89ee130c0f28ebb03760004010801d08ea14a41e68226837713dc29d85370016003409288d9022a06ec29480ab08e9049629b81dd03e6083c33a411583ae21c410180b68093028c07d842d0a7207a41a68385022a12cc0968048822b10b429c80fb03d20e14051834d01f611ac27b8a17064e2ffc48384c303ca3aec092800104120774339811b022a207a092c537024a06ec0f988d883d303ec50b842d064e14e400180bb014608440f485170a4211d41b584b309ba1364146869d010907a60028003041207a40f983010499084650b821080930a340244211800a0494103420983b208444a283cd010907ce29b81dd03e607a433a8247049608240d1421183b22514042840700f9081e002853712f2082c0b181a303b60b6c123408b942e081c045413587720842045cc13064e153c051813501f610b429c834d097a129c258838509ee05942b28a1704be30ec0458021003a11d45818489091612341b28805122e246413f843301ee2fb212fc457071a0c7209aca1702690936002853703ba07cc33a8247041f092c3ca41b187720e8420083ec82d723ec040404990ce092c0244135800a022e105847a805b00ac46d802c80b714e429b808a805b00b4015805b052210f202dc02d0362016a045c455137e0e1202dc02d011600ac19385390a9e12bc02d80bb08d204d202dc02b011600b4193854f095e127c012853b0a7214dc60980a307ae081c0b5852702d2286c509805b1406110412982b31071081e012815c837f0e9c50a890082cf00740d04157921621e40688802822313f40aa40c18c46253c30c402d8056))))) (q (q (q (ReplayFast.packedGroup 6 0xba2c7c005144e057464844e589ca0f420f4c98b03de07a22bac58f0aea35ba2d1c2510995163e2c785750b320014193815d02d229a22cdc3ad065d163e2ba857881cb03942ee457980ce018c62045758ab600240b6856d8ada00142a08421129115b60b680090ada15d42c985950a8217c46b445758ada05b400480051aca0eac2ba84210a8115d64f1835a8adb15a42b680bb00ce34222b6c16d001215042f880671c0a094c1608e068ad305b400489d08acf0a743f2456599ce093c69f445f98e202ec65a416d82da01a422f8d588a63365c2a38dee88bf05b422f4117890a10c42928116840f019c6c9416d840e322c29885b302d914c610385651af605b421285308acb14e429b80090fee34b2298c207000a295c0ae8d6482db081c0b68532894b018c5ec426f800602840fb8297046a1c24292872701961294197420780ce081c65f80050b35081e13782070a6e14c41eb8539001215943fb85a68acb018c62f4317989e02ec5f5426f82da018c1378c50840f0c5c103816d0ada14dc00284bf87c60e9c1ac835d0742126c1af84430752105c727832a862f32fc103c2070b320c9c0b482070b5a0c5c2b2859900c61782103c317040e12fc6da4207862e16640b685670ad214c41eb8d8514ce081a2b4c5990b1d159e2cc80bb19f228e41034317864e166418b85e70aca018c2b38df90b6615d22b3cc0b0b963102298c42f0a6115960b680bb000a342451f815c82db168c0b6845e844b018c61d416d82da0b642b380670ad105b6112816d05b21594032806717e1089611285698aca0b64002856914920574692456985b2159400280631816281c0ae45658aca15e416c85688af315e40b6829980ca0a622bcc2250acb152c193856502d235922b2c54b064e0c5e0b48514844b165413d416d82da089418b854b1b7d0c5e112816d062e080c6da431782da01a46d7422582da0b6468f8063180905b611283170af2152c2b28c450a8e0c9c0b64579844a0b64609856585b2018c2b34317844a01a418b854b1be50c5e16c80691b2d089625f85fb0b320c9c11282d90aca169c2bc4225862e08922fdc4bf0b320b640348a65040d17e653481408bef0da44b442d98b460b6403180670bce311a16cc06700c6017c0b7806918660b645b245eb98be150c62c45e7800a178e4ee815c894b0ea4252445f80c6117a2f0cc1d141e081a2d1c50f00d200142d18d648b6716cc24245df80562daa157c7270e9a0aba2e7ca310281172e2d984a68b8b191c3938730893f06a424f45bf85ae05c22dbc05d16f104e609c8dec84070c9c2cc8168826b080c25d84b502690e76255839c807f00fc0eb45318a6e149e00285b084070e9c101831882db00141f1815d0a6224cc4dc4169800a0f8c0ae83a10a4e14c40b4816d07d60f422d8c74f0e5216c22d9c42f0a6e0014393874d0b631cd419645ad87c6065a112c003040e1d7411245a1874e16841d045ab823a105a18bc537000a081c1f183170bd627aa2d3c0631825117e0348c3a827306a4127845f0dd61bbc712870702e204e411b45a39ab2295c0ae45a1873e243c3c880fc8b3728c40ae40f18a7203c215ec44b0579163e55382071b65162669380bb19a90e5e0338d9a857b11e4739874d057a0e5c20b458580ce372a2c0cc6d01763282138c271198515fe28a8d648af7351405d8cd882a70ee411b40f18222054c0788664840f081c11245799a5a151c6ba45759b36151c6fe45739abe02ec66e456d998e02ec63c456980ce159e6bd854b1a5914ce6b780bb19c914b66b680bb19c5143664280bb18d101a6286806700d1147e02f8bb080d31434034851580c6311a289c753084d144631281148a1b1434287c06517fd14360348d648a17164c66045098e4e1c4a27ac05f173113ce352856b13dd120e5ba80bb16e10b1e16384a680d301a402f8482845b0f4c11644f188be06a437584ef9c4a0bf2276cbb900ba3142275cd750a8635ea236c05f08d901a603484e79726138e0318b6a89c334042a68cf089ab325c2a68caa89a731fc2a68c808987130c0b044d184be39544d944cf875a257209bc1370572255a25fc537000a12fa112c537000a089217cc2f9099b093c265c6f10e1227ba263c05d182513162178cce898710bc5bc44bf8416075c0bc819e8967389c11a4117822e27f2257cccd07e63752241c069172611b602e8bfe88c72de402e8bd8844b082c4bc81d7033e08940ff42c786c639cc39382c688bb113c12989048463093c11841e380c6352a03bc7d905f901a6034807703c507460e8817e80ef11740f7883f03ae080414b80bb00ee2fb47648c2088bb07bc41f81d704020a5c03b80bb095e11b20f1c45d00d101de05d85390a6e0014103820b00ee0c1418981a303c609aa22ec4b303ba117425f846d0176118c241867708d512fe05d8207097e29bc5188719147d12fe29c820700ee078c56f44b38176000c0f4820703ae080419f82d903b211b414b84af9cd2120e12784ae88db018c69e406980d235bc0318c50888318b4220441f849e1c3217ec23b02e50bde1d488bf06850b1e1a188c10e250b16127812584760492160c59311d906c646f84bd07520bda03bc207041625e4182881280d301dc034800303de20fc1638945010a230c53b8077107e07bc16389450006075c1f5822103e6) (q (ReplayFast.packedGroup 6 0x1ac4f8814e843b12041d88197010605b4207821d0b26000c24e847503d22ff402e8b90893b2fc4695805d02462e1a240c3f3076110c61d8808302d205b42188d51043a0fcc2c9846e886305a4217816d095209e44fe843108dd08ce243861e81eb10bc4d9874f0ad61d2470c8e951c36112c0b680050006093c1a28191031e035c11982b306be0d9404a81a501ea08e411d8057030a2be213cc4a904f1111e0b4816d0006365c0f484299756017461d43b18106322a13cc92d0cd5020e1d8808302da000c02f806316de07a460b4123824609e21d8c4a30992020c256874f0e5213a41d8842f19a50ec62098067065e10541968447088a2ae455e8cc1093a0d8411d84290902017c09086730b3e0ec2274c083095a1ca43a7818719a512b62b584ac8993020c71482750e0e12b63748a0519a5128e041816902da128c6cc8aa300be262c5d644a3810605a40b8ccbb02d208ec215874f0e5228240c38de4824713e409181708107020c0b684a30b26018c02f85350a1d020e04184a4894712b4251842f1c8d128e0b68c991462017c4c58b7882e307dc0b8449f8aae169a23bc2db05450b561cf82d5098111d62d281f10bf911be5278d570b4a348a229c5590081109e27d82898bca1b6a109c05d16f905a620780728247136c260410f80be018c5b640f99c32389424f40c7821e031a016c279078a07f401680f881531e2c209407388ea048c054828900e605a4109812584a204921f7c1dd007f00fc0ec43918bca162a109cd7100ce0e42054c0a900e6084c3028589062f018c60642138a5a018c18b41698ab6048c0b480731b7a00142ee820b0496084c0eb416982da02a403981690bf205b4054807302d202a4039814107962b021c8c005158e05746fd4171878a1702091c475024505a653e8dbb0b4a361a091c0730a1a03960318bd280e711d42ba842f01ca0a24002800302d208ec1f782510ec219dc43387090ad6077429287270e9a11bc297817101960cbc4fe85550352048c03983a9072202145d743ef847610bc19f842708561d3c39489fd0826061c197832d093a128c255847707de114c5588ab50a25109e11d842f08561d3c39489fd08260cbc196847709d213241f7842682d3156c2ba80e502d20a242958251000a14bc352856b04ef09dc715452b9a5e018c60a41718a5638ac14b81d903b6077410081711ce21d92295c7050e06386471285bf0ec90eae226852b0e9a16aa166ce37075609d2072c5b101ca156c16640e581ca05a46c445b181ca32921cec42b0b610c160fb83c50b7903962e7816905120c142b185fb01ca0e7430440e58ac610bc00280e48c13299c0a043058ac617ec69641698ab618240b68327008200140ae83e302d20c1418683a703e2076432d82a28c1718fc4fe4609815218243028e008c1302a4032860500ce2ff2072c4ab13fa1d1c70f832d06be03941ad460781ee035a302c16d035d109e229875314ba296c21345fd860a0c344f04451847611420d7c003035d0f2e0f88958862707dc1e541af8b4a07c41868313035d17ee00285fa8af3136c2dc45359826285c2d2450f9b422b544c58bc08557143c6b2428988ea14d415588e105120f8c2bc4535851235ba155cd0f05130aac2af816d001215042f685fd017a2384144808307c614d2144c0050512334a2fec55f055600141448c8a8bf708ec228852e810708ec2178082855702a41558e0d02da2b0c2d28d9e8557157c05e82ab06be23840b680090a8217b41f180a90bf617f43028607085e020c11c805f00ce2ec407c8d9a8c0f05b464c8a310b4918160b68ae30b4a36922fec0a90bf605b430286070bfa349452985a48c0f05b463f8a230b4918160b68d3114c216922fdc4c50bf6019c70045fb9ac635fc2fd8c888bfb10bc2fdc4a91415169600181f1131d15b602e8b888ad3019c6da45658d4a1ba424f4421831e07744ed421d885e0652054c55b001205b42b6855b0151061e21781868153179c10e857901510b36002828987ae14ba054c5e70ab60a2405d8575015205b4004823b059a20b42b4826d0bf6159433a82330e121c9c0ee80a902de05b400480050a82075c210835d06b609142e3835f121a169419545fb99ae339c66e8ce904a217ea2b4c5690511159612985648bf7165c43342cd851202ec166421d8aea08742b586e9140a02a2144c47505110b362cc816d059a029a144c2890aea00142fd855b0a5d17ee05483d70ae914d60338cbe859b00142ee820b028214d430a8613033e174c166835a8bc3332405d8c7a81cb001407285348b5716ac36f4575894a322a29ac005028227a42ee44518ad61ba400284508a4f2acc4c58bb284072a1c4c58b9e8153156c1014031806214d4054439d87c60e7210ec42f0a4d00c60b6800300610326291851b0806130418d403792660872018c0f7006e00c4064439d885e26ea101c39d04060e742ba858f191610940b6800317ee01740f48b8e8b1f018c2b9c067188d14be21785b086d30da40d580a90a5e25a21d5c6a504ed0e761ce838b0ae6163a1cec5730aea32442ca83ab18fe00141ce45cb91ba368a2b9c5e70ae517162e284788ae715d42128d9a851315cc0328bf8843b26243e181b50fc206840c2821d05c60a2412345b3836e25422d6c873031d169e39d81b7030a26b40c1402f8512) (ReplayFast.packedGroup 6 0x59c01b8d2c82d3125c0e6416782ce093c0d38169046e0a5c0ed81d904020774385818a82cf059c0e08daf003e2cda0e0c167006e07040f4801f163d07e61bc80e283d3365c0e0c1670382007c01b8b2a8383093c01f81dd0cee32e20b3c031007b0c8c0054037824600dc01e836304fe10cc255815380c62f42091c037052200f601e81f88243082c49c411d87ca0e9a08dc3ff0ba5045e1028246806f163c01b822500c600942b18323038103d61f18766816307bc4ac4037809200dc07a824f016200fc031805f182a02fe0f78b6c816303d4127803d007e018c0ee8c5b015706a43ed4037809202fc01b824f007a103c08b803f01620f8c05585b50741045e2af824f06463a3401f806300be304c0f881ef16de0b045b440bf9b5e093c01b803f00c6017c60481ef16c902c629b83e30d0a0e844f985d9080a16a41114037816200da055c537015502c60b7811681570f8c1d383a109b20b5426084050d1210f201bc0370bda114a053c3e31d9900de207804900be00dc0318b6b18ce086c09187c0806f159c01b408b802607a201ec03d014e02fc055403d8b1e0c8c04580a7089602c406e89a1007902c6191808b016226dc08bc06300be177a058c08b014e112c058824b02ce00f60318b0318ce0d94137803c8163018c0588c668117022c0538083017e045c6c5854700be080a08bc08b014e019c04180bf1b6e112c1a486e90ad6281465340838896093c0418121023a054a045c0a7022e022c0338b4704fa32fa045c0a70236045c2258b3706ca022a137c7490e8e386c70f834104cf2304195411b8896093c1a4853f0ad6046c11b41178b1e029c133805f014e154c13780631826045c5b5426f82de0c8c225826f1d1a018c2ef426f80c63084633824f0161099e006805f098508ae2a3849e814f029c112855700c6009419081c18062002c02f840f16d6004c60980fb01460e720b3c5570382059a10ace95081905a60d387050e063864712818b05ae1b3a08bc54703d1029e05380ab00c6308407ac3ab0de21c2436489ed0ed502ae0318c64814f019c05380ab0a29036e0e2800f030902ae05582248197032c13340ab8156116c316811881970a0c2c840ab80c6285c09a8056814f00dc05385150aa608941f180ab121e03f4012857d0886068412580b0814f14542a9822507c6032c0538025121e03f430a86110342160c76840cb87c602ae207829d074208241d4804906aa093c1af82370fc61c2202bc05f16d501260318c20806f018c6334031822e03d408b842f006e015c0188049015635841948d66806f045c0b680ab009200c402b842f01ea15440028d670892104c3a780371a6e11442d98d24806f1124209874f0ad6000c01b876104763492018c169015600c40b680cb0b3211ba065c1690156320c02480cb1aa100c60b480ab190601246a8803102da002446e8d5b01b6282469a855d08a1036e11d87610ad62822065c4251aad012608b803102da02ac115826f0092065c1e9842f042a00244db800501b6166406540db835e35f2024c26f0456045c01880ab02da000c06d81e9009234fc2248641171206bc1d68d3a81b7045c018826f01b6000c0b6822b085e00dc0558279009215446bb4279800605b40f480091d1a2e5402e8c0084df08ac0b78446845f17942c3422b815634b41f98116840f39cc17b41178156322a016c0030059043e3a78729030d02ae20784a5085e02f408b8207021e017c033803102d205b40048005000626dc055852704560ca40f48bae845707a45d3420780060014004816d0062129420780bd022e043c05589b7032e0f4c217805f040e07a4115832900c62d9a115c42f062a2ef2087c03102da002446e84a502da081c217811700be000c0f4810f006e08760318b60821f000c0b6811703d2043a055c49f036e02ac1868e4a840f045c0b4816d000607a402f806316c9045e08b8397040e1294217819707a60854018811702da00242e5420782d208741038117894a10bc11d8116843b12940b483f300c6302201bc449006d05c61d386550ba105860908416829f112412880ff89e60d22065c20b0aba1cec11581db0cae150205fc44b04a6020c090811d07721daa041c44b079a105a035cd97153a262c5d54057806205b4024c00911b900de02484130e921d3c70c856b01961d82018c169010601ac6ae8c8d085e058401b8d69032e0f4c18a8030806f10bc01b403182d2020c03580311aba05b40a78d31191a10bc002800307a60c1c1af8365017e35e459781c500ae06144c180ff048502fe00280031a2a2c740e28057017e15442c64161810601ac646842f032a11e41578d68829f020c0358c8d01ea0fcc6b440f5885e0b2c01bc39b072a182a018c031076210bc4d9874f0e9613441eb836301ea0acc035816d000a000c7148161073236746dc8dff1576127a018c06b02d200dc6cc8cbb085e053c6d8855d0061053e551816d0b4a262c2668df5175a1c9c2cd403782d201ac0b84031954605b40028003006e127c5a180311be1032e11c822f0b59012622480491c5501ae10e806b076210bc041816d0196164c13c8d2514a6262c2678b8e8197092469284751ac501ae1d8823b043a10c4217808308561d3c394827513fa104c197832d1412164c250864b088a0d846b1823504de1c2429280cb0ce6))) (q (ReplayFast.packedGroup 6 0x37140b680050bc6372a259c23b09660bf2267c16d1a95127e4a28523016d0b3612882cc893b00c4296431186220c240ff84c903b111c625882ce88a313744a240d781ae1b2c0c8404b89b6012a1efc3e307bd090e2ac84ce84670a0412141ed83da08ca110c013044105c629e81708593058c164414d81760532143c4bb08a100b6191802c834314ec0d041bd8be20a1a004c00903790e4e2a48e3e84ff007c13f422f8aa208ba07fc01501fd0b6e14182da867702ec19d40d3891e034a1bbc37707250fb623882ae833f15740028203041625640cf83ed05b6076a16fc4fd05be05620d6c49d035a127a292c4d909ee0b3a04bc6330f921f1404b87c68293157c2338354828b104c1da83bb029205141d34261822e076a12dc26104b6091a1cbc4bd06350bee1de8549072e123c19e420780b20a2c3ad406d86c60bec1038478805b004c036802d0f7a26c20a3c54b0142051c40644ff8a3613fa28ac321004a01cc0054513864a274a0d6c1a7035a328a287cc791a0210bc687446f835a11ba286c15901d913fe1f2899a89e72cc46c781ab1b05023e156808e893b2c3c24e8b0889d3301c0d38afa88e3146c294847087b70ed4167435787b60d5a02dc53900b501fe03f8a2901010f7e2ad835501a60e82196c363065a1aba0d0c0690015060e1f383de8153113405486de805f14f429c81a1030a067c0178182878b00dc59142ff8ac206cc12d819c844307bc0eb81e500fa08840f980b70a463aea0fec54b078a07f44d8813d0b7909ae2f883250edd090e13582ff04850856129821488af0e141aec35d143a13e426b89bf059d08ce0f3899d048d055e190815683371244119403b821600ec3b541998bde0d341c284b108ae0b3a017c199033600ba268c2510e19133e34289f3133617a43af44cd822e075a096c367025a19f223bc47706c61d4223bc6a71aa90ff62ea82eb01710cb622187710659099e739872704ce0d0a1f4c59316910cee23483e880b7016c19d43e98a720cec011805a850f12f41a6412f89f20014000812f066e0cf41fe853907d20e14258804c800f001c08c8491050d0ad615a847683930a3c0e444c985460b740eb42eb85d60afa262c23b1a59130e0d3807784a201da24ccc8319b6348c6aa84f11a69037e19e80df066910ae2ad883a85b70b6c21542bb8576091a171c2b705a30a8412340d585460b7440640d389be100c16740d189320a4c16840cf81a6033c3ff80d50ff9033e06780d11179034e43687ef01a621a2025c04b0c9e01c2017c2e3005d12fe4778549144a0c741cb44ad874212ae18e831889530efc20943918aa2150c1c844a58ab60fd2251c49509430ff4167449f991e06ac64a449d83522c2a24bc24f04a231ea1efc3df059d05560aa815889031a046cf44759bb21314706446f84763332107c023041d06f60348540829b15541fa8469029a084206cc1910d9603620dcc1b9037a091a229cb3307f708ec589412389fe0ce41fd812284230e14108833a88a30e3425a82ce805f2774017411793ba045a091c9dd02450ac64ee82b08523277414841bf93ba06fa157c9dd055d05764ee815c83f327740fc422b93ba08aa0a0c9dd0281111e4ee85a0826b277409a42d393ba0b4a1c9c9dd07250b264ee82c8888b2774392443d93ba269a094c9dd025110ce4ee89a48863277449f442b93ba24ea0a4c9dd0291051e4ee8146828b27740a2442593ba25ea0a1c9dd0285104e4ee879c829b27740a640e393ba038a026c9dd00990c764ee88ce859f277418e424793ba091a02dc9dd0a6e0d7427c8a1d070a016c167433193ba0d5c1d083a706620abc1aa434b93ba0d5c1a5841286af0ed41d0434b855e0e9a05ac0b5029623e213fc9dd017600441ba846906ae0d6c29b853d06963aa409388d507f610dc13f44138aaa38d2206c55f0c310d2e29b834b06710ffe1f188ee8083158402042e5801e0b92037c06f0b750f3620a8343085a1bda1dcc5c70b790ec62a68540868307c41a043ad849e00fa1d5c44b06910e96379818e873b000475443998c8a1c121cbc3bd009d0d8645d823483a7172432e40f5804a03d206dc54701b5068e0ce81a3003a074a172c5471119055617280ef02a90d062a581828653099401081a0862b1c340d586b10bed055e2aa8540808f011c0ab430f834e1aec0b94117841a045a186c01712dd0ac61d182b085ef15642ea409985ee02620aec02302b90856226821501b10c1e652842f1b790bde26084d907410b5e2ec85d70aa23aba16ac30b1d750b060f7817e856701fc2008226845f150c11740c38a8617942de85b90586030a143c11911ba047c1438545061d0ac624381be855f135c24384f706390a4650a8ec7074d09fe27c831c82473aa419c8487130903fe1df833880d701ac1488123049e0c9c01f84cb03de1c9c3a6818704fe09f2035c2f900d60c9c07f827f8ab60f8c127803f09960e9c1d081f103de1d3424d84d9082e0f44221840306a909f65e7805d16e501ae07f816f0a6230ec0b7805d00d5059e0c38cb681ff093c091844b01fd048e0b381231ab2156c00084be82cf062417c8166835f152c0d740c987fa03220a6c023029909e6191882c84df0c8c74640c58622031210dc3251059080e2ae85dc814b150c05241e98aaa0e920e6c555056107061e2894682cf) (q (ReplayFast.packedGroup 6 0xf8c2ad878d074e12dc20c83de81af12dc23840d387c6156c1aa8455074e14941d040c787c61294680409780660574687403387c6156c04b87c102e2031c09883bd184e2e846e7803301fa029c1aa8da9003e0d7c59d809b0356093c1d24033812e04c41f183b7006614941d34033812e031c09883bd184e0f8c3e08ba102e2373c244845b01ea1d9c6e88da9003e095459d870d013606ac378851d006603dc65440c7811a0f8c2ad80d306b2029c244846708c202cc18d84b1018e0b3a059c3c10165034e06983ff07c605c406685e70ab6009400f83a7074212dc2588111076e0664167845502d209b4094812b048a011c06783fb09e5034e1f1855b0f1a0e9c1d083a3096e02ce1db82ce812f025c1f180b30741031e20483fc816702342f383e30ab602cc1aa8403074e12dc0fc80d30332027e04f899a816702341f1855b08ce118422a83a70a4a10141fe409787c6025c1d3409f85d60afc2ea83030ebd025e09884d9011a156c26084fb09fe0d2c21f408d8bce0f8c16983a1012e0234059809f0f820ef45d0805d184d02ce04685e30bce0b4c0118d0f011a025c1f185e30bce0b4c00f80b315fe2d2402e87c115dd02ce2f185e7011a025c2ad83e305a60e8404f87c102e2031c059826f0b5227ca063c0e5190902ce06b80a9062a314a054c05d1771027e6b6809380c6313a046c0970ab60f8c2f183a7096a12ec01185e705a60e8421582cf02d2126c0888331003e009404f824303c610bc046813d01262c045fe8c1f18c203dc22680c70151024e217809301ee018c59440938ff2024c40a408d8486078c21785e3003e179c04f83e305a6008c2ad83a7096a12ec1d0842b059e05a40888331004a1f040b880b3042a023407b836980c60174574408d8ff2205404687ca842b10bc02b8bfb15ee0da45f941e387c60e8410a83bd03c630b210ac09f012e0f8c2f183a7096a12ec01185e705a60e8421582cf093604f42088ddb185608546a4441187c6025c429834f89ce017402f8bfc84870f8c04b824317ae2f243e0805f16b5090e1f1809700c632243e085b6813f0f8c2f18023012e027c5f58bdf0f82017c5ae409f87c6178c011809700c6338c3e08212812f156c1f185e3074e12d425d80230bce0b4c1d0842b059e007c0128599013e04f404b844306aa07e40a18243069e11340cb8be300c633621a7c2a7069e018c6138c1d15fe0c5618a8c4c869f34e45928d6b1a8a0c5612a8314812f0f8c2f183a1074e12d425d80230bce0b4c21582cf0b3204f404b824384863192063c4110e8e1b04063424380c6360209ec55b04861a1422d862d1d45025e04f83e30bc6179c1698023012e04f40cb82a799be018c5f4413d812e178c01185e705a6343c04b859907c6178c1d384bb0046179c16983a10856126c012855b082e1d243c4813d0696266c33d8cfd04a2180209ec02319b2018c3664097813e156c1f185e3074e12d425d80230bce0b4c1d0842b059e05a41d48111054e065c00f80d7012e2bfc0318b2481af00946de409781ee156c12a860701ae1b1c1008e1f0baa0cbc09e809701f50a9e04f83e30bc60e9c2f382d30936007c01282a7069636ac1a7843f9a8a10ee0318c26869f095420b87491d2a181c59f42a78b320f8c2f180230bce0b4c1d083a7097610ac24d855b133619ec15384170e921e241298600854f178c012855b07c60e9c2cc80230bce0b4c1d084bb0856266c33d85f5015a076c1008dbd04aa10ec364409f8b320f8c1d384bb0742156c153809f06aa050c656409f87c6178c1d384b50976008c2f382d3074210ac167849b066200942ad8443069e116c04f834b193e31bc6548bcd190232bc20b813f04aa1b1204fc3231336195404f854088771d54300409f887605bc04f84d300c62f3221dc54f17b2214c2db42a78b320f8c2f183a70976008c2f382d3074210ac1d4849b0ab60c8c21d843f06aa110c64580e5054e018c07d443f82de0c9c2ad81f9133619542a7854088770c9c1f185e3074e12d41d085990046179c16984bb08560f44167801f004a10fc1a7849502320c9c21d443f87c6179c2f183a100460b4c1d384bb0856166419384b507a2156c1aa801f059e116c012843b844231ac4e38c9b1926323c24080a88857156c2948405080627cc239835487f711bc1fd439d835615ba198c55b07c61e341698331074610ea117c0010bc505c61f1854311ae0a242f28373045e0bac0b8842a845f0f8c14483730a860c8c1d383a11d0207e4301822e86e70f8c27d83a686970f8c1b9854506960e7436a434b87c60d2a1f8c62f038e029217dc3bd05f6289419e83f1087d149e12f86b5136504ee09d86a889fb091c08b88c889d701945b544dd88920d22176c6e70de20bb2203c4eb00c617aa16ec00d00790aee16e82ba85ef101c292407980f21cda0dcc2f7015902ce20380b281b3150c469409583721ec2048c09101b20254482409181221ccc049834681231a940488190862f0c5c693444580d2111226dca1506320f0416744ab877e12ac429441d86be22b216cc0691ca20efc20e831884ef094413b416d82da1544694416d8aa2018c607406985b205b42a680691b2e0b640b6854d1a5a019c26d435b86e211541ad44db800a05b42a685e305b2366a267c3e5059d085609f821482db133c0b6806900ce) (ReplayFast.packedGroup 6 0x45619188dd023e0454245828706320f0c0df40f186460d7446e40838106001c191816101e2018c6038c15181e2f84018836305ba099c57c8777099606ac12585710a222372078c00702c20c8c0318c0701e23052098c00709e902b61df80ad05b904461df8015064604441ab813102e20c2c05b815a826304d42228131067105b600380471b2d05661b2826680ef05b400440078696089400382d300d202ec16c826b00c602bc19182c717aa049446e8c5a800f001c1a5822502b2018c5e98c4d047606a4163807702e6309c3718177031d0566003834b063a10ec003834b0646018c5e9812518a603c60158086815f30a45f184f1179902761808158800f0d2c0f2840f044a06241aa8015077e214c04e8319076612ec10c8245059e0b54057837f01fe0cdc0f081a1090e1244249800705ba00e413680f1052a091c08b82ee86ab0d2c1128355010600c41a683f300c62f1c16e8af485ab089c16a80b686bb0fe42208286821709442d1803f1ce607741ae84bd05a60e9c1e9810b0cee120a1aec67716e909ce0d4827282c3137422482510b4615ac11b874d02c10d662a483bd144a23bc24d83d307990d560318c2c845f0ed426f83bd097a08ba1a9c5010e350d361b2826705d909ae169806904d50d2e02f84e2845b0c8c1164225808e089219cc5290a4200541df8ebb044d040608080ea86630b2449b811e863b00541df88530632151418e8338815b02b40f041778a6e05dc00a84aa837306e42eb432b877a006203bcc5300ee2f4a193c0471bd10b7600d82dc8637156c69142ad940a321a0bdce29055a05ea18bcc8109e215ea156c70713250156156805485770aec4cb413b827619f204ac29f012908b603488dc831f386470d8685031e06341258201023e08b42ec4315802201a418f87f08183119c2f78423070a10dc3cf84fb0181084619285ef1d11033e23385ef084608441c2835d0f3e007c06740f9919603e44ad42a78b2e0a9a091c011003e203c1ba812306b10c1e18f85490a810ba6100847f014a19ec31285fe85970b2c1ca839b125d049e0118469024e02ec22b42a784a20eba148c1a7075d03be074850301dd0a1607781a5070509ce25c82fc84df0c3c37282010e0e0d8212bc5610bde0c941d842558a8e095a121c3ef015508f60f8803e815b0dfc05641198ab21a1408c8491018108d618c8a1509c9014e249848f00a508be2f883d1079e10dc148871a82a305440ec41e388d202ec1b641559c66063a084c529021103ae0aa80ea820f0434083828503c5088e1f38ecc833317bc0cc84b70699086600a807e842b0f742674209853a08d2038c5490726289403885bc83ff16f42dc8071858601c20fcc13d0631016e034805a819f146c06741e3817639b20f0c00300d20ce20d6c4ad0671065e0c5843705d1062e1d0831907ba035a0b8c23d0a6e203a0b4c54d0115057626c84df06d9054616f83a6827b10dc06b4131803e0044338412b8862075c4b0830303fd0446222801500160d4c42940e584320efc00a8853063201341f6833681a7005401e40c9802600f205cc99d057d02b61be82ce814f000c0348ea8813f027c21c839709420ce204fc3bb07b502660d48076809f0f1c1be8011009d023618f86d6808f0574019804707c60e9c1d0840f09360ea40a0808d060e24ba046c033011a01ac023408d808e0f8c019819718f1011e019840f011a179c11783e30ab600f40a083a70132082400f851b09f6011c2ec80b90f82214c100822301ca027c0318c31183230ac2748150813f353c6998b211a9234842c986b281372bec02e8aea812f2dfc02e8be2808f0f8c2ad8047069623bc1d0809f07760f8c2ad83570696050c167835508b60ef404b40478066103c04683e30ab6029c1aa801f01920e9c1d084d909820f440b880ce80670f8c1d380ad01360f8c1d084d90752178c0ae84470066011c193808d0ab6034c28d84f709f60f441aa85d901ca0d7c1008317054e0cac3918e190e4e007c088806304e611e2088cd39164a069c127818a81cb151c04540d387c60e8404684d90066011c26040ad81360f8c1d084d90066011c046855b0982027e27d84fe812f02341f1855b012e101404f409b87c60e841d485e3003e05742238033008e0c9c2ad87c102e20edc06780b3015a116c1aa835f01a633ec5f48b1b170234340d5809b130e2632069c55b07c60e8401983270bc6007c0b883b7019e02cc056845b06aa0d7c3e0804701a6039457f80f580ba2bba072c03307c60e841d485e3088e011c2ad898d0e46386423e80e500ba1c7c39e85db0739039620f8b9a81a72ed402e8c4c819f146427b838906a902b61f183a10646025c2d48e810066011c04685f2812f02341f1855b0baa02e41b982ea808f02342f383e30ab6129407280ad03c212dc08885e3088e0e8404b801f0a5211540b480d303320de4136809f01ea1f04094812b048a033c023806307f6017c5af40f5894a09b400f8129025609140678047098a06b2056c0e507c6129404685e70ab6178c22383a70742007c25b83a9012e14a4069819906be07e4056899b0f82344c19587231c32031c66b8b1509a2339a063c05f00c62d72056c2eb015a076a04bc3e3074e12dc1d0808d0ab6035c071840502920ff2019c3e30066025c063835701a60dc406b83a681cb)))) (q (q (ReplayFast.packedGroup 6 0x164c5aa4035806a02241a1413b85aa05ac113412f86463a12069c00505a5028e22280d280af066c14d819b0276066c02b812100420014097819105a625645ee81dd053a028c339419b80c604bc645405783360a6c0cd8057027704bc5e440578242066c0a1833f0276043403f8056827700840978bc715ea2f4c225895903ba017c09d8b5b063a2f520cdc1ab0242050c19f80630336043403f805d1725066e010812f160e31a4642844b12b2077409d85b7063a321a0bdc0a302f506465e38bd3006e2f320c1cb5106ca375a0b0c5f100120b4a0afc46503b504f600e8120825f08ec097412184162564101812105b6076a097c20b12b2077445d867280ff00541df8853088a034c0af8319025e04f4200807e82bf0c8c1df8853088a057c069831902c213e40fd41578042340a0a6c05d00c62e320a1c141024f30ec0318d58812b1574105809503b504661b1836516890446010803c821b0b4c16c804c820f13d42638b8681e30d8c07840fd86ca03c64658e1b068a1dcc40040eb80420994142813481cb0ef446f40e1800605ca06fc0b30315013e1de85490022013c0fc833c81b30e8c06f40cf86ca099c23c401f803e0aaa066c42f0491007e00f831501e1007e2c2801f0642008c03980e4812b0a841058094817f1f74034808a815f235c1758288815b342c2c98d06813b164c6e4408780c63592041c0e101fa0f840a1405b809a258a011c0470046012e6238047035500fe11d820880571c1c714402380ce00ac0328bdf00460cec04581488057008c01f802b0362008c032805b04f500fe0d880230096008c0d88065010600fa02dc38b051a012e127823c807f09d4030824f015602fc01f402b8be20c8412a8118804f16542cb8ddc8047008c08881b08047156c02585ef024e009c01181b10a260c1c032802b015e301a015c02b0291012e0138065182606c462c81a90362319c1538c64804f009c0ab8022804f008c01383f503d202ec2348543064217940c1815d01b2030c2dc82c30096078a013c023004e06c468d825100b6165c68e405b84ea232c1d786a50f1206941748190804f06c40118065004e165c6334027849e09d403086a50ad60dec13b8b6c8047009c1c58321004617bc0564023804e016c0d8838b00ca0a345f684690046083c111835f013a11e439380cd010e304431a8c06819b318431a8c2e810f232c70c80870ef1027601180bb08d209fc1ad80eb020e027408640c18b2a165c68c4027836206241c58321018217bc0a68026818306c40608251037d032e2ca85971c25030602d806507160a3460981b1052203042348bec81830734581405b8642033c2f7838b00b602b673f80690181016e06785ef036203340c48321004f39fc23381cd0bde01a402d8423070a135c0568027030618b40cd840d05ce170c06540ad80d2108c2f78467070a135c05640cf8362033c0dfc06518c9033e1c58065051a0b32060c0c1019d06c60a0818e82330c8423385ef11ba046403483848357018c15541a18b2e37020c7c065184105de2ca8dbe813f10dc04f41198bda0462038c3bd00e105ce2a482fa82db12746a4416180020aca0abc5530421052603084ea805b00b40fe413f80d20bd209ac561065104c60b7806a824b175417585d08247069c08fc23b04de0bf2088c00700ce0aaa035c00700d60aaa085c201123903c62ad812281cb10d401940ad86ee0522055c6a50ad609da053c13f08b9021e0d48c588107165462f40778a920cd2035c063000e15ca019c0670a3d001e0358007010612f4043803305a60c641df80a7010612f40438319077e0b4c003816d00ee018c60340a79a4601dc69040878262020c003808700d2013413c8d2100ee0c6a026c5f1097a013203bc5f1036201da043c2d3010701ac6cf8007814e020c1698069000e237c1df806b064602ac6408317024a351c0438d4c815701ac053803301560b4c0348279000e12f446f83a707a60ea43d780ad026a04942ac8d76815b09ac05340ab814e0b4c034800701760c8c0c48c83093204940438d5a814f01ac0038d6e8107020c003806b1ade12f42f880ab014e2fd2055c007010601ac6b7805d0be212f45c580a785a601361d38319045e0eec053804d06d5020e003806b010635bc169822d015601746008125179102ae0858b948107001c0358083097a17c416983a7063201a41d48d5902ae09e41a8836b085a0cbc39485651ae9020e0198d5280d701ac0418d2c80d7020c055806b01e202b442983bf0632126c1e98e5b081e0cfc07283bf0632126c42983d3066224ac67340ad815601ac1df831909760ecc0568015071a089c0f28eba81e304446ac406b810602ac08f817300d607940b1814f1a9a045412589370592091c221825d01223362035c06b19ca00c419f82dd01e211dc13386e70e120b1c15640f180620b741a680f102c105ce5fa8031069a2bdc03582dd17d9047e023811e8157020c0558d2c82e3069c3ed4161829e2cb20adc23b04e504d61638c86823f047c6a140ab8156020c5c940ab82b6020c0a7813500ba30042f686b717f61594399874f06920d642218bfd03be073c055413580ba04d45fa415b8106011c6ac413587e62f2208fc3f31905020e041816d000e04c41df885306320f4c24d8e5b1cb2110c03183311829020e0b680830261) (q (ReplayFast.packedGroup 6 0x2bd4022c039008a011c57e800f0322050c24283f3022a2bea022c03900ba0164022800b0b26003c0d4831d1679011602381430bca150c1828aeb032e2bb2005c00f16ae078c01c800f0286011400582c502b631746eb805d1a2a2efc222808c8017078c005805980720fcc0a140458072002c0f1814307e6003c0e880439bc20c745e1400b83c600e40078143058a002c5f7806319d1002e007800b18aa018c6b9400b8036011c0078323023a036c05d808d001604040c580df01ce18ac04a80ab0aa2035c29188d502ba02d429c8059008a010c06840d7842a0f442028124815700e40a1807f058e35e402f8bbe80b3003c01c811d01be0c440c588e70312091405580d701c60e7c17b840500b204940e58205025502ae0078039008e050c0f18095088604dc11d83a705620f4c41c83470e561ccc71280ab02ea167470941018176006c22c810083c7003c66941d180ba003c633410d849e10841d640d388fe0b8427e81c7014a18bc0f14095975a017c6ae40798b2e2ce2007c2130076084c00780ed036604840238095079615744ac820b0042034c0f781db033a0a5c219824b050205f4186865906320ea427682370e1215ac3938079167e0eac1e240ed82660872017c133084a00bc171843c805f0c8c00b800b028a02fc18081b3005e0c34140828b017a03b428689ab03a102fe19180d3017e04320bec11b02f9080e4a681d903ae12f410183a70b9a09e2109c00f00d6079e0248d3c838701ac1f98ca482e734e40318c1c80d700e4003404f809e05ca007c1e7043601ac01c82131b6a003c0e18341007205da109c21b00d600e459b41e780d6079c4be826083cf01ac14f821303ce133210ec2130879086e035821992b207bc0a44213853e0b42035c06b055600ec2b4414b82ee36d2084c3250aa62742028c051081604240a5406580ca084609881c4841f142425341e383c60afc23f40658b2e01940338c028413017462d420780ba30820e8c51709761c6a0b9c01102e5071601c8142837700e46c681311b8d05fe01c8d95026237c20bec1d70bae08a40be410d85a60434034817e832f0454242413d827a051e2b68bf2827b017c10e4117877e065a08ace730e9a0d62087c51300d204f206dc0bb05b9030610282ba80c30b345bd805d17b500e6060804700c2051c01c80c102d2008c0878cbd01b63312087c10f00c1036e23a82cb1955030601c81171972051c01c8ccf03de03040eb820103b20a5c04580391cd2092c009847b075a01a42c980db05ba31f408a849681b700e40f781d70402076414b801308f6164c1108cd28183051c01c816f0182103c045854d021e32f423a82cb09a9030606d81ef028e00e40b7810f198a022c034854709aa075c1d68ccb040231dc060813f1621043e0f7808b107e075c14b8201021e04fc0f781d7040220fc14b8013007211ec1d6859518e5043e0f78013007211ec110810e82ff12f42f881c50435045e01c846280c300e45bc8061197d043e2ca850a807306f40fe808b00d207bc0eb801302de06ec16e8039022e070c0bf81d1013a15ac08783ad09c107460fe801303de06ec0de803903ae022c0348117038605fc11c883f04060b7410082970462343a0ddc1fd037a022c0f7883f0a8e004c0c481bb071a058c05b807c83770c240dd81d0840701a416984c88073022c03480c9107e07bc00981bb057205fc01c83ea83fb11b4273403586ce39cc28e803483a70a3c0c041c5874e08d40e9411d896e04720dec2990afd03960308b6a81b714e4045404d8a9a013203ccb190a1e0cba03acc8d0b26322202dc1c505ca036c1c0807507aa01e4103404d8be20394026805b037907ee1de841283f3000c16941d186160adc0e8417d87420b5c20285d6813b08e40be8268804f009c04e8dcc83d32e942c98ba283c32eec2c98bb6830735cc2c98d6c8197032c0f04155849e05520a4c0330292359208cc11906c6165c0c141e597da0a9462c40c181821cf203fc09f00fe2d8a0e7c1cf0b2a165c6fa40d18b1a034402c41e391ae141423f41e19c12164c70141cf9bc6164c6f241bf919638a43a58e1b0a4d068e0118514818b031401d41998076361a039c02300e504962a8812482c308340fa84fc828711ac60940af815e02ce1f285e50a8602941c88495094602cc2bc84da815f0e9c21380ae827b0c942f785590a8204f40cc8529076a062a09ec4370666062a038c5e500e102e646b847f07ca02e209dc05d09cd030635281be812309442278090815b33bc0118cea814f0304056407f80be2fd202bc063042500ee01d8057182500ee0a18057041604f40b0807f0aba04840ed8021003a25e414b82a3133a24dc0d1847f0226174c0ce83d30aee2754053813b039e164c01d8055162d00ee01d8da2839f018c69540a799ea34c40538da6839b113c1cc876a83470c041818937034505860b081aa837f1ca4399832c82c304f40a1855d02c104f602b807f027604f40318d26827b04840108d2d006e33c209dc0631a41041e75789ea80ff04f4083813b00fe015c0328d9a80ff050c19f807e8277041c0d58015077e0e341d9813a820f015c08341b197ce165c5f7409f80c601745c5405b887212f402d8353013d015e09e805683532bc42c98af2833730c42c98c2a83232c142c98b0082d70fa45a5408996b2) (ReplayFast.packedGroup 6 0x152c09481f103ae0764106804f009a141c0a8404d81d203cc0268782809f00340f8854b001600a415a8181050603040c94043808601ac006823f0279013614581d28087003401d802101da06bc0f88259135203bc0eb403582e2002a008c00d0a920ef41dc88ee801b07f4006803b006a03b41848133001600a400981ef107e07cc24f807c801b0044021800d1832018c699400d801a004409e400d801a002c0148014808700d40068043017e01340a14043808600440b9404d801a011c01a80110646002c16984bd0be2237c1018069074e1dbc1d481dd07a61e8c20d8dac8087003401a800b002200a40e18143044204f201ac0270022013a013c20b12f2057c0294011801a002c0148039000e01342c98011004e005402f806316dd009e008800b001a0714176804302b200e40038034802301342c9800b001a0714176804302b200e40038de1007200340038075001a00440268593038a00e4003800b021e0164037831d0986009c5e2406f8986383a02cc04d0b26010c005800d038a0bb47398039000e0d9c1a183d310a62e5c02e8c02809b002c00681c5034e00e40038d7b1c220a742598cce808700440118df30b2600440118039001a001c6fb4011807200340038011008e010c6f585931bcd010e0068039000e0044023800b038a0bb410b874d0e4e01740218593175201340b38dc2809b00340238011038a0c7465b815b1bd9010e008800d008e00e4003821700ba07145d6804303760c7465d815b02fd010e0068047002200e4003800b038a0bb43a68727030e32ea00ac38d02c60efc00a80b700f500d6031819a8023003400581c505da056400881c500720034003800b006a0804187823b1962164c6554035838a076c0eb829703ba275c6564011801a002c01481c500220e340b183bf002a089c05b8319010211440ee810b03b50046006800b038a0bb400880270b2605640d38039000e2dbc01a8043177d009e2c9800b001a071401c800700ba077c5ee891d13da275a008c027001607140d3801100ba047c5eb4027801a002c01481c5071a058c1df801510a602dc04081ad07a6077409684068023002c0e281a7023e2dda007c03b03f212a4026400d801e0864006814a801f00ec0068177007636d4006c2110021002e007800d001600460d5828c801b0034032800f00220684006c011001600346da401f83b205840ed400d80160aac0058039004e007c0a1800f0066018c05081f7101a03540068c33075a0c2415c81b1010a04fc1d483c9018230941078c42804f002c5a380650022002c00780791669004601d83cb0416157401d812112b20004010801100a6009c0f640538076256410581db0866157408d8112804f06cc17f819d04660612008c00f0016048401080a70076256410581db08660a5c0a081cf12f215743e181330a9a05e4013819d0232096c0e680ca80170044005801b816200ea005c00f0016006c027c10500c635042c98d3a8037087c008c01b001e00ec09983cb12b2082c00881db0a360f942198106808b0f2c01d401b801604f2008c03b0aba256410581db086605f44ce81ed05fe0afa005c0110016164c027834f00a600e402780450016164c0a18323003600c41f982f318ed006e02280530016164c027800f0036164c06d8d1680a700e40058593009e050c1628cce8037024c0c140118072013c00585930286004400d82c51955006e027800f0336002c2c9804519fe017403181e902da0b72008c0590072002c2c9804f008a003c008831d0a8a06b41ea8381076a0eec21680b500de022400d808d0dc2014c05d8311034a04ac10a8201074e063424d86f10e9a105427640898016164c027800f170a0174126406f8072050c1628bd700ba2dda02cc06f011200e40058593009e050c02c8091049e0b141218cca80b300e40058593009e01140a1800f00b2006c04680a301760782037c039008e002c2c9804f008a050c04480950122006c03780a31722018c5b4409585f204e2048cd1102b631da044c04f0016164c044805d18ad022601c814302b601745eb406f8072002c2c9804f028601666e9815b1955013e01c814300de0164022804f008e056c02e8bcf058e2f32037c00f008a022402c804700de025408e809101bd025602e8c3718b6053c62640918202082402f8bfb1aaa0244670406f801e0114044804f013201bc2e383a10b520252037c099001e0114044800b00de0c640ff8593080d01be027859300de07642da80958a2600e404a814280df0f0419181d5080e01bc73f4099801e076c4b0809906020a8a04cc9610072156400780450112013c0a184fd126e26744b585ef012b12bc7054089812a0fc404481db12c2034a04ac0b90112071c0574089841a150c27e81f50182076202cc21f09cd0116022800f00b205ac57f821f01e9016601c814300b2011c0058593001e02545a082c7167a043c58880990111025601c811d028601642538e73043e037c04a82c7013623bc20e83bd086e01da04ac21f008e02aa02cc00b0b2601641c68163016e0254068800b0b262d4a068c3130381025610f8b4c80b30da45814045808a2d3c02c821f008e0254055caed00ba2bf204ac0390286016410f84a7058e045404d4059808a00e4005859302862d340ad8b10808b01140058593162217942a1830506d2))) (q (q (ReplayFast.packedGroup 5 0x36072800b988e003401d8c2100223164000800b18a200242a28109059a3192008cc470002003401d8c2101f2050a006c00b18a2002401c80171842003405d8110801b000401c8c21001215340058c51004630ec5f6801118b200340478c650bde0102006c039184200242a68017004630ec1af836701fe2c0c0da801d018a0032008cbed007230840058c510012016c5818bd901ee095c6328009007230840db830d0472002c62880231876113c12986388017002c5f6801900723084010803902423082005c047001630ea006c0510fc100260008c2d001230ec0118c5108f21c9c3a6800d001230ec0118011184208446338c2d18a203345ec4011800230b40048c3b00463144012856302ca1712004cc2d0012314401480111842000423c851d000200d423c8e73006500d6000803b036a037409a81e4806700c45818365068a097c22180eb17d900460008039002100a60008c650012314461680fb07b10026014800917da00ec610802d800209ea004c00100522fb4616802d18b20d8c0478c65007230842b085ef001100b60008039184203745818365011e31942f780fd00060014115402981760c94616801900723084010824100022c0c1b280551dbe0e3c0678c4680330004008c17b02850036623818717b1002e000847908960af41b78c468013002407880018532002c0008011003100060088001001a050c016813c8017002c0b7803b003300040438c1a801700040b7803b001a087c1038b9d000300040058029038a069c00c8065021a31ca00cc00b038a000400682ed0066056400c8035043e025a01ac0290002002c0e282ed006604c400c8e73001a23bc1de83d306860d7c1b38077018631d200cc019052e002c0e281a702a900ce0238029001a087c13e4019838a076c0ec820103ba0062014c0390286048c005400180020aac03380010556054c014800b0072050c0d384ef0052002c01c8143034e0004155800d0dd606341548032805300440008db50022063a00fc08b0075006648e800a8023011400640018002092c0268143003e0fbc01a40018016003400c8011000212fc10f804d0286011c00f82ed00fe0564214401f801a087c021802702790066006821f01760384276803100fd0046026800d001600a410f8047007a00440ed801f01de040c1478293014a00642a483bd11de0f7406c82148023003400881eb007a002c014821f009a011c0218027009e0f7402c831905be03a407981c9091a0abc059838700ee006202cc00d001600a4195404f83aa0e841d385af0371004601e804d001a002c014821f03ae004400c404d801600a4021800d035e) (ReplayFast.packedGroup 4 0x1a402f8042801f067c0f34005804a0012003c035195900160028039000e050a002c19f006234cc0cf82ab088a051a001c005000604840f3400380060aac0338039000633b4001803518e5000e05e8003081e11140638532800f00d46454003800e000c6a54007800600c429940038022000c680803119fa01cc01c800708be02b40098d048007000c007803a80072f8c008800303462f92008c017002233dc034805f003e2dfa008c01700920014001803b0456017c034801101162e0a00bca770072001c014856b002e33d41eb8c7c802f00e4034829d1c56005c677851319e5005e14e8e2b00d200fc2f0800104e204246874013805600fa007c027007a0034045800f002602a42db842f0039003e013800f001a005c0fd808b005e00842098145010602a40a6803300ad003e007802680270034045809e801b01140138045006e00a407681b3001a15ac2a6809f013a004c1604037808a152c01b80bf004d00de1318011064e003402e804500d2011c6ac8bab006e055c06440458072079a021c08b1735000600080f880830004030400980120bca01ec2d3035e02fa01ac00105e100ce00081be805700040154029800209d2012c0630019002619182ab063e018c004401d8002065200cc00107ed0046000806c801b006400681690011)) (q (ReplayFast.packedGroup 3 0x2401c81430afe0024001810f0002045c01a8040800315fc00180150002002401c806b0052003401a86e908a62c3c573817500e2077c5884003800e000c09d800a800715fc0018009069a00b401a8c79000b0014589400180020022001c0030046002401c8d93006a32ca001c0090072050c0118011001e000c01a8019161900460118428801f002401c81430012008c016803518e1003600c800983ce002400d81488007000c16e400983ce00ec006820b03b6014c0138657025d00160048003801e00b400280030176331c0088039006a050a008c005033e000c05d8581002200d40cc4011800602ec002819f1a72) (ReplayFast.packedGroup 1 0x200240038127000a06f417c846d001a00d40014001800a000401a8cc6800f0a64023804a800b0714004400398f200145bc40018532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24630 : (runProg 6 (evenMask 217) (s24630,get4 s24630 0) p24630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h69 h71 h74 h77 h85 h89 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24630 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4971,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z6104 u71 71) u74 74),Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R (R Z7080 u71 71) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7809 u58 58) u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z296 u69 69),Z5245,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1440 96),Z6428,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R Z7192 u74 74) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3235 u55 55)⟩,⟨⟨Z600,Z5576,Z600,Z600⟩,⟨(R u96 Z1644 96),(R Z6743 u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R (R Z7359 u58 58) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3534⟩,⟨⟨(R Z931 u81 81),Z5760,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1860,Z6925,Z1860,Z1860⟩,⟨Z2672,(R (R (R Z7486 u58 58) u77 77) u122 122),Z2672,Z2672⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1235 96),(R Z6172 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2125,(R (R (R Z7104 u58 58) u71 71) u122 122),Z2125,Z2125⟩,Z3050⟩,⟨⟨Z365,Z5267,Z365,Z365⟩,⟨(R u85 Z1507 85),Z6596,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2307,(R Z7220 u74 74),Z2307,Z2307⟩,Z3320⟩,⟨⟨(R u5 Z638 5),Z5634,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6783 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2477 112),(R Z7401 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3632⟩,⟨⟨(R Z986 u81 81),Z5849,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1919 u69 69),Z6994,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2748,(R (R Z7558 u58 58) u122 122),Z2748,Z2748⟩,Z3873⟩⟩,⟨⟨⟨Z177,Z5133,Z177,Z177⟩,⟨(R (R Z1355 u89 89) u122 122),(R (R Z6284 u58 58) u122 122),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7145 u71 71),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3114⟩,⟨⟨Z472,Z5360,Z472,Z472⟩,⟨(R u96 Z1559 96),Z6634,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2344 u77 77),(R Z7271 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3412⟩,⟨⟨Z736,Z5677,Z736,Z736⟩,⟨(R (R Z1787 u3 3) u33 33),Z6851,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7422 u77 77),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3675⟩,⟨⟨Z1025,(R (R Z5943 u58 58) u122 122),Z1025,Z1025⟩,⟨Z1958,(R (R Z7028 u58 58) u122 122),Z1958,Z1958⟩,⟨(R Z2785 u117 117),(R (R Z7631 u58 58) u122 122),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z4720⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5185,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1404,(R Z6346 u77 77),Z1404,Z1404⟩,⟨Z2226,(R Z7165 u71 71),Z2226,Z2226⟩,(R Z3155 u117 117)⟩,⟨⟨Z545,Z5414,Z545,Z545⟩,⟨(R u96 Z1602 96),(R (R Z6704 u58 58) u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z7301 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5713,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,(R Z6888 u71 71),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z7462 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩,⟨⟨(R Z1116 u21 21),Z6028,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2014,(R Z7054 u71 71),Z2014,Z2014⟩,⟨(R Z2865 u55 55),(R (R Z7767 u58 58) u122 122),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4985,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1185 85),(R Z6120 u71 71),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),(R Z7086 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,Z7817,Z3031,Z3031⟩⟩,⟨⟨(R u5 Z304 5),Z5253,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1450 96),Z6444,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R (R Z7197 u74 74) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z614 u74 74),Z5591,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1648 96),(R Z6750 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z7374 u58 58) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3560⟩,⟨⟨Z936,Z5776,Z936,Z936⟩,⟨Z1870,(R Z6933 u77 77),Z1870,Z1870⟩,⟨Z2676,(R (R Z7498 u58 58) u122 122),Z2676,Z2676⟩,Z3852⟩⟩,⟨⟨⟨Z141,Z5069,Z141,Z141⟩,⟨(R u96 Z1242 96),(R Z6184 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2134,(R Z7131 u71 71),Z2134,Z2134⟩,Z3077⟩,⟨⟨Z377,Z5293,Z377,Z377⟩,⟨(R u32 Z1523 32),Z6606,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R Z7250 u74 74),Z2312,Z2312⟩,Z3333⟩,⟨⟨Z678,Z5641,Z678,Z678⟩,⟨Z1723,(R Z6788 u77 77),Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R Z7405 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩,⟨⟨Z993,Z5857,Z993,Z993⟩,⟨Z1924,Z7004,Z1924,Z1924⟩,⟨Z2772,Z7590,Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨Z184,Z5142,Z184,Z184⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6294 u77 77),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2203,(R Z7150 u71 71),Z2203,Z2203⟩,Z3121⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5369,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z6652,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R Z7276 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3424⟩,⟨⟨Z740,Z5684,Z740,Z740⟩,⟨Z1796,Z6864,Z1796,Z1796⟩,⟨(R u113 Z2554 113),(R Z7448 u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3699⟩,⟨⟨Z1036,Z5966,Z1036,Z1036⟩,⟨Z1969,(R (R (R Z7038 u71 71) u74 74) u77 77),Z1969,Z1969⟩,⟨(R u119 Z2830 119),Z7743,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z4743⟩⟩,⟨⟨⟨Z247,Z5196,Z247,Z247⟩,⟨(R Z1408 u89 89),Z6374,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2230,(R (R Z7173 u74 74) u77 77),Z2230,Z2230⟩,Z3167⟩,⟨⟨Z559,Z5453,Z559,Z559⟩,⟨(R u96 Z1606 96),(R Z6716 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z7306 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5730,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,(R Z6896 u71 71),Z1834,Z1834⟩,⟨Z2646,(R Z7467 u77 77),Z2646,Z2646⟩,Z3765⟩,⟨⟨(R u85 Z1124 85),Z6046,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2025 u71 71),(R Z7061 u71 71),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u119 Z2876 119),(R (R Z7779 u58 58) u122 122),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5007,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1209 32),(R Z6148 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7090 u71 71),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3037,(R (R Z7847 u58 58) u122 122),Z3037,Z3037⟩⟩,⟨⟨(R u5 Z314 5),Z5259,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1457 96),Z6552,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R Z7207 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z621,Z5601,Z621,Z621⟩,⟨(R u96 Z1652 96),(R Z6759 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),Z7383,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3613⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5788,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1879,(R Z6941 u77 77),Z1879,Z1879⟩,⟨Z2680,(R (R Z7528 u58 58) u122 122),Z2680,Z2680⟩,Z3859⟩⟩,⟨⟨⟨Z161,Z5097,Z161,Z161⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R (R (R Z6222 u58 58) u74 74) u122 122),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2154,(R Z7136 u71 71),Z2154,Z2154⟩,(R Z3101 u122 122)⟩,⟨⟨Z392,Z5304,Z392,Z392⟩,⟨(R u32 Z1534 32),Z6621,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R Z7256 u74 74),Z2326,Z2326⟩,Z3351⟩,⟨⟨Z695,Z5658,Z695,Z695⟩,⟨Z1749,Z6796,Z1749,Z1749⟩,⟨(R u112 Z2485 112),(R Z7410 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨Z1015,Z5867,Z1015,Z1015⟩,⟨Z1948,(R (R Z7013 u58 58) u122 122),Z1948,Z1948⟩,⟨Z2777,Z7604,Z2777,Z2777⟩,Z3881⟩⟩,⟨⟨⟨Z188,Z5146,Z188,Z188⟩,⟨(R u25 Z1375 25),(R Z6316 u77 77),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2212,(R (R (R Z7155 u58 58) u71 71) u122 122),Z2212,Z2212⟩,Z3138⟩,⟨⟨Z519,Z5381,Z519,Z519⟩,⟨(R u32 Z1577 32),Z6670,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7290 u58 58) u74 74) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z749,Z5696,Z749,Z749⟩,⟨Z1808,Z6873,Z1808,Z1808⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7453 u77 77),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3708⟩,⟨⟨Z1040,Z5996,Z1040,Z1040⟩,⟨Z1976,(R (R Z7045 u71 71) u74 74),Z1976,Z1976⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7752,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z4763⟩⟩,⟨⟨⟨Z263,Z5211,Z263,Z263⟩,⟨(R Z1412 u89 89),(R (R Z6392 u58 58) u122 122),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2237,(R Z7179 u74 74),Z2237,Z2237⟩,(R Z3184 u58 58)⟩,⟨⟨Z563,Z5508,Z563,Z563⟩,⟨(R u32 Z1627 32),Z6726,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),(R (R Z7317 u58 58) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3505⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5742,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1846,(R Z6901 u74 74),Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7472 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R u85 Z1128 85),Z6071,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2044 48),(R (R Z7068 u71 71) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z7786,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5056,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1219 32),(R (R (R Z6160 u58 58) u71 71) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,(R Z7097 u71 71),Z2110,Z2110⟩,Z3046⟩,⟨⟨Z353,Z5263,Z353,Z353⟩,⟨Z1476,Z6580,Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R (R (R Z7212 u58 58) u74 74) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z628,Z5615,Z628,Z628⟩,⟨(R u96 Z1656 96),Z6769,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z7391,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3617⟩,⟨⟨Z979,Z5832,Z979,Z979⟩,⟨(R u5 Z1887 5),(R (R Z6956 u58 58) u122 122),(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨Z2734,Z7538,Z2734,Z2734⟩,Z3863⟩⟩,⟨⟨⟨Z173,Z5125,Z173,Z173⟩,⟨Z1307,Z6262,Z1307,Z1307⟩,⟨Z2167,(R Z7140 u71 71),Z2167,Z2167⟩,Z3107⟩,⟨⟨Z405,Z5312,Z405,Z405⟩,⟨(R u96 Z1548 96),Z6625,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R (R (R Z7262 u58 58) u74 74) u122 122),Z2333,Z2333⟩,Z3394⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5668,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1761,Z6817,Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R Z7416 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3658⟩,⟨⟨Z1021,Z5871,Z1021,Z1021⟩,⟨Z1954,(R (R Z7019 u58 58) u122 122),Z1954,Z1954⟩,⟨(R Z2781 u117 117),Z7611,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z4124⟩⟩,⟨⟨⟨Z192,Z5164,Z192,Z192⟩,⟨Z1394,(R (R (R Z6340 u58 58) u77 77) u122 122),Z1394,Z1394⟩,⟨Z2219,(R (R (R Z7160 u58 58) u71 71) u122 122),Z2219,Z2219⟩,Z3147⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5404,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z6684,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z7297 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3439⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5705,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1814,Z6883,Z1814,Z1814⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R (R Z7458 u58 58) u77 77) u122 122),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3756⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z6018 u58 58) u122 122),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2002 u55 55),(R (R (R (R Z7050 u58 58) u71 71) u74 74) u122 122),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7760 u58 58) u122 122),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z4843⟩⟩,⟨⟨⟨Z289,Z5235,Z289,Z289⟩,⟨(R u32 Z1426 32),Z6416,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z7185 u58 58) u74 74) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3210 u122 122)⟩,⟨⟨Z588,Z5540,Z588,Z588⟩,⟨(R u32 Z1633 32),(R Z6734 u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z7324,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩,⟨⟨Z922,Z5746,Z922,Z922⟩,⟨Z1852,(R (R (R Z6914 u58 58) u74 74) u122 122),Z1852,Z1852⟩,⟨Z2668,(R Z7478 u77 77),Z2668,Z2668⟩,Z3823⟩,⟨⟨Z1133,(R (R Z6092 u58 58) u122 122),Z1133,Z1133⟩,⟨(R u48 Z2050 48),(R (R Z7075 u71 71) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R (R Z7800 u58 58) u122 122),Z3006,Z3006⟩,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4979,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1175 85),(R Z6106 u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2067 112),(R (R Z7081 u71 71) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,Z7810,Z3026,Z3026⟩⟩,⟨⟨(R Z297 u69 69),Z5247,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1444 96),Z6432,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R (R Z7193 u74 74) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3236 u55 55)⟩,⟨⟨Z601,Z5583,Z601,Z601⟩,⟨(R u96 Z1645 96),(R (R (R Z6745 u58 58) u71 71) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R Z7367 u58 58) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3553⟩,⟨⟨(R Z932 u81 81),Z5764,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1865,Z6926,Z1865,Z1865⟩,⟨Z2673,Z7491,Z2673,Z2673⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1236 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2130,(R Z7106 u71 71),Z2130,Z2130⟩,Z3051⟩,⟨⟨Z372,Z5272,Z372,Z372⟩,⟨(R (R Z1515 u77 77) u89 89),Z6598,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2308,(R Z7221 u74 74),Z2308,Z2308⟩,Z3326⟩,⟨⟨Z671,Z5635,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6784 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2478 112),(R Z7402 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3633⟩,⟨⟨(R Z988 u81 81),Z5852,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6996,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2749,(R (R Z7564 u58 58) u122 122),Z2749,Z2749⟩,Z3874⟩⟩,⟨⟨⟨Z181,Z5135,Z181,Z181⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6288,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2189,(R Z7146 u71 71),Z2189,Z2189⟩,Z3115⟩,⟨⟨Z475,Z5362,Z475,Z475⟩,⟨(R u96 Z1560 96),(R (R Z6642 u58 58) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2345 u77 77),(R Z7272 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3418⟩,⟨⟨Z737,Z5679,Z737,Z737⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6855,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2549 113),(R Z7444 u77 77),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨Z1029,Z5956,Z1029,Z1029⟩,⟨Z1959,(R (R Z7035 u58 58) u122 122),Z1959,Z1959⟩,⟨(R u119 Z2821 119),Z7736,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4732⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5186,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1405,(R Z6348 u77 77),Z1405,Z1405⟩,⟨Z2227,(R Z7166 u71 71),Z2227,Z2227⟩,(R Z3156 u117 117)⟩,⟨⟨Z548,Z5416,Z548,Z548⟩,⟨(R u96 Z1603 96),(R (R Z6706 u58 58) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z7302 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5714,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R Z6891 u71 71),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z7463 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩,⟨⟨(R Z1119 u21 21),(R Z6032 u71 71),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2015 119),(R Z7058 u71 71),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2866,Z7771,Z2866,Z2866⟩,Z4891⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4989,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6136 u71 71),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2074 112),(R Z7087 u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,(R (R Z7820 u58 58) u122 122),Z3032,Z3032⟩⟩,⟨⟨Z308,Z5255,Z308,Z308⟩,⟨(R u96 Z1451 96),Z6448,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7199 u58 58) u74 74) u77 77) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3260⟩,⟨⟨Z616,Z5592,Z616,Z616⟩,⟨(R u96 Z1649 96),(R Z6751 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z7376,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3561⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5784,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,(R Z6936 u77 77),Z1871,Z1871⟩,⟨Z2677,Z7499,Z2677,Z2677⟩,Z3854⟩⟩,⟨⟨⟨Z158,Z5071,Z158,Z158⟩,⟨(R u96 Z1245 96),(R Z6200 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2135,(R Z7132 u71 71),Z2135,Z2135⟩,(R Z3078 u58 58)⟩,⟨⟨Z378,Z5298,Z378,Z378⟩,⟨(R u32 Z1531 32),Z6608,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R Z7252 u74 74),Z2313,Z2313⟩,Z3335⟩,⟨⟨Z679,Z5649,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6790 u58 58) u77 77) u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z7406 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642⟩,⟨⟨Z999,Z5859,Z999,Z999⟩,⟨Z1930,(R (R Z7006 u58 58) u122 122),Z1930,Z1930⟩,⟨Z2774,(R (R Z7594 u58 58) u122 122),Z2774,Z2774⟩,Z3878⟩⟩,⟨⟨⟨Z185,Z5143,Z185,Z185⟩,⟨Z1360,(R Z6296 u77 77),Z1360,Z1360⟩,⟨Z2204,(R Z7151 u71 71),Z2204,Z2204⟩,Z3125⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5370,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z6656,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z7278 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427⟩,⟨⟨Z741,Z5692,Z741,Z741⟩,⟨Z1797,Z6868,Z1797,Z1797⟩,⟨(R u113 Z2555 113),(R (R (R Z7450 u58 58) u77 77) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3703⟩,⟨⟨Z1037,(R Z5972 u77 77),Z1037,Z1037⟩,⟨Z1970,(R (R Z7039 u71 71) u74 74),Z1970,Z1970⟩,⟨(R u119 Z2831 119),(R (R Z7745 u58 58) u122 122),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z4744⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5197,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R Z1409 u89 89),Z6376,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2231,(R Z7174 u74 74),Z2231,Z2231⟩,(R Z3180 u58 58)⟩,⟨⟨Z560,Z5459,Z560,Z560⟩,⟨(R u96 Z1607 96),Z6721,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z7311,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3498⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5731,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,(R (R (R Z6898 u58 58) u71 71) u122 122),Z1843,Z1843⟩,⟨Z2647,(R Z7468 u77 77),Z2647,Z2647⟩,Z3767⟩,⟨⟨(R u85 Z1125 85),Z6048,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2038 48),(R Z7063 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,Z7781,Z2892,Z2892⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1215 32),(R Z6150 u71 71),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7092 u58 58) u71 71) u122 122),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3038,Z7848,Z3038,Z3038⟩⟩,⟨⟨(R u5 Z315 5),Z5260,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1458 96),(R (R Z6560 u58 58) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R Z7208 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z622,Z5603,Z622,Z622⟩,⟨(R u96 Z1653 96),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),(R (R Z7385 u58 58) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩,⟨⟨Z967,Z5813,Z967,Z967⟩,⟨(R u5 Z1880 5),(R (R (R Z6943 u58 58) u77 77) u122 122),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u49 Z2686 49),Z7531,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5110,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R (R Z6224 u58 58) u74 74) u122 122),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2159 u58 58),(R Z7137 u71 71),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3103⟩,⟨⟨(R Z401 u71 71),Z5305,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u32 Z1535 32),Z6622,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R Z7257 u74 74),Z2327,Z2327⟩,Z3357⟩,⟨⟨Z697,Z5660,Z697,Z697⟩,⟨Z1755,(R (R Z6803 u58 58) u122 122),Z1755,Z1755⟩,⟨(R u112 Z2487 112),(R Z7413 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩,⟨⟨Z1017,Z5868,Z1017,Z1017⟩,⟨Z1950,Z7014,Z1950,Z1950⟩,⟨Z2778,Z7605,Z2778,Z2778⟩,Z3883⟩⟩,⟨⟨⟨Z189,Z5147,Z189,Z189⟩,⟨(R u25 Z1376 25),(R Z6318 u77 77),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2214,(R Z7156 u71 71),Z2214,Z2214⟩,Z3141⟩,⟨⟨Z522,Z5389,Z522,Z522⟩,⟨(R u32 Z1578 32),Z6672,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7291 u58 58) u74 74) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3434⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5700,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨Z1809,(R (R Z6875 u58 58) u122 122),Z1809,Z1809⟩,⟨(R u113 Z2603 113),(R Z7454 u77 77),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩,⟨⟨Z1041,Z6004,Z1041,Z1041⟩,⟨Z1977,(R (R Z7046 u71 71) u74 74),Z1977,Z1977⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7754,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z4773⟩⟩,⟨⟨⟨Z267,Z5217,Z267,Z267⟩,⟨(R u32 Z1419 32),Z6396,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,(R Z7180 u74 74),Z2238,Z2238⟩,(R Z3205 u122 122)⟩,⟨⟨Z564,Z5526,Z564,Z564⟩,⟨(R u32 Z1628 32),Z6730,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z7318,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5743,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1847,(R Z6908 u74 74),Z1847,Z1847⟩,⟨Z2664,(R Z7473 u77 77),Z2664,Z2664⟩,Z3774⟩,⟨⟨(R u85 Z1129 85),Z6080,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),(R (R Z7069 u71 71) u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2942 u89 89) u122 122),(R (R Z7788 u58 58) u122 122),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5058,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1221 32),(R Z6162 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,(R Z7099 u71 71),Z2115,Z2115⟩,Z3047⟩,⟨⟨Z354,Z5264,Z354,Z354⟩,⟨Z1482,Z6584,Z1482,Z1482⟩,⟨Z2295,(R Z7213 u74 74),Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u5 Z632 5),Z5618,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1657 96),Z6772,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R (R Z7395 u58 58) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3618⟩,⟨⟨Z980,Z5834,Z980,Z980⟩,⟨(R u5 Z1891 5),Z6964,(R u5 Z1891 5),(R u5 Z1891 5)⟩,⟨Z2736,(R (R Z7543 u58 58) u122 122),Z2736,Z2736⟩,Z3864⟩⟩,⟨⟨⟨Z174,Z5126,Z174,Z174⟩,⟨(R u25 Z1315 25),Z6272,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R Z2183 u122 122),(R (R (R Z7142 u58 58) u71 71) u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3108⟩,⟨⟨(R u65 Z447 65),Z5353,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1549 96),Z6626,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z7264 u74 74),Z2335,Z2335⟩,Z3395⟩,⟨⟨(R Z721 u77 77),Z5669,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1762,Z6841,Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z7418 u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3660⟩,⟨⟨Z1022,Z5872,Z1022,Z1022⟩,⟨Z1955,Z7021,Z1955,Z1955⟩,⟨(R Z2782 u117 117),Z7613,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z4212⟩⟩,⟨⟨⟨Z193,Z5173,Z193,Z193⟩,⟨Z1395,(R Z6341 u77 77),Z1395,Z1395⟩,⟨Z2223,(R Z7161 u71 71),Z2223,Z2223⟩,Z3150⟩,⟨⟨Z539,Z5405,Z539,Z539⟩,⟨(R u96 Z1599 96),Z6686,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R Z7298 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨(R Z775 u71 71),Z5706,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1815,(R (R Z6884 u71 71) u74 74),Z1815,Z1815⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7459 u77 77),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3758⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z6020 u58 58) u122 122),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2004,(R (R Z7051 u71 71) u74 74),Z2004,Z2004⟩,⟨Z2840,Z7761,Z2840,Z2840⟩,Z4846⟩⟩,⟨⟨⟨Z293,Z5240,Z293,Z293⟩,⟨(R u32 Z1430 32),Z6420,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z7186 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3211⟩,⟨⟨Z590,Z5541,Z590,Z590⟩,⟨(R u32 Z1636 32),(R Z6738 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),Z7325,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩,⟨⟨Z923,Z5747,Z923,Z923⟩,⟨Z1854,(R Z6915 u74 74),Z1854,Z1854⟩,⟨Z2669,(R (R (R Z7480 u58 58) u77 77) u122 122),Z2669,Z2669⟩,Z3826⟩,⟨⟨Z1138,Z6098,Z1138,Z1138⟩,⟨(R u112 Z2058 112),(R (R Z7076 u71 71) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,Z7801,Z3009,Z3009⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4981,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z6108 u71 71),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2070 112),(R Z7082 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3028,(R (R Z7815 u58 58) u122 122),Z3028,Z3028⟩⟩,⟨⟨(R Z298 u69 69),Z5250,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1445 96),(R (R Z6440 u58 58) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R (R Z7195 u74 74) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z612 u74 74),Z5585,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6747 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z7369,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3555⟩,⟨⟨(R Z933 u81 81),Z5765,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1866,Z6927,Z1866,Z1866⟩,⟨Z2674,Z7493,Z2674,Z2674⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5065,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1238 96),(R (R Z6176 u74 74) u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2131,(R Z7129 u71 71),Z2131,Z2131⟩,Z3052⟩,⟨⟨Z374,Z5280,Z374,Z374⟩,⟨(R u32 Z1521 32),Z6600,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,(R (R (R Z7224 u58 58) u74 74) u122 122),Z2310,Z2310⟩,Z3328⟩,⟨⟨Z676,Z5636,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6786 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2479 112),(R Z7403 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3637⟩,⟨⟨Z989,Z5855,Z989,Z989⟩,⟨(R (R Z1922 u69 69) u117 117),Z7000,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2750,(R (R Z7565 u58 58) u122 122),Z2750,Z2750⟩,Z3875⟩⟩,⟨⟨⟨Z182,Z5137,Z182,Z182⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z6290,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2191,(R Z7147 u71 71),Z2191,Z2191⟩,Z3119⟩,⟨⟨Z478,Z5363,Z478,Z478⟩,⟨(R u96 Z1561 96),(R (R Z6644 u58 58) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2346 u77 77),(R Z7273 u74 74),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3420⟩,⟨⟨Z738,Z5681,Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6857,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R Z7446 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z1031,(R Z5960 u71 71),Z1031,Z1031⟩,⟨Z1960,Z7036,Z1960,Z1960⟩,⟨(R u119 Z2822 119),(R (R Z7738 u58 58) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4734⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5189,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1406,Z6366,Z1406,Z1406⟩,⟨Z2228,(R (R (R Z7170 u58 58) u71 71) u122 122),Z2228,Z2228⟩,(R Z3157 u117 117)⟩,⟨⟨Z554,Z5417,Z554,Z554⟩,⟨(R u96 Z1604 96),Z6712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7304 u58 58) u77 77) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3493⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5720,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,(R Z6892 u71 71),Z1822,Z1822⟩,⟨Z2628,(R (R (R Z7465 u58 58) u77 77) u122 122),Z2628,Z2628⟩,Z3763⟩,⟨⟨Z1121,(R Z6036 u74 74),Z1121,Z1121⟩,⟨(R u119 Z2017 119),(R Z7059 u71 71),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2867 119),Z7775,(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z6138 u71 71),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2076 112),(R Z7088 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3034,(R (R Z7824 u58 58) u122 122),Z3034,Z3034⟩⟩,⟨⟨Z309,Z5257,Z309,Z309⟩,⟨(R u96 Z1452 96),Z6536,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R (R Z7201 u74 74) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3264⟩,⟨⟨(R Z617 u74 74),Z5594,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1650 96),(R Z6755 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z7377,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3564⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5785,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1874,(R Z6937 u77 77),Z1874,Z1874⟩,⟨Z2678,Z7522,Z2678,Z2678⟩,Z3855⟩⟩,⟨⟨⟨Z159,Z5072,Z159,Z159⟩,⟨(R u96 Z1247 96),(R Z6212 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R (R (R Z7134 u58 58) u71 71) u122 122),Z2136,Z2136⟩,Z3086⟩,⟨⟨Z379,Z5300,Z379,Z379⟩,⟨(R u32 Z1532 32),Z6612,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R (R (R Z7254 u58 58) u74 74) u122 122),Z2314,Z2314⟩,Z3337⟩,⟨⟨Z680,Z5652,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6791 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R (R Z7408 u58 58) u77 77) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩,⟨⟨Z1005,Z5862,Z1005,Z1005⟩,⟨Z1943,Z7008,Z1943,Z1943⟩,⟨Z2775,Z7599,Z2775,Z2775⟩,Z3879⟩⟩,⟨⟨⟨Z186,Z5144,Z186,Z186⟩,⟨(R u25 Z1371 25),(R Z6300 u77 77),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2205,(R Z7152 u71 71),Z2205,Z2205⟩,Z3132⟩,⟨⟨Z512,Z5374,Z512,Z512⟩,⟨(R u32 Z1575 32),(R (R Z6664 u58 58) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7280 u58 58) u74 74) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3428⟩,⟨⟨Z742,Z5694,Z742,Z742⟩,⟨Z1798,Z6869,Z1798,Z1798⟩,⟨(R u113 Z2558 113),(R Z7451 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3704⟩,⟨⟨Z1038,Z5980,Z1038,Z1038⟩,⟨Z1971,(R (R Z7043 u71 71) u74 74),Z1971,Z1971⟩,⟨(R u119 Z2832 119),Z7747,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z4751⟩⟩,⟨⟨⟨Z261,Z5202,Z261,Z261⟩,⟨(R Z1410 u89 89),Z6384,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2235,(R Z7175 u74 74),Z2235,Z2235⟩,(R Z3181 u58 58)⟩,⟨⟨Z561,Z5480,Z561,Z561⟩,⟨(R u96 Z1608 96),Z6722,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z7312,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3500⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5738,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,(R Z6899 u71 71),Z1844,Z1844⟩,⟨Z2648,(R Z7469 u77 77),Z2648,Z2648⟩,Z3769⟩,⟨⟨(R u85 Z1126 85),Z6052,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),(R (R (R Z7065 u58 58) u71 71) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z7782,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1216 32),(R Z6152 u71 71),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7093 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3041⟩,⟨⟨(R u5 Z316 5),Z5261,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1463,Z6564,Z1463,Z1463⟩,⟨(R u112 Z2285 112),(R Z7209 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u5 Z626 5),Z5610,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1654 96),(R Z6764 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7387,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨Z968,Z5815,Z968,Z968⟩,⟨(R u5 Z1881 5),(R Z6944 u77 77),(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨(R u49 Z2687 49),Z7533,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5120,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6238,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2162 u58 58),(R Z7138 u71 71),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3104 u122 122)⟩,⟨⟨(R Z403 u71 71),Z5306,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1546 96),Z6623,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R Z7258 u74 74),Z2329,Z2329⟩,Z3359⟩,⟨⟨Z717,Z5661,Z717,Z717⟩,⟨Z1759,Z6810,Z1759,Z1759⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7414 u77 77),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3654⟩,⟨⟨Z1018,Z5869,Z1018,Z1018⟩,⟨Z1951,Z7016,Z1951,Z1951⟩,⟨Z2779,(R (R Z7609 u58 58) u122 122),Z2779,Z2779⟩,Z3885⟩⟩,⟨⟨⟨Z190,Z5152,Z190,Z190⟩,⟨Z1380,(R Z6328 u77 77),Z1380,Z1380⟩,⟨Z2217,(R Z7157 u71 71),Z2217,Z2217⟩,Z3143⟩,⟨⟨Z531,Z5393,Z531,Z531⟩,⟨(R u32 Z1580 32),(R (R Z6678 u58 58) u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R Z7293 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3436⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5702,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1812,Z6876,Z1812,Z1812⟩,⟨(R u113 Z2604 113),(R Z7455 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩,⟨⟨(R u85 Z1070 85),Z6008,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1990,(R (R Z7047 u71 71) u74 74),Z1990,Z1990⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z7756 u58 58) u122 122),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z4779⟩⟩,⟨⟨⟨Z287,Z5224,Z287,Z287⟩,⟨(R u32 Z1420 32),Z6398,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2240,(R Z7182 u74 74),Z2240,Z2240⟩,(R Z3207 u122 122)⟩,⟨⟨Z565,Z5529,Z565,Z565⟩,⟨(R u32 Z1629 32),(R (R Z6731 u71 71) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z7319,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5744,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1848,(R Z6910 u74 74),Z1848,Z1848⟩,⟨Z2666,(R (R (R Z7476 u58 58) u77 77) u122 122),Z2666,Z2666⟩,Z3794⟩,⟨⟨(R u85 Z1130 85),Z6084,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2047 48),(R (R Z7072 u71 71) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z7790,Z2999,Z2999⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5059,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1229 96),(R Z6164 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2116,(R Z7100 u71 71),Z2116,Z2116⟩,Z3048⟩,⟨⟨Z356,Z5265,Z356,Z356⟩,⟨(R u25 Z1485 25),(R (R Z6590 u58 58) u122 122),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2302,(R Z7214 u74 74),Z2302,Z2302⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u5 Z633 5),Z5624,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1658 96),Z6778,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),(R (R Z7396 u58 58) u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3619⟩,⟨⟨(R Z984 u81 81),Z5836,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1892 u33 33),(R (R Z6968 u58 58) u122 122),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2743,Z7545,Z2743,Z2743⟩,Z3866⟩⟩,⟨⟨⟨Z175,Z5127,Z175,Z175⟩,⟨(R Z1333 u58 58),Z6274,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2184 u74 74),(R Z7143 u71 71),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3109⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5357,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1556 96),Z6627,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,(R Z7267 u74 74),Z2338,Z2338⟩,Z3397⟩,⟨⟨(R Z723 u74 74),Z5671,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1763,Z6843,Z1763,Z1763⟩,⟨(R u113 Z2512 113),(R (R (R Z7420 u58 58) u77 77) u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3665⟩,⟨⟨Z1023,Z5879,Z1023,Z1023⟩,⟨Z1956,Z7025,Z1956,Z1956⟩,⟨(R Z2783 u117 117),(R (R Z7615 u58 58) u122 122),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z4512⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5183,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1396,(R Z6343 u77 77),Z1396,Z1396⟩,⟨Z2224,(R Z7162 u71 71),Z2224,Z2224⟩,(R Z3152 u117 117)⟩,⟨⟨Z541,Z5411,Z541,Z541⟩,⟨(R u96 Z1600 96),Z6688,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7299 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3455⟩,⟨⟨Z777,Z5707,Z777,Z777⟩,⟨Z1817,(R Z6885 u71 71),Z1817,Z1817⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7460 u77 77),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3759⟩,⟨⟨Z1095,Z6024,Z1095,Z1095⟩,⟨(R u119 Z2006 119),(R (R Z7052 u71 71) u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2862 u55 55),Z7762,(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z4848⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5241,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1431 32),Z6422,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z7187 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3233 u55 55)⟩,⟨⟨Z591,Z5573,Z591,Z591⟩,⟨(R u32 Z1642 32),(R Z6739 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R Z7329 u58 58) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩,⟨⟨Z927,Z5749,Z927,Z927⟩,⟨Z1857,(R Z6917 u77 77),Z1857,Z1857⟩,⟨Z2670,(R Z7481 u77 77),Z2670,Z2670⟩,Z3827⟩,⟨⟨Z1140,Z6100,Z1140,Z1140⟩,⟨(R u112 Z2061 112),(R (R Z7077 u71 71) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R (R Z7805 u58 58) u122 122),Z3018,Z3018⟩,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u119 Z1181 119),(R Z6114 u71 71),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2071 112),(R Z7085 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3029,(R (R Z7816 u58 58) u122 122),Z3029,Z3029⟩⟩,⟨⟨Z299,Z5252,Z299,Z299⟩,⟨(R u96 Z1446 96),Z6442,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R (R Z7196 u74 74) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z613 u74 74),Z5586,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1647 96),(R (R Z6749 u74 74) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z7372,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3559⟩,⟨⟨(R Z934 u81 81),Z5775,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1869,(R Z6932 u77 77),Z1869,Z1869⟩,⟨Z2675,Z7494,Z2675,Z2675⟩,Z3832⟩⟩,⟨⟨⟨(R Z139 u71 71),Z5068,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u96 Z1241 96),(R Z6178 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2133,(R Z7130 u71 71),Z2133,Z2133⟩,(R Z3075 u58 58)⟩,⟨⟨Z375,Z5287,Z375,Z375⟩,⟨(R u32 Z1522 32),Z6602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,(R Z7225 u74 74),Z2311,Z2311⟩,Z3331⟩,⟨⟨Z677,Z5637,Z677,Z677⟩,⟨Z1712,(R Z6787 u77 77),Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R Z7404 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3639⟩,⟨⟨Z992,Z5856,Z992,Z992⟩,⟨(R (R Z1923 u69 69) u117 117),Z7001,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2754,Z7566,Z2754,Z2754⟩,Z3876⟩⟩,⟨⟨⟨Z183,Z5140,Z183,Z183⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z6292,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2200,(R (R (R Z7149 u58 58) u71 71) u122 122),Z2200,Z2200⟩,Z3120⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5368,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1570,Z6646,Z1570,Z1570⟩,⟨(R Z2347 u77 77),(R (R (R Z7275 u58 58) u74 74) u122 122),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3422⟩,⟨⟨Z739,Z5683,Z739,Z739⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6860 u58 58) u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z7447 u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3697⟩,⟨⟨Z1035,(R Z5964 u74 74),Z1035,Z1035⟩,⟨Z1962,(R (R Z7037 u71 71) u74 74),Z1962,Z1962⟩,⟨(R u119 Z2823 119),Z7740,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4737⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5192,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R Z1407 u89 89),Z6370,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2229,(R (R (R Z7171 u58 58) u71 71) u122 122),Z2229,Z2229⟩,Z3158⟩,⟨⟨Z557,Z5448,Z557,Z557⟩,⟨(R u96 Z1605 96),(R Z6714 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R Z7305 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5727,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,(R Z6895 u71 71),Z1828,Z1828⟩,⟨Z2645,(R Z7466 u77 77),Z2645,Z2645⟩,Z3764⟩,⟨⟨(R u85 Z1122 85),Z6040,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u119 Z2020 119),(R Z7060 u71 71),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2872 119),Z7777,(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5001,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1192 119),(R Z6142 u71 71),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2083,(R Z7089 u71 71),Z2083,Z2083⟩,⟨Z3035,Z7842,Z3035,Z3035⟩⟩,⟨⟨Z310,Z5258,Z310,Z310⟩,⟨(R u96 Z1456 96),Z6548,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z7202 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u5 Z620 5),Z5597,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1651 96),(R Z6758 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z7380 u58 58) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3579⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5787,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u5 Z1875 5),(R Z6938 u77 77),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2679,Z7525,Z2679,Z2679⟩,Z3858⟩⟩,⟨⟨⟨Z160,Z5083,Z160,Z160⟩,⟨(R u25 Z1255 25),(R Z6216 u74 74),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2145,(R Z7135 u71 71),Z2145,Z2145⟩,Z3087⟩,⟨⟨Z391,Z5303,Z391,Z391⟩,⟨(R u32 Z1533 32),(R (R Z6620 u58 58) u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,(R Z7255 u74 74),Z2315,Z2315⟩,Z3339⟩,⟨⟨Z690,Z5657,Z690,Z690⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6792 u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z7409 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647⟩,⟨⟨Z1014,Z5865,Z1014,Z1014⟩,⟨Z1946,Z7010,Z1946,Z1946⟩,⟨Z2776,(R (R Z7602 u58 58) u122 122),Z2776,Z2776⟩,Z3880⟩⟩,⟨⟨⟨Z187,Z5145,Z187,Z187⟩,⟨(R u25 Z1374 25),(R Z6314 u77 77),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2209,(R Z7153 u71 71),Z2209,Z2209⟩,Z3137⟩,⟨⟨Z518,Z5376,Z518,Z518⟩,⟨(R u32 Z1576 32),Z6668,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7284 u58 58) u74 74) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3430⟩,⟨⟨Z743,Z5695,Z743,Z743⟩,⟨Z1800,(R (R Z6871 u58 58) u122 122),Z1800,Z1800⟩,⟨(R Z2574 u122 122),(R Z7452 u77 77),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3706⟩,⟨⟨Z1039,Z5992,Z1039,Z1039⟩,⟨Z1974,(R (R Z7044 u71 71) u74 74),Z1974,Z1974⟩,⟨(R u119 Z2833 119),Z7748,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4757⟩⟩,⟨⟨⟨Z262,Z5203,Z262,Z262⟩,⟨Z1411,(R (R Z6390 u58 58) u122 122),Z1411,Z1411⟩,⟨Z2236,(R Z7178 u74 74),Z2236,Z2236⟩,Z3182⟩,⟨⟨Z562,Z5505,Z562,Z562⟩,⟨Z1624,Z6724,Z1624,Z1624⟩,⟨(R u48 Z2407 48),Z7313,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3503⟩,⟨⟨Z883,Z5741,Z883,Z883⟩,⟨Z1845,(R Z6900 u71 71),Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7471 u58 58) u77 77) u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R u85 Z1127 85),Z6068,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),(R Z7067 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),(R (R Z7784 u58 58) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5053,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1218 32),(R (R (R Z6158 u58 58) u71 71) u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7094 u71 71),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3044⟩,⟨⟨Z320,Z5262,Z320,Z320⟩,⟨Z1466,Z6576,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z7210 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u5 Z627 5),Z5614,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1655 96),Z6765,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R (R Z7389 u58 58) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩,⟨⟨Z972,Z5816,Z972,Z972⟩,⟨(R u5 Z1886 5),(R Z6945 u77 77),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u49 Z2698 49),(R (R Z7536 u58 58) u122 122),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5122,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6244,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2164,(R Z7139 u71 71),Z2164,Z2164⟩,Z3105⟩,⟨⟨(R Z404 u71 71),Z5309,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1547 96),Z6624,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R Z7260 u74 74),Z2332,Z2332⟩,Z3393⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5664,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1760,(R (R Z6815 u58 58) u122 122),Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R Z7415 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩,⟨⟨Z1019,Z5870,Z1019,Z1019⟩,⟨Z1953,Z7017,Z1953,Z1953⟩,⟨Z2780,Z7610,Z2780,Z2780⟩,Z3886⟩⟩,⟨⟨⟨Z191,Z5160,Z191,Z191⟩,⟨Z1385,(R (R (R Z6338 u58 58) u77 77) u122 122),Z1385,Z1385⟩,⟨Z2218,(R Z7158 u71 71),Z2218,Z2218⟩,Z3144⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5394,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z6680 u58 58) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z7294 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3437⟩,⟨⟨(R Z773 u77 77),Z5704,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1813,(R (R Z6882 u58 58) u122 122),Z1813,Z1813⟩,⟨(R u113 Z2605 113),(R Z7456 u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3724⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6012,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1992,(R (R Z7048 u71 71) u74 74),Z1992,Z1992⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7758,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z4831⟩⟩,⟨⟨⟨Z288,Z5230,Z288,Z288⟩,⟨(R u32 Z1425 32),Z6400,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z7183 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3208⟩,⟨⟨Z567,Z5537,Z567,Z567⟩,⟨(R u32 Z1632 32),(R (R Z6733 u71 71) u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z7322,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3514⟩,⟨⟨Z920,Z5745,Z920,Z920⟩,⟨Z1850,(R Z6912 u74 74),Z1850,Z1850⟩,⟨Z2667,(R Z7477 u77 77),Z2667,Z2667⟩,Z3799⟩,⟨⟨(R u85 Z1131 85),(R (R Z6090 u58 58) u122 122),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2048 48),(R (R Z7074 u71 71) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R (R Z7795 u58 58) u122 122),Z3005,Z3005⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5060,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1232 96),(R Z6166 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2122,(R Z7102 u71 71),Z2122,Z2122⟩,Z3049⟩,⟨⟨Z359,Z5266,Z359,Z359⟩,⟨(R u85 Z1501 85),(R (R Z6592 u58 58) u122 122),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2305,(R Z7217 u74 74),Z2305,Z2305⟩,Z3318⟩,⟨⟨Z634,Z5633,Z634,Z634⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6779 u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2476 112),(R Z7398 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩,⟨⟨(R Z985 u81 81),Z5837,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1899,Z6969,Z1899,Z1899⟩,⟨Z2744,(R (R Z7549 u58 58) u122 122),Z2744,Z2744⟩,Z3868⟩⟩,⟨⟨⟨Z176,Z5132,Z176,Z176⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6282 u58 58) u122 122),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7144 u71 71),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3113⟩,⟨⟨Z471,Z5359,Z471,Z471⟩,⟨(R u96 Z1557 96),Z6632,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z7269 u58 58) u74 74) u122 122),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3399⟩,⟨⟨Z735,Z5674,Z735,Z735⟩,⟨Z1765,(R (R Z6845 u58 58) u122 122),Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R Z7421 u77 77),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨Z1024,(R (R Z5942 u58 58) u122 122),Z1024,Z1024⟩,⟨Z1957,Z7026,Z1957,Z1957⟩,⟨(R Z2784 u117 117),(R (R Z7624 u58 58) u122 122),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z4536⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5184,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1403,(R Z6344 u77 77),Z1403,Z1403⟩,⟨Z2225,(R (R (R Z7164 u58 58) u71 71) u122 122),Z2225,Z2225⟩,(R Z3153 u117 117)⟩,⟨⟨Z542,Z5413,Z542,Z542⟩,⟨(R u96 Z1601 96),(R (R Z6702 u58 58) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z7300 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5712,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,(R Z6887 u71 71),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z7461 u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩,⟨⟨Z1114,Z6026,Z1114,Z1114⟩,⟨(R u119 Z2009 119),(R (R Z7053 u71 71) u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2864 u55 55),(R (R Z7766 u58 58) u122 122),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4854⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5242,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1432 32),Z6424,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R (R Z7188 u74 74) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3234⟩,⟨⟨Z599,Z5574,Z599,Z599⟩,⟨(R u96 Z1643 96),(R Z6741 u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z7357,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3533⟩,⟨⟨(R Z930 u81 81),Z5752,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1859,Z6922,Z1859,Z1859⟩,⟨Z2671,(R Z7482 u77 77),Z2671,Z2671⟩,Z3828⟩,⟨⟨Z1147,(R (R Z6102 u71 71) u74 74),Z1147,Z1147⟩,⟨(R u112 Z2064 112),(R (R (R (R Z7079 u58 58) u71 71) u77 77) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7807,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24630 ok24630)
